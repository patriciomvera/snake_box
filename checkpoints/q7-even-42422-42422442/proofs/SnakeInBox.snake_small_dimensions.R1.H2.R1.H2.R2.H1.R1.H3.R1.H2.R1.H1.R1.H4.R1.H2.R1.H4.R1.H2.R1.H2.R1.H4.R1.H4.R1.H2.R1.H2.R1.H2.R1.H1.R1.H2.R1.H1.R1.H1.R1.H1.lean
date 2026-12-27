import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (node (lf 106115288719513) (lf 8707601871202370748430) (lf 106115288719513) (lf 106115288719513)) (lf 1892581)) (node (node (lf 7379454313395251101828) (lf 98965710602256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 116559910174766) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806492703664705601592) (lf 127555160834096) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 130307833036972)) (node (node (lf 26939175837705) (lf 117657945423896) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 139651399532616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249052438445024641036) (lf 130853024677926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1148553160883421374)) (node (node (lf 87421443301523) (lf 92369580261406) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 129751499767816) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 140753863966836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 7084234350616960499728) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284316102788) (lf 7896026213243641315372) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1564861) (lf 129751902421006) (lf 1564861) (lf 1564861)) (lf 15906709733)) (node (node (lf 42334217805837) (lf 112159850332176) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 7822320306140008218676) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 1622086) (lf 46734412161093) (lf 46734412161093)) (lf 16577880275)) (node (node (lf 792713258540826760) (lf 92369446043676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 26941189365801) (lf 139653010145376) (lf 26941189365801) (lf 26941189365801)) (node (lf 1958087) (lf 9445624775231123537968) (lf 1958087) (lf 1958087)) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 9371756724247253647390) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 82472767504396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3506497))) (node (node (node (lf 2617368583) (lf 6420178585559972954128) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583082487942) (lf 9371864818334892130348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 499757) (lf 108861583835156) (lf 499757) (lf 499757)) (lf 7449927719)) (node (node (lf 7526974222789667537028) (lf 6198817661073102192664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 109963377180726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1468229559387742214) (lf 8560036937906308562980) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 69826975260759)) (node (node (lf 86321931657363) (lf 98966515908636) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524493969) (lf 96766150443016) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150867) (lf 130854232637496) (lf 14430150867) (lf 14430150867)) (lf 3424537)) (node (node (lf 101715094462613) (lf 117658348077086) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 8707655913298387664908) (lf 135802102669491) (lf 135802102669491)) (lf 15101304989) (lf 3424597))) (node (node (node (lf 40133852274697) (lf 7379472327789397770256) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 7896026214343152943150) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228243487) (lf 96768029491236) (lf 4228243487) (lf 4228243487)) (lf 1049465172316979368)) (node (node (lf 9731956871) (lf 9371729699350954491928) (lf 9731956871) (lf 9731956871)) (node (lf 130304007577741) (lf 7822338327135587500096) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 9445804912619148918820) (lf 128106595147913) (lf 128106595147913)) (lf 9372058511608756486326)) (node (node (lf 7822122132367603810436) (lf 9371864809538799108124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 6789149491433807593480) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 130855172161606) (lf 134704470204565) (lf 134704470204565)) (lf 3309861)) (node (node (lf 120956816359564) (lf 98967321215016) (lf 120956816359564) (lf 120956816359564)) (node (lf 1515577) (lf 9445804899425009385484) (lf 1515577) (lf 1515577)) (lf 1827031) (lf 3260771)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 7527055302971760164908) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 101716973658265) (lf 9076545759876487626766) (lf 101716973658265) (lf 101716973658265)) (lf 1990887)) (node (node (lf 5033287691) (lf 100065222246416) (lf 5033287691) (lf 5033287691)) (node (lf 128104447385737) (lf 9371909855430677545006) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691389105) (lf 140749300564016) (lf 106115691389105) (lf 106115691389105)) (lf 69826438291503)) (node (node (lf 1225005488064806924) (lf 6346391615862070296604) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 131403519221927) (lf 117661435084876) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980237) (lf 9445804913718660546598) (lf 13758980237) (lf 13758980237)) (lf 70927023611969)) (node (node (lf 100615985504407) (lf 94568603549726) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447589) (lf 140746616209416) (lf 103916265447589) (lf 103916265447589)) (lf 1108007568553853078) (lf 3277113))) (node (node (node (lf 13221568645) (lf 9371630615761105649680) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 7527136367765052981292) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564843) (lf 9003074035555431710734) (lf 1564843) (lf 1564843)) (lf 16443613413)) (node (node (lf 112710479093899) (lf 116557896908816) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (node (lf 125907571875973) (lf 1933420) (lf 125907571875973) (lf 125907571875973)) (lf 2007157)) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 12013707411) (lf 12013707411)) (node (lf 26941189333009) (lf 6051171642093026263048) (lf 26941189333009) (lf 26941189333009)) (node (lf 16040648847) (lf 135251742343216) (lf 16040648847) (lf 16040648847)) (lf 3260681)) (node (node (lf 7896026205551489900678) (lf 9371765731446508404766) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508531) (lf 129751768203276) (lf 65424767508531) (lf 65424767508531)) (lf 6510321749) (lf 3293509))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 9371900847131911159852) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559197) (lf 130851950936086) (lf 12953559197) (lf 12953559197)) (lf 16577798375)) (node (node (lf 1171471) (lf 9371657641756916432920) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 7896161326730020814902) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 9002803831672416895012) (lf 15503909063) (lf 15503909063)) (lf 140204310421719)) (node (node (lf 117108525670547) (lf 9371765730346996776988) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 1114120) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 9445624786226239815748) (lf 14430134419) (lf 14430134419)) (lf 3473693)) (node (node (lf 84122707067016) (lf 139648580960286) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802102669479) (lf 107761535320076) (lf 135802102669479) (lf 135802102669479)) (lf 1008927826794610844) (lf 3391835))) (node (node (node (lf 92919001325703) (lf 9371720687753653223440) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 7379562416274619760686) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575599) (lf 127554355527716) (lf 12953575599) (lf 12953575599)) (lf 16040960235)) (node (node (lf 96217938911371) (lf 7084369463003828371480) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 7896161332227578953792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 8707655927592038826022) (lf 15638012041) (lf 15638012041)) (lf 1711431637323710524)) (node (node (lf 7822230220957885309060) (lf 9371900838335818137628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 6789194527430081380360) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 9445777909713082318918) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227943)) (node (node (lf 1302559) (lf 7379562412976084877352) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 9076473702282449567758) (lf 35737953558569) (lf 35737953558569)) (lf 1826975) (lf 3244399)))) (node (node (node (node (lf 80273610948740) (lf 3383707) (lf 80273610948740) (lf 80273610948740)) (node (lf 125905692598437) (lf 9371729710346070769708) (lf 125905692598437) (lf 125905692598437)) (node (lf 833265998702641304) (lf 9445525677347623534606) (lf 833265998702641304) (lf 833265998702641304)) (lf 7852597349)) (node (node (lf 11476787339) (lf 7527136352371890192400) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 139649654702126) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197728433) (lf 130854232637496) (lf 141300197728433) (lf 141300197728433)) (lf 17114718443)) (node (node (lf 97316511015053) (lf 7822131141761518780444) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 139651667968076) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 8707691961886615994416) (lf 14832738445) (lf 14832738445)) (lf 17249059008)) (node (node (lf 118209782161559) (lf 7822203200455068467230) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 9445804897225986129928) (lf 134702591025317) (lf 134702591025317)) (lf 778323) (lf 3473723))) (node (node (node (lf 11074183301) (lf 7084252365015470014480) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192706764806) (lf 105564659515436) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362575925) (lf 1212436) (lf 4362575925) (lf 4362575925)) (lf 16443547813)) (node (node (lf 95118293082253) (lf 1179664) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 139650057355316) (lf 26941055131661) (lf 26941055131661)) (node (lf 954875284611965060) (lf 2097280) (lf 954875284611965060) (lf 954875284611965060)) (lf 7852433461)) (node (node (lf 945853788350218387) (lf 9371720694350722990108) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737416605713) (lf 8781289765007005958152) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 9445804919216218685488) (lf 1679505) (lf 1679505)) (lf 3408145)) (node (node (lf 31337759301653) (lf 105563719991326) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633159703) (lf 8707601870102859120652) (lf 65424633159703) (lf 65424633159703)) (lf 6241820749) (lf 3227975))) (node (node (node (lf 10134610055) (lf 6420223621556246741008) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 139649520484396) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564735) (lf 96767089967126) (lf 1564735) (lf 1564735)) (lf 16040911015)) (node (node (lf 25840603750411) (lf 7084324427007554584600) (lf 25840603750411) (lf 25840603750411)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 8707691955289546227748) (lf 1646665) (lf 1646665)) (lf 140204310323383)) (node (node (lf 99516071190661) (lf 7527172387765978988572) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544912) (lf 134149546344456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509879364) (lf 9445777908613570691140) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408159)) (node (node (lf 101165338624136) (lf 94569274638376) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802505322663) (lf 127552744914956) (lf 135802505322663) (lf 135802505322663)) (lf 6510338079) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 7822203192758487072784) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168335525) (lf 105564793733166) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292319) (lf 101166210285606) (lf 12819292319) (lf 12819292319)) (lf 1071986469458493610)) (node (node (lf 10671480967) (lf 7822284261949826400280) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488437388) (lf 123158187999296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 101166210285606) (lf 15772262603) (lf 15772262603)) (lf 14093889002892771967038)) (node (node (lf 47830836387863) (lf 139648446742556) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 9445525674049088651272) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 9445831952908610863174) (lf 65426780905495) (lf 65426780905495)) (lf 3457325)) (node (node (lf 1288081174635470862) (lf 105564391079976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 35737953542169) (lf 96766553096206) (lf 35737953542169) (lf 35737953542169)) (lf 1585337444088922204) (lf 3178869)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 499755) (lf 9445615749340171108366) (lf 499755) (lf 499755)) (lf 7315693605)) (node (node (lf 24740957921293) (lf 9371810759746200797200) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 7896071253637961613364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231151800) (lf 127556503011396) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17114718383)) (node (node (lf 11879456911) (lf 6346436651858344083484) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 139652204838996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663175) (lf 9002893910262034235440) (lf 1663175) (lf 1663175)) (lf 3227907)) (node (node (lf 100615985488007) (lf 7084360459103108497438) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 78074720927756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 3375425))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 109962706092076) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074925) (lf 9002758786880050085908) (lf 4094074925) (lf 4094074925)) (lf 7047274567)) (node (node (lf 112710479093893) (lf 7084252369413516525592) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 7896071254737473241142) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 140753327095916) (lf 1630279) (lf 1630279)) (lf 134706416615604)) (node (node (lf 46732801155093) (lf 95667980976156) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 8707538817509052563464) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101173961) (lf 8707746009480191049784) (lf 15101173961) (lf 15101173961)) (lf 3522833)) (node (node (lf 1261038683667218452) (lf 116558836432926) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 93696104703966975552176150) (lf 8707610877302113878028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6241755165) (lf 3391821))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 98967723868206) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523358271) (lf 101165136543766) (lf 8523358271) (lf 8523358271)) (lf 13282128667113555558440)) (node (node (lf 87420906365067) (lf 6641611576436974796824) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 129753378816036) (lf 57729259970569) (lf 57729259970569)) (lf 1144050111280365750)) (node (node (lf 117108525670533) (lf 7822338307344378200092) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8560027915313891016712) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 9445804930211334963268) (lf 117112149942421) (lf 117112149942421)) (lf 3522847)) (node (node (lf 1279072875734867988) (lf 95668786282536) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 9076653869361651925142) (lf 140746884644876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321431) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 9371729694952907980816) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824393) (lf 109962840309806) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325151) (lf 134151559610406) (lf 17114325151) (lf 17114325151)) (lf 130307900154029)) (node (node (lf 1187857) (lf 7822338305145354944536) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 7822338331533634011208) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 9445615762534310641702) (lf 15772246155) (lf 15772246155)) (lf 1153061708850118878)) (node (node (lf 47830836371463) (lf 6641584558137745408030) (lf 47830836371463) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 9445561702846107680776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 130857722298476) (lf 118211661586583) (lf 118211661586583)) (lf 3178801)) (node (node (lf 122056462221454) (lf 116559507521576) (lf 122056462221454) (lf 122056462221454)) (node (lf 106115288719541) (lf 129751902421006) (lf 106115288719541) (lf 106115288719541)) (lf 17248821471) (lf 3342711))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391869) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (node (lf 101717107875993) (lf 9445471634152094990350) (lf 101717107875993) (lf 101717107875993)) (lf 1925349)) (node (node (lf 7379454317793767399558) (lf 9371756716550672252944) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 116559910174766) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806492703664705601584) (lf 129754184122416) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 130307430383788)) (node (node (lf 10035244958226898321416) (lf 1245208) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 91277957943850287122169870) (lf 116561923440716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 8707908129171172032550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2105473)) (node (node (lf 100615582834835) (lf 6420241643651337650206) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 130851011411976) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 9003083094431732973676) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 7822104113566684741648) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613892) (lf 100067101294636) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548467) (lf 130851414065166) (lf 1548467) (lf 1548467)) (lf 16443580645)) (node (node (lf 86321394720907) (lf 112159850332176) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 109963242962996) (lf 11611234443) (lf 11611234443)) (node (lf 11953940561512800755716) (lf 127556637229126) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577880243)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 2080894) (lf 35737416622125) (lf 35737416622125)) (node (lf 1630351) (lf 127555160834096) (lf 1630351) (lf 1630351)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 7084369466302363254814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 90169349013516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1728715) (lf 3522881))) (node (node (node (lf 4764852231) (lf 6641539514444890226704) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981128999046) (lf 7896161321232462676012) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 499741) (lf 140747421515796) (lf 499741) (lf 499741)) (lf 7986798631)) (node (node (lf 7527046280383705464964) (lf 6420178589958019465240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421184014633310388236) (lf 7822338321638029361206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 8707610890496253411364) (lf 14430052551) (lf 14430052551)) (lf 69826975162455)) (node (node (lf 99516071190675) (lf 7822239228152575868956) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783057) (lf 101164197019656) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 135252279214136) (lf 16309199059) (lf 16309199059)) (lf 3375389)) (node (node (lf 101715094462601) (lf 123155906297886) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 9076590794773249785868) (lf 105015777091751) (lf 105015777091751)) (lf 14832804045) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 7822194185559232315408) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 100067235512366) (lf 31338833158153) (lf 31338833158153)) (node (lf 8523341871) (lf 101166076067876) (lf 8523341871) (lf 8523341871)) (lf 128108541313192)) (node (node (lf 96217938927759) (lf 7084360455804573614104) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884133) (lf 7896125303430559924288) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 6789194543922755797030) (lf 15638012101) (lf 15638012101)) (lf 8658002029)) (node (node (lf 7822230220957885309074) (lf 7896161312436369653788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 8560036922513145774088) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 134153707094086) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326245)) (node (node (lf 120958896808084) (lf 98967321215016) (lf 120958896808084) (lf 120958896808084)) (node (lf 35737953558581) (lf 9076897039547911536652) (lf 35737953558581) (lf 35737953558581)) (lf 17114587351) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608644) (lf 7822203208151649861676) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115288604825) (lf 9445480641351349747726) (lf 106115288604825) (lf 106115288604825)) (lf 1990891)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 101716705222793) (lf 123156980039726) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744825) (lf 1507384) (lf 141300197744825) (lf 141300197744825)) (lf 1648386740300103782)) (node (node (lf 1225005488064806920) (lf 6641539521041959993372) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 96218744414351) (lf 9371909871923351961676) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 9445831935316424818726) (lf 15906480325) (lf 15906480325)) (lf 8657838145)) (node (node (lf 118208171548823) (lf 94568603549726) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 9445777875628221857800) (lf 103916265447573) (lf 103916265447573)) (lf 9076798001593970114710) (lf 3359035))) (node (node (node (lf 10000375941) (lf 5829873768000938803216) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012546469894) (lf 7822284272944942678060) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1466539) (lf 9445804900524521013262) (lf 1466539) (lf 1466539)) (lf 15906676933)) (node (node (lf 112711552835723) (lf 9371900831738748370960) (lf 112711552835723) (lf 112711552835723)) (node (lf 15771984011) (lf 117659824472116) (lf 15771984011) (lf 15771984011)) (node (lf 125908377247941) (lf 1949806) (lf 125908377247941) (lf 125908377247941)) (lf 7852679253)) (node (node (lf 14161191059) (lf 7895981168451274506268) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622097) (lf 6124958618387998687240) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770662473870) (lf 140749300564016) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 7822284265248361283614) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 134149814779916) (lf 31339772698647) (lf 31339772698647)) (lf 6510321741) (lf 3342661))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 117659287601196) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 140747555733526) (lf 12685058221) (lf 12685058221)) (lf 15638257863)) (node (node (lf 17043571204107) (lf 6420223625954293252120) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 9445525689442251440164) (lf 14430036103) (lf 14430036103)) (lf 140204310421687)) (node (node (lf 86321931657349) (lf 7822284264148849655836) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751733905) (lf 127552476479496) (lf 106114751733905) (lf 106114751733905)) (node (lf 1089988771796639890) (lf 129755526299716) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3490077)) (node (node (lf 101165338640532) (lf 6420241649148895789096) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802102669463) (lf 8707745985290935238668) (lf 135802102669463) (lf 135802102669463)) (lf 1826911) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 6715398548333900709904) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728186064937) (lf 7527136368864564609070) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575583) (lf 129753378816036) (lf 12953575583) (lf 12953575583)) (lf 15906726091)) (node (node (lf 10671480971) (lf 7822239225953552613400) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 9002803832771928522790) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2089087)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 96766150443016) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 9003074066341757288518) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3309863)) (node (node (lf 1288063580368977934) (lf 7527136365566029725736) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35737953558553) (lf 9445408583757311688718) (lf 35737953558553) (lf 35737953558553)) (lf 17114587295) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 7084360466799689891884) (lf 99517145063557) (lf 99517145063557)) (node (lf 864792845495894168) (lf 101164599672846) (lf 864792845495894168) (lf 864792845495894168)) (lf 7047258181)) (node (node (lf 13624270987) (lf 7822284257551779889168) (lf 13624270987) (lf 13624270987)) (node (lf 6789194545579406164104) (lf 100067638165556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197695665) (lf 140749837434936) (lf 141300197695665) (lf 141300197695665)) (lf 16040943791)) (node (node (lf 9731956877) (lf 86871887822876) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 117661971955796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480269) (lf 9076626843361478115376) (lf 15906480269) (lf 15906480269)) (lf 141304291655872)) (node (node (lf 100615985488019) (lf 95668115193886) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 9445831918823750402056) (lf 134702591025301) (lf 134702591025301)) (lf 778315) (lf 3506491))) (node (node (node (lf 13221666949) (lf 7379400270195359711248) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 9371810775139363586092) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 127553281785876) (lf 4362575917) (lf 4362575917)) (lf 15369543845)) (node (node (lf 112710479126669) (lf 139647641436176) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416811) (lf 139650057355316) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026932878649892996) (lf 134155988795496) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13724904574675183108148)) (node (node (lf 1220629) (lf 7084333436405832597532) (lf 1220629) (lf 1220629)) (node (lf 35737416572945) (lf 9002650693891923230728) (lf 35737416572945) (lf 35737416572945)) (node (lf 1843401) (lf 9445831940813982957616) (lf 1843401) (lf 1843401)) (lf 3440913)) (node (node (lf 31337759301641) (lf 7822338308443889827870) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 9445471633052583362572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761941) (lf 3293511))) (node (node (node (lf 11208351879) (lf 7084306408210998558736) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 139649520484396) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592311) (lf 9002803823975835500566) (lf 4362592311) (lf 4362592311)) (lf 16577781959)) (node (node (lf 25840603750407) (lf 7822194189957278826520) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739125925) (lf 9371909859828724056118) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 9445615761434799013924) (lf 57729259987013) (lf 57729259987013)) (lf 140204310192311)) (node (node (lf 117108257235077) (lf 7822320292945868685340) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912512144) (lf 140746616209416) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544200348022960848916) (lf 9003074065242245660740) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3440927)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 130851279847436) (lf 135801968320663) (lf 135801968320663)) (lf 8523604055) (lf 3473761))) (node (node (node (lf 110511187370117) (lf 7895990169053459496976) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 105564793733166) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325175) (lf 107763280150566) (lf 17114325175) (lf 17114325175)) (lf 1941613)) (node (node (lf 11745222791) (lf 105563317338136) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 1572928) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8560118003799113007142) (lf 13758980235) (lf 13758980235)) (lf 14093884494345342271550)) (node (node (lf 47832447000599) (lf 139648446742556) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 101164197019656) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 9445840960107865620550) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359023)) (node (node (lf 10551960982613777367054) (lf 7822320299542938452008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339638497305) (lf 107761669537806) (lf 31339638497305) (lf 31339638497305)) (lf 1585337444088922204) (lf 3162487)))) (node (node (node (node (lf 2483134469) (lf 5756068777307456864272) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 9371756731943835041836) (lf 125906229436549) (lf 125906229436549)) (node (lf 516147) (lf 108861181181966) (lf 516147) (lf 516147)) (lf 7852564549)) (node (node (lf 42333143965709) (lf 7527172381168909221904) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620231151792) (lf 129755526299716) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1144045712696983726)) (node (node (lf 9731940489) (lf 7084306414808068325404) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715618958) (lf 139652204838996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958091) (lf 9445615768031868780592) (lf 1958091) (lf 1958091)) (lf 3260675)) (node (node (lf 118208171532423) (lf 7527082316872943042590) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 81373255860236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 3408193))) (node (node (node (lf 2617319431) (lf 9371648630159615164432) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 7822338316140471222316) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094074909) (lf 9002803822876323872788) (lf 4094074909) (lf 4094074909)) (lf 7047274535)) (node (node (lf 112711552835717) (lf 7379400274593406222360) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229559387750471) (lf 140753461313646) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 134706416484532)) (node (node (lf 46731190509573) (lf 9371729701549977747484) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751783085) (lf 9076473698983914684424) (lf 106114751783085) (lf 106114751783085)) (node (lf 123158994157712) (lf 108863999754296) (lf 123158994157712) (lf 123158994157712)) (lf 3277077)) (node (node (lf 1261038683667218440) (lf 116558836432926) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 93696104730989123407757334) (lf 9445480640251838119948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 761885) (lf 3457357))) (node (node (node (lf 13356032135) (lf 6420241635954756255760) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 98967723868206) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 9445624760937472376854) (lf 4228309039) (lf 4228309039)) (lf 128108474212521)) (node (node (lf 9731956875) (lf 7822203197156533583896) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577765) (lf 7527172407557188288576) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 140748495257636) (lf 13490512069) (lf 13490512069)) (lf 1144050111280234678)) (node (node (lf 117110136348821) (lf 7896125283639350624284) (lf 117110136348821) (lf 117110136348821)) (node (lf 11289920813158069854226) (lf 9002749773083725561864) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 134704470319253) (lf 9445831951809099235396) (lf 134704470319253) (lf 134704470319253)) (lf 3178789)) (node (node (lf 1279072875734867980) (lf 95668786282536) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 9076626847213796245654) (lf 8707908114877520871436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843423) (lf 3162467))) (node (node (node (lf 110512261243017) (lf 7084360451406527102992) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 7822338317239982850094) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 140748629475366) (lf 1581121) (lf 1581121)) (lf 130307497500845)) (node (node (lf 9346855575561) (lf 116558433779736) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 112163608428616) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 108862791794726) (lf 1679437) (lf 1679437)) (lf 1153061708850118846)) (node (node (lf 47832447049751) (lf 7084306415907579953182) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 107761266884616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 134156257230956) (lf 135804116164759) (lf 135804116164759)) (lf 3211569)) (node (node (lf 122058542669974) (lf 116559507521576) (lf 122058542669974) (lf 122058542669974)) (node (lf 101717107974313) (lf 130851414065166) (lf 101717107974313) (lf 101717107974313)) (lf 17248821469) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878276) (lf 6641611587432091074604) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 106115288703145) (lf 6789149494732342476814) (lf 106115288703145) (lf 106115288703145)) (lf 1990885)) (node (node (lf 7379454317793767399556) (lf 7084369458605781860368) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 9371900848231422787630) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806492703664705568816) (lf 130853695766576) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1957999)) (node (node (lf 1224988445433233416) (lf 139648178307096) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403519221931) (lf 116561923440716) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980293) (lf 8781713119864653971494) (lf 13758980293) (lf 13758980293)) (lf 8658083937)) (node (node (lf 118207768879251) (lf 7084324430306089467934) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 134149546344456) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 9445831974898843418734) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 100067101294636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548459) (lf 134149948997646) (lf 1548459) (lf 1548459)) (lf 15638241477)) (node (node (lf 95117487743115) (lf 9371864802941729341456) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 112162266251316) (lf 15772000427) (lf 15772000427)) (node (lf 11953940565910847266820) (lf 140750776959046) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16309182643)) (node (node (lf 3422724115) (lf 6420241642551826022428) (lf 3422724115) (lf 3422724115)) (node (lf 26941189365777) (lf 76974940848136) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958031) (lf 129754184122416) (lf 1958031) (lf 1958031)) (lf 3547567)) (node (node (lf 7896026205551489900690) (lf 100066161770526) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1499191) (lf 96766418878476) (lf 1499191) (lf 1499191)) (lf 122060556353738) (lf 3547567))) (node (node (node (lf 2617434119) (lf 7084261372214724771856) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652230) (lf 116559775957036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953559221) (lf 9003056024455457079316) (lf 12953559221) (lf 12953559221)) (lf 6912794663)) (node (node (lf 7527046286980976582794) (lf 7084261376612771282968) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 7896125297933001785398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 9002758795676143108132) (lf 127008023060679) (lf 127008023060679)) (lf 69826975031351)) (node (node (lf 117108257235091) (lf 7896026204447548293148) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 107761266884616) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916691) (lf 140749837434936) (lf 14295916691) (lf 14295916691)) (lf 3391773)) (node (node (lf 101715094446217) (lf 1294366) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 9445525676248111906828) (lf 105015777091735) (lf 105015777091735)) (lf 14832803997) (lf 3424599))) (node (node (node (lf 79791760605869319544422404) (lf 94567664025616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 100067235512366) (lf 57728185999397) (lf 57728185999397)) (node (lf 8523341855) (lf 107763145932836) (lf 8523341855) (lf 8523341855)) (lf 128108407095464)) (node (node (lf 10671497359) (lf 7379508360984463310872) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 96768163708966) (lf 13490495625) (lf 13490495625)) (lf 1711438234930348092)) (node (node (lf 7822230218758660702340) (lf 116558702215196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 9002758780282980319240) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 135253218738246) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162407)) (node (node (lf 120958896808076) (lf 100066832859176) (lf 120958896808076) (lf 120958896808076)) (node (lf 31339772813353) (lf 6124994650483552600078) (lf 31339772813353) (lf 31339772813353)) (lf 14967038111) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 864792845495992488) (lf 96766553096206) (lf 864792845495992488) (lf 864792845495992488)) (lf 133056612319460)) (node (node (lf 11476770955) (lf 9371765723749927010320) (lf 11476770955) (lf 11476770955)) (node (lf 128105521225897) (lf 1425454) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197744817) (lf 127555697705016) (lf 141300197744817) (lf 141300197744817)) (lf 13503584176538450182190)) (node (node (lf 1225005488064790536) (lf 6715326497336932417564) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 131403384971431) (lf 1671244) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758931085) (lf 101166881374256) (lf 13758931085) (lf 13758931085)) (lf 141304358772929)) (node (node (lf 100615582834823) (lf 9371720695450234617886) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859493557) (lf 9003074032256896827400) (lf 134702859493557) (lf 134702859493557)) (lf 778333) (lf 3391803))) (node (node (node (lf 11074117765) (lf 6198808649475800924176) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109426215) (lf 7896071249239915102252) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 104466222563498) (lf 9445840929321540042766) (lf 104466222563498) (lf 104466222563498)) (lf 15906676901)) (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 123157382692916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117111747289221) (lf 1998964) (lf 117111747289221) (lf 117111747289221)) (lf 7852679221)) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 78074452492296) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679561) (lf 9003074054247129382960) (lf 1679561) (lf 1679561)) (lf 3244303)) (node (node (lf 1253401) (lf 7896071241543333707806) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 140746884644876) (lf 65424767508519) (lf 65424767508519)) (lf 794717) (lf 3162439))) (node (node (node (lf 11208302727) (lf 9371657637358869921808) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 9371909854331165917228) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058205) (lf 6494001593950499291158) (lf 12685058205) (lf 12685058205)) (lf 15638257831)) (node (node (lf 17043571204103) (lf 92369177608216) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318390292621) (lf 116560447045686) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 101166076067876) (lf 15503777927) (lf 15503777927)) (lf 135805995245751)) (node (node (lf 99516339658901) (lf 7896071240443822080028) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 129751499767816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1744981) (lf 134153572876356) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 828746454143238280) (lf 7084324435803647606824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 108861046964236) (lf 135801968418983) (lf 135801968418983)) (lf 6510338135) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 7084333429808762830864) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 7822284274044454305838) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114341567) (lf 140748495257636) (lf 17114341567) (lf 17114341567)) (lf 15906726059)) (node (node (lf 11745222795) (lf 100065759117336) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 9371900858127027437632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156249423882) (lf 9076590809066900946982) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 70927023792239)) (node (node (lf 17044108140563) (lf 117658213859356) (lf 17044108140563) (lf 17044108140563)) (node (lf 64325255864371) (lf 8560081958509419560968) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 9445795924111591833670) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 1288081172555022350) (lf 7822284270745919422504) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 31339772715033) (lf 90169483231246) (lf 31339772715033) (lf 31339772715033)) (lf 1843297) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 7527082324569524437036) (lf 125906229469349) (lf 125906229469349)) (node (lf 864792845361676440) (lf 9076626824669780443150) (lf 864792845361676440) (lf 864792845361676440)) (lf 7047258149)) (node (node (lf 909820592747806859) (lf 105562780467216) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8560118009301034123428) (lf 9371765743541136310324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 869299194305118384) (lf 108864805060676) (lf 869299194305118384) (lf 869299194305118384)) (lf 17114718439)) (node (node (lf 97316511015049) (lf 86871887822876) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 9371909876321398472788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9445561724836340236336) (lf 130305886822541) (lf 130305886822541)) (lf 17248813248)) (node (node (lf 118208171532435) (lf 95668115193886) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 9445840926023005159432) (lf 103915996881045) (lf 103915996881045)) (lf 680011) (lf 3522875))) (node (node (node (lf 13221798021) (lf 7822122127965194256400) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 7527172396562072010796) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575901) (lf 129752305074196) (lf 4362575901) (lf 4362575901)) (lf 9003074085041038983332)) (node (node (lf 112711552868493) (lf 139647641436176) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 7527136373262611120182) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026937276696404100) (lf 140753058660456) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 134705544077493)) (node (node (lf 29139004497941) (lf 7895990175650529263644) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 9445372551661757775880) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1646737) (lf 9445840948013237714992) (lf 1646737) (lf 1646737)) (lf 3457297)) (node (node (lf 31337759285257) (lf 112160789856286) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 6494001588452941152268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241820701) (lf 3342663))) (node (node (node (lf 13355835527) (lf 7379454313390888255504) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 6715425586424339398702) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592303) (lf 9076590800270807924758) (lf 4362592303) (lf 4362592303)) (lf 16577781927)) (node (node (lf 9961448974183116652550) (lf 94568200896536) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 1490998) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 108862657576996) (lf 40136939708425) (lf 40136939708425)) (lf 135805189939383)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446778294416) (lf 6125057697579801018376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308438262509879316) (lf 9445795923012080205892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3473695)) (node (node (lf 1279055281468375052) (lf 7084333443002902364200) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 7010591510958326464662) (lf 134149814779916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054815) (lf 3490145))) (node (node (node (lf 110512261111941) (lf 95667175669776) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 9371810776238875213870) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819226783) (lf 1359910) (lf 12819226783) (lf 12819226783)) (lf 7315693613)) (node (node (lf 11745353871) (lf 9371810764144247308312) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349391) (lf 139650862661696) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925323) (lf 8707691956389057855526) (lf 1925323) (lf 1925323)) (lf 141304358953199)) (node (node (lf 30238650327059) (lf 6346436652957855711262) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864341) (lf 8560117987306438590472) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248573974) (lf 135255500439656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3457327)) (node (node (lf 105014031999119) (lf 109962437656616) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953443865) (lf 1163278) (lf 35737953443865) (lf 35737953443865)) (lf 193522637217886) (lf 3211639)))) (node (node (node (node (lf 2483200005) (lf 6641512492847125954576) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202318980) (lf 7084369473998944649260) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 516139) (lf 9002902898769591320590) (lf 516139) (lf 516139)) (lf 7852564517)) (node (node (lf 42334217707533) (lf 109960827043856) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1153027620231119024) (lf 130855037943876) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986913395)) (node (node (lf 11879456909) (lf 7379454319987958022172) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 1753174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 108863462883376) (lf 1663119) (lf 1663119)) (lf 3293443)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 8707529812508821061644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810635) (lf 3440961))) (node (node (node (lf 4764803079) (lf 6198817656675055681552) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 112161729380396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 499765) (lf 9445525680646158417940) (lf 499765) (lf 499765)) (lf 7986864231)) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723173) (lf 9371810780636921724982) (lf 59927477723173) (lf 59927477723173)) (node (lf 1468220762355195910) (lf 140753863966836) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 134705476960436)) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526737) (lf 90169080578056) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 8707755016679445807160) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 1261038683667202056) (lf 9371900839435329765406) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 101717107957927) (lf 96766418878476) (lf 101717107957927) (lf 101717107957927)) (lf 15101305045) (lf 3277139))) (node (node (node (lf 1122313) (lf 6641602564839673528336) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 7084369475098456277038) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228309023) (lf 9445804904922567524374) (lf 4228309023) (lf 4228309023)) (lf 128108541542600)) (node (node (lf 87420906365063) (lf 95667712540696) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511117) (lf 109964048269376) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 8707908128071660404772) (lf 15638012103) (lf 15638012103)) (lf 1112522164304265398)) (node (node (lf 117110136283269) (lf 112160655638556) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 9445471630853560107016) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 9445840959008353992772) (lf 134705007206597) (lf 134705007206597)) (lf 3195173)) (node (node (lf 10478164998020038557708) (lf 9371729708147047514152) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9076653869361651826838) (lf 9445795892225754628108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114603743) (lf 3195235))) (node (node (node (lf 6198790635083801870468) (lf 7822230214356251344912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 112161863598126) (lf 101716168335497) (lf 101716168335497)) (node (lf 11806208975238779568176) (lf 101166881374256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 130307833233612)) (node (node (lf 26939175854093) (lf 116558433779736) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 116561655005256) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 9445624769733565399078) (lf 42336231399437) (lf 42336231399437)) (lf 1153061708849987774)) (node (node (lf 84023517438318590189256710) (lf 7379454321087469649950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 9445615746041636225032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 140753327095916) (lf 135804653068487) (lf 135804653068487)) (lf 3195187)) (node (node (lf 122058542669966) (lf 117659019165736) (lf 122058542669966) (lf 122058542669966)) (node (lf 101717107974297) (lf 134149948997646) (lf 101717107974297) (lf 101717107974297)) (lf 140752589668572) (lf 3187075))))) (node (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662084) (lf 7084333445201925619756) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 106115288703129) (lf 91268994875406) (lf 106115288703129) (lf 106115288703129)) (lf 1925351)) (node (node (lf 1006739467) (lf 7822239221555506102288) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 117659421818926) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806492703664571351088) (lf 134152230699056) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 69826438324271)) (node (node (lf 10035244958226898321416) (lf 139648178307096) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524477583) (lf 9371900864724097204300) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480331) (lf 9003074048749571244070) (lf 15906480331) (lf 15906480331)) (lf 8658083905)) (node (node (lf 87421443301511) (lf 7895981169550786134046) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 135249057988616) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 9445840982098098176110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211577))) (node (node (node (lf 11074084997) (lf 83572547584016) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9371765739143089799212) (lf 1368103) (lf 1368103)) (node (lf 1564851) (lf 140747018862606) (lf 1564851) (lf 1564851)) (lf 15638241445)) (node (node (lf 95118293049483) (lf 116557896908816) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 1900648) (lf 117111478853765) (lf 117111478853765)) (lf 1108019665060905138)) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 78074452492296) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040681615) (lf 134152230699056) (lf 16040681615) (lf 16040681615)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 100066161770526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796951) (lf 1146892) (lf 31339772796951) (lf 31339772796951)) (lf 1810525) (lf 3195205))) (node (node (node (lf 4765048839) (lf 7526983229984559317008) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 1228822) (lf 12953559213) (lf 12953559213)) (lf 16040927463)) (node (node (lf 7527046286980976582788) (lf 86871619387416) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 9445480653445977653284) (lf 118210990497927) (lf 118210990497927)) (lf 13798700558169410289718)) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390276241) (lf 108860778528776) (lf 97318390276241) (lf 97318390276241)) (node (lf 16309215443) (lf 8707908139066776682552) (lf 16309215443) (lf 16309215443)) (lf 3440925)) (node (node (lf 828746454143238280) (lf 139648580960286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 101164465455116) (lf 101717107859607) (lf 101717107859607)) (lf 14832738461) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 94567664025616) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 9371765740242601426990) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 1343524) (lf 12953575607) (lf 12953575607)) (lf 7449976939)) (node (node (lf 11745239183) (lf 98966247473176) (lf 11745239183) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 9371864829330008408128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595131529) (lf 8560081975002093977638) (lf 128106595131529) (lf 128106595131529)) (lf 1711438234393477180)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1089971177462849682) (lf 9445480638052814864392) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364884) (lf 140750776959046) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211559)) (node (node (lf 990895282651824268) (lf 100066832859176) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 31339772813337) (lf 6789077437138304417806) (lf 31339772813337) (lf 31339772813337)) (lf 2089183) (lf 3162479)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 95669054717996) (lf 95119098552453) (lf 95119098552453)) (node (lf 864792845495992472) (lf 9002803819577788989454) (lf 864792845495992472) (lf 864792845495992472)) (lf 1876069)) (node (node (lf 13624254603) (lf 7379562399781945344016) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289417) (lf 139649654702126) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728441) (lf 129754720993336) (lf 141300197728441) (lf 141300197728441)) (lf 1648378493627318318)) (node (node (lf 79724190736521) (lf 7526983236581629083676) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971407) (lf 139651667968076) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906611405) (lf 8560118009296671146032) (lf 15906611405) (lf 15906611405)) (lf 17249059040)) (node (node (lf 118207768879239) (lf 6641611579735509680158) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973625493) (lf 9445795890026731372552) (lf 101716973625493) (lf 101716973625493)) (lf 761939) (lf 3440955))) (node (node (node (lf 13221601413) (lf 6641530507245635469328) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794660253702) (lf 105564659515436) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1548349) (lf 108861583835156) (lf 1548349) (lf 1548349)) (lf 16443547845)) (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 1474612) (lf 1417261) (lf 1417261)) (node (lf 1026937276964864197) (lf 2015350) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852564533)) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 26941055115281) (lf 8707502788712033533960) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843405) (lf 9445795912016963928112) (lf 1843405) (lf 1843405)) (lf 3375377)) (node (node (lf 13745439023113) (lf 105563719991326) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 6493992581253686394892) (lf 65424767508503) (lf 65424767508503)) (lf 6510321693) (lf 3211591))) (node (node (node (lf 13355786375) (lf 6346436645261274316816) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 1409068) (lf 57727112241189) (lf 57727112241189)) (node (lf 12684992669) (lf 6789194535126662774806) (lf 12684992669) (lf 12684992669)) (lf 16577847527)) (node (node (lf 25840603766799) (lf 92369177608216) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577771) (lf 9371900852629469298742) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789254) (lf 8560118002699601379364) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140204310323415)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 130851011411976) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 64327135043605) (lf 140750642741316) (lf 64327135043605) (lf 64327135043605)) (lf 3359007)) (node (node (lf 101165338640520) (lf 7527046293573482151976) (lf 101165338640520) (lf 101165338640520)) (node (lf 135801968418967) (lf 8707754992490189996044) (lf 135801968418967) (lf 135801968418967)) (lf 8523620447) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 7379481334988652527632) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 7896071250339426730030) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292335) (lf 96768163708966) (lf 12819292335) (lf 12819292335)) (lf 16040943787)) (node (node (lf 96217938911367) (lf 100065759117336) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 9445525690541763067942) (lf 1679563) (lf 1679563)) (lf 14093889002893308837950)) (node (node (lf 30238650343447) (lf 1277980) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 9002803816279254106120) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 9445804931310846591046) (lf 65426781003799) (lf 65426781003799)) (lf 3375405)) (node (node (lf 1288081174635470870) (lf 105564391079976) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 35737953542185) (lf 91268994875406) (lf 35737953542185) (lf 35737953542185)) (lf 193520556818524) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 516157) (lf 9002893891570336563214) (lf 516157) (lf 516157)) (lf 7852630117)) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 8560081976655523119240) (lf 7527136372163099492404) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545776) (lf 1605700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040911023)) (node (node (lf 9731956873) (lf 9371657643955939688476) (lf 9731956873) (lf 9731956873)) (node (lf 8781442908838841073806) (lf 1736788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 107763951239216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3187075)) (node (node (lf 118209782145171) (lf 9371729702649489375262) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 78074720927756) (lf 134702322458773) (lf 134702322458773)) (lf 1558297154291384394) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 85771570872336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 109962706092076) (lf 100616656707719) (lf 100616656707719)) (node (lf 532541) (lf 134150351650836) (lf 532541) (lf 532541)) (lf 7449944167)) (node (node (lf 95118293049477) (lf 6715317487938654404632) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 7822284278442500816950) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839556) (lf 135255768875116) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 134706416615636)) (node (node (lf 46731190542357) (lf 95667980976156) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215841098488869093392) (lf 9002677715489687502856) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1843345) (lf 107764488110136) (lf 1843345) (lf 1843345)) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 112160789856286) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 91268860657676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 761933) (lf 3244363))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 7822230230848925761582) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592287) (lf 9445525681745670045718) (lf 4362592287) (lf 4362592287)) (lf 15503777959)) (node (node (lf 9961448981879765196806) (lf 94568200896536) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103915728511141) (lf 139650191573046) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 9445624768634053771300) (lf 57729259986953) (lf 57729259986953)) (lf 1144050111280365782)) (node (node (lf 99516339626117) (lf 109961632350236) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 6789140484234552836104) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 9003083072441500418116) (lf 134704470319301) (lf 134704470319301)) (lf 3490079)) (node (node (lf 1279072873654419468) (lf 7379481348182792060968) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9076653869361651925158) (lf 135249326424076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523603999) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 95667175669776) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222823) (lf 7527172397661583638574) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114325167) (lf 127554489745446) (lf 17114325167) (lf 17114325167)) (lf 7315497005)) (node (node (lf 6420178585566483398790) (lf 7822320290746845429784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060971) (lf 139650862661696) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663115) (lf 9445561719338782097446) (lf 1663115) (lf 1663115)) (lf 141304358887615)) (node (node (lf 47830836371475) (lf 6420223629252828135454) (lf 47830836371475) (lf 47830836371475)) (node (lf 64324987297813) (lf 8707691939896383438856) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 140753058660456) (lf 135804116164807) (lf 135804116164807)) (lf 3506479)) (node (node (lf 104464276177038) (lf 112161460944936) (lf 104464276177038) (lf 104464276177038)) (node (lf 11511025036863824265240) (lf 127552879132686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 193522637217884) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 6715299469142098378768) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631073957) (lf 7822239236948668891180) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1414164371881738282) (lf 9445624756539425865742) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6778560549)) (node (node (lf 42333143932933) (lf 109960827043856) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485291) (lf 9371810779537410097204) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 134153572876356) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577896691)) (node (node (lf 11879456905) (lf 7527028272577902870556) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1835104) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 9002902917461288992816) (lf 1827015) (lf 1827015)) (lf 3350935)) (node (node (lf 118209782145159) (lf 98966650126366) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002839869819446395028) (lf 9002677717688710758412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3473729))) (node (node (node (lf 1543626759) (lf 6346391609265000529936) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531660455) (lf 112161729380396) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4094009373) (lf 9002893894868871446548) (lf 4094009373) (lf 4094009373)) (lf 7449927751)) (node (node (lf 6346382602072256233604) (lf 9371648634557661675544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229558448218118) (lf 6789149506826970382372) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 7379508363183486566428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 91268592222216) (lf 106114751783081) (lf 106114751783081)) (node (lf 12470512451469814947858) (lf 129754720993336) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 3375385)) (node (node (lf 84122774184073) (lf 117658348077086) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 8560081960708442816524) (lf 101717107957911) (lf 101717107957911)) (lf 15101305037) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 7084324422609508073488) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 7822239238048180518958) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341879) (lf 91270471270436) (lf 8523341879) (lf 8523341879)) (lf 128108541542568)) (node (node (lf 96216999387271) (lf 95667712540696) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812916909) (lf 109964048269376) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 9003074047650059616292) (lf 13490512009) (lf 13490512009)) (lf 1144050110474928310)) (node (node (lf 6641530511650192507012) (lf 112160655638556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 6494001586253917896712) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 129755660517446) (lf 121510330671253) (lf 121510330671253)) (lf 3260709)) (node (node (lf 103364630315148) (lf 7379508369780556333096) (lf 103364630315148) (lf 103364630315148)) (node (lf 9076653868811560468630) (lf 9003083041655174840332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321375) (lf 3228003))) (node (node (node (lf 7379382255801213173892) (lf 98965710602256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 7896161322331974303790) (lf 128105521160359) (lf 128105521160359)) (node (lf 96718788228421268288241712) (lf 1441840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 130307833233580)) (node (node (lf 26939175854089) (lf 9371900836136794882072) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049777679) (lf 1638472) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 129753513033766) (lf 59928551661581) (lf 59928551661581)) (lf 1153061708313116862)) (node (node (lf 84023517546404981246148614) (lf 92369580261406) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 9445624753240890982408) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 135255903092846) (lf 135804116066455) (lf 135804116066455)) (lf 3277107)) (node (node (lf 999903581552427150) (lf 1376296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115288719529) (lf 140747018862606) (lf 106115288719529) (lf 106115288719529)) (lf 1594336947366314084) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc28a438387160e0c2164e498d461b62183c3071c91145628a84b28f5b15dc2d247278e4e1eb277fc09105593bf60e084108ffb06440e743d1879a0f4421643c5878a10b23eec7ff0fba17fa3f9c7fd0fe53bee01d8e8d8c863a3277cc3c9048538e60e08e388b13162433e4ef78e8a1d4277ac643076208c2779c6450461392e3268e4a9de30be41174eef874a3bae2b686dc8f671ecc775822e8f6b1e5c3da8e889ddb11e42f581fa8e4f1ff4393806485bb0b74166842c9dd71f2c3b54ee98c9e1bd474c8ee78c161a6a3f1c6591ce21f8a772c2fb045d162630586b68b0f161c2cf85889dc715042c2472b8f961caa770c65307bb013c26743db87b6109c1ee4edf8046043c74b4edd8d6e0d8435d4edb8ed21cb63fb872c9db3002400281a09daf00140d143a38fd61cf21cfc3a308460e7a76ac6ef1da736ac0f74ed18bc2130c2c04e0780b6381a767c14f0b8a159a707c4771c1d138e27186250cb906a664581b5186106960d4800d03493b367668ecf18d2098c6464ecf84ce09bc6314ecd96962d0c1328b3c9d9700b410e4ec988ae17445904ec791ce0fd454e4ec59862322c0d88c468d7b049c0af46bb8d7a181435d4683801e02a46e346818d06180c3404ec38b6e02747318677058a3b0640487718fde1dc275fc29f060515662ac85a49d7b19a434d40bf811602fa75dc69f0d713ae634f862f0d713ade2108eb58bbe07f2759c0eb00213ac6238847504893abe23783d49d5b049c0d14eab8c023aa6301869a9d4f049c0b24ea5811603da751c5e10b493a5e04580c28dbf1a8c1b346db8db6182436f4dd99bb216920a4c1491d2d3a8632a824495e311a45784e9f884a10a474ec34509351e5620f87a50f293a6e1db88150f0b1fec3c24e998c9e1bd436c4e978b8a078a74ac2e905e20a8c0604e1188ea3842749c4690d353a4604580c09d1f0a8c0084e8d875a08c2745c46909293a2632284be9d0f0d742164e8580660582741c6510c193a060248e689cff1f6c3f147798ffa1de273ec2a106251f063fd87c09cf700a425a4e798c1a1a842d24e778c8e197a73ac45508fd39ce21a84809ce31ff43d64e6f9cde39c463b824918d139c6130825518bd39be6308c81049e31ba736c04b00fd39ae323865c803b0dc430a801d041139a6150809101ed031e2f584790dfd03160628007018d36f62388dbc9ccf178c36986fc9ccb11740b781ee9c7b115471e4e63888219dc3734e61886e16b42e68b218be6120c3d0c7d50fae1e82390c5dd0e412bc6150833b06311c86386849f88da1bfa24ec5730e421d4a0b4caf10e0e2c820b1c163001205a2042c49f08421272041c085000a020a72fc04b0105397601984b09cb7152472cc5230b05395e0478509018539562bd85a49ca717cc3788e51901e1f326f5c33b1bd51d063fd87409c9f11dc3804e4d8c4a12ba725c3c704fe090a5fdc615040d15762908bfa8aaf155c2ae85a49c93193413d82408617024418580f69c8f1a7c722c3cb0db9390e1b2842c9c83192c2674e3f86ba0f5a71ec437090538ee6c8895f013a24ba71cc127034d1e263f587889c6f15042d24e358b8616923f3c7fd0fcd147e28c851f0af2169270fc633006a12ca3aec7ff0eb91d8e094842c8e3f1c7c3b147598a46148418c47258eb217cc39287d88e9f387c3a74e338d0a0c62718c7cd0be538be12286510caa1c02716c655048538ae09681a09c53049c0d04e278b82366a712c2a106720c62711c69901ea0c62710c44f1b1d387e40887cc9c3b05640a480109c3705140a980109c33182c35c4e1785420c626c7c5c51b1d38563e385f29c27102c2238345092938462f480f503f9383e2f386990dfd383632b82449c17112424d473b8fd61cea704c69f0d6d1e9e3ff87a69c0f195c12147c390221f0a702c7450f9d1f1e40187ce8f8b1f5c3e347218e421f12701c5c71c0311240f247a9867e125a3b0c7a90f961d826ffc4471bc136762e38d9c9bfb1e043fd87469bf70cfc6f44df98f021fec4034df785420c526fac6490cb937ce31186b90c121972332c6010db1198e33186010cc937c66cb880a9bdf025c3398de09bdb193c36c4deb888e12526f4c40b0929379e2038da29bcb10ac18e4de3817207926f0c2a105d937162298dc49bbf372c2404ddd8f361d1640287448e6f372c23f47238f42042439187369bb7083422582e69bb304bc0fd4dd78a7a15ca6eac0bb042e0bba6e9c35d1ba30a84225842c9b9f16ec0ec4dcd826606e26e5c8030f353726226814d03c5371e0f281e1089a05926e2c359076d370e20181ce9b8316ec3724dbf82aa07426dec18903f536ee3ad87db8ffa1d923d1c7250f451c5e38b87db0bfd36e6034818d039d1dd63f787749b6f11dc23487108ee720443b94db5824e00426d9c5410acd36c61098298900720144014daf8f3236b6408874e9b57205c3abc7d70ead203e408880e9b53025c1764da788460f5a6d2c4051b47111424a4da188960ba26cfc80f10221e626cec0bd1b37113c0f24d9988aa10d4191848301321e840ed8d978e461d2a6cac09903b604246c9c745100a1cc26c8cd91147e026c4334d91813202844514d8f829e078a6c6c60b0c0e07ec0c5848783121b72242c487082e12126c5c5af086a07626c4c5d108ae07ba2fbc07b03a117d62fb858d0be9) (q (ReplayFast.packedGroup 6 0x38ca160c73d0ede0b02181c36f06051dde2f3849e86df1d5c3bb41dd86de0772805c5bd1f4940261198314a00f02cc70150058686379a731c5b71cc537e63588df8846b08d400845558f82155206dc4f701b5400e11c8eaea00311643774fff87de39d27a7c4671e9d3fe621e86b10dc915ce3e285729fc30ffc24a4115889e02c40ef814102963e7c2ce806700ee00447478fe1022a0252057c0af1ff13ff6150833d01ce1a6423b83189ff708341cc4ff9814a004206dc0db01293fde11b83d49feb372c3734ff38b823f1a7f7c5c11fdd3fc60b581c89fdf389c0f1802b014e05040084df9887a37e43724fed8f0a1d4a7f5c62f09653fa6328823e9fcf17040f14fe3889e3f8a7f2c54502613f8e2e08f9e9fc302c40ef82ed05ce052c7ed4fdf85da3f761738fdb8c5a088a7ecc40b00d2073a7ebc4430b7619cc3734fd5829a0e727e9c20d07353eae223833b1f553f462a085829f9f1aa41ce4fcd8162077a7e5c05300213f26265818f0b0d3e5e3028f969f8f176c2fe4fc587261aea7e1c5df1b793f0623286ef1b5607c27dfc6c516393ef609a81d89bf337e41be4fbb87423ee621582e89f6f12547dac42905d13ece236870d09353ec60ad81e29f5f2a042508a789f5b0d0c7d5c46909353ea62e08f289f4f1b143774fa58bb217f22d8c4390b62028409e81dc9f47102c1a580848f8b1f1440b421f8c62087a7d0c8090f22140a7cfc0b103c93e761738f9b854a19f27ccc0330ffd3e5e305867c9b47119c1fc8da29f2b00c410e4f9382d61afc1ec4f9184660c4a7c7c5c11c013e3610f821d0c0200141204f8b8b8207927c4c467080212627c3c09d019e0c947c2c1f1021304246e2c7350ea913862708dc49f07188c3128d529b6b01446da422f8c8a08ba3f5c12906cd0c4602983108fcb17940fd472b8c4e197a252c54f0949196602987ea8c771cac3f2863b0cb13c9e3198f269f0317940fe4f7f805e12c27bec633006a12da7bdc2ad08593de633782ac9eef005c0324f27806a12d226dc4db005e3c9a772c6411dc93dd61c7822284130dcc1044f738c461972104c61d04113dc627886709edf0d741ec4f6d8cae09027b5c2cb08593da600f837104113c060228f009ecf16642c24ea3830a04c23d5c5411d451c7e3d5871f041108161028f2f9e5e1d6a7b2c63304453d8e22384951ec310a41764f5f805213940404f5d8c6608827adc04b038601f27acc02704393d5e0a6844d0b8e078a7aac7150e1e122c3804f538c8a011c17d87b286230c4432882449d5b049c78f8eac8fd70c443f54f518022064c07b4f4f880212523bfc2c70ee21dfa7a6c5f10b2e1f3a7a5c35d07313d2632a82408ac3158425b4f478c0e19f27a2c66f011a0ab27a1c46b09351f7e23587de9e83191c79e4f3f8b8e3ca279ec6210cbd3cee239842c9e73124c1aa4f378e8a362a79ac62b096d3cce1df81a69e6316f42b24f2f9ce23a2230dc5eb03f9129630d84a48e3310841ef40d58e320352796c0290c4a12ca795c35d07353ca622481e29db711ac0fb4ec388e207da730c35f02611cb62e381e08e331cb438c4e2d84f2013418447bd8c261ef26f1c5df03f137160278e409b2b17ac0ff43a389e60252001c3a3000520462f481f8900b1c743b540d780820be41178edb01ad1fde02187f68f671ecc74447ff8c5612ca3fdc0a300211fde744864505f21eca3f7c5c103c10c2618487eb8ca209023f0c5e908f207f239dc73b0005068e0d181a708e21f7e2f481fc8faf195c26747d58b5e17c23e5c70b1cc11f2621f8d948f7b18ec716455f8c9e157a220c4411d851eee32386608f73171c6f147a587c637123a6c7a50e991ce63d287388f6f1f5c3ea471d8f961c723c8c7ef0f751cd63f787348f031fec3c04597900a165a3bec8050ef91e3e40287b88f0720443c1453f8fd614fa38dc7eb0e3513b63fb84ec86b71ffc1ad45ff8fc217fa3c6c7df0bfd165e3e485968a7f1ef429f44ed8f6e13b220fc78f083d1dfe3c8841e8efb1e3420f435b8efa0d6a38dc77f06b5000e38d80028e331c64001471d8e3a000a779c0471de53a260238e88803b099400e4deb88d237aa185c053061537062218dc087a7015c1e947ad8bce1eb2729c6531ca5392e02b8e4a860f014c1834e6788e6399a706c05b1c193c9e28684b29e4b10ac21483d68fc718e43f184ba9e4715042c04f218302004278fc0d90021397e0e1828b1cbd374e2e2816485e313dc2d242eb85d61094178438b8c560e2a3c9c46f1ba51d2e3a5841f0fae1e4a3cbc04d04fa3be23b6c7970ed93c562cd8580877b0ef42164e7f8c9e3c52716c2591d1a39fc32c43d387a638b278ec5a30b153c6e1e48f198caa08fa341c5c70d051efe40287be8abf3b9c36b45598abe156278bc2ff045d3c5637a86d69e27015c1e98ea09e2303b40084ef98caa3be2787c66b0b493c36334867c8f5b1a64727457d8afa1eb2729c0590afe133a330c28f0cc11fd62e78e528fbb18f433386c70fba1fd2785c4ef0b491fa63fb87e88fdb1d9419b478b8eda1e5c3f6473d90221e2c20f47298e7a1fac3944f09804a01fa3dac46d1b4915ae02387b51de515a62b4859b0ad51ed63da876c9e0f17140f04f058c46192432f4f038b4616842c047798bc204ac2c147658ef21d92780c3ab046114562d185808717) (ReplayFast.packedGroup 6 0x38928a3c5a71b914516152842ca203175c8804f21830e3c828a1c049010145060a181510021442e05e910aa27f02dc008513d82860544759513b83023f92759c0f11d6544e61068294a26f179c37f513583a2072c02580809d9f150476751338b761b9a895c46103e13c460798f109ba30d7c6e840ef8b76110c89581d881d303bc0745131842e05441cf512f819e118486f512d845231c2895cdf11b8144a610b8e90a24f3a940028e96a24b015c12051238bd636f2890c6b70739447e0a3815700210c562158314a23b3774241511b831242aa88ccdaf0905445e33482e88c3738bc029861aa22b10ac212839a81d303a4008511383f637640d3511187360e7401882209c4b11dc87382a101ea42ac71283d30639443e27a8670a21b0d7c008510b8b8e079a871c6a907411b4636890e29c9f051c00844f3862a442c18c44f189e213cc15646a19c9e169432986a10aee1b725fbcbef17da093c5fb510983c644240f2510b80a6090a884c02b0185441e6ee848488830cc42205105841a0a5a70bc4771c2d440e1b0842ca203033c0f850ff82f607aa87ec6050c021b7287dd0cd074143ae22590eaa1f3015c7174f6b88960e047b550f7801e069a87ac5e70df143ce026823ca1e31c0c70750ef86a23222876c355191143ae17490e9870210b2873c5eb08f21c020adc15b03cd43961958e3ca1c71b2c30650b58b8a42d27b8c2a51ee1377e2298ddea1c31e8c24050df8baa07c286ec45703e1436e06481fc888310dc7318441101a10743d18482a1b311c421650338ee240ca86bc16b03953ec62268fb0a1ab05ec869c5d503dd43462dd903ca19f0fd424250cd88560bba865c2eb05de0a841a950c9829a11340f350c7889a078a7c3c4611f0d04568518114a18342fc8605057886e415a341c0070d0542462359090a10717346eb4e198656386225fc03d097d40662399018846f01a411b502f8a8240ba82ec5d520b93f062eb8fc09fab11347ea4fbd88763ef27e9c44b1fa53cce0968f329de30104778505b887e416a377c5d70ddd3e9e22f8fa6a0fb110c8414ff9809e41f2117c047045d3e0e3108f82894b16cc7fc401f803e12927cfc44f1f3d3ec62e28fb0a18b11ac75a50c38892363a855c5e92155158631785609ebb00d47ae4f2d89ce3cb23ebc05b0fad43062f580c7211636f432786dca17f11ac82350bd8b5617ca82dc5b920b542ee2ef85fca17316e42408ddd20b542de70f838b05cd42d60f181e5011638720acc15903cd1bbe23286ee9f9f110c2dd8745100607647e78dc0a16716cc09b844303b142c61198eae9f4f174c7d350af8b6a40f2856c5d71b5a203c0f783af0ddd36562dc8d94a15711d407a81fea153194c2bb84cea14f1c24852c5cf0be13fbe2278feea14702c480650a18e2a383a84fc16f1b11427638a80c6a13717343ea5099833a3b0a24ec49d03dd425e0f88dc5021542562268d8e827f021c00c813ea12717540b881eea1230d2424d508f8bd2423607281fc9ca317c472886ee9f2311bc7c8508b8bd611e437e50898f4217ca843c18908e20f52842c42b084608341744fcb862a0c640458fca9f73112c7dc839aa10716ec0ed508180a63a8283fc5c703c9365604d81da883711e46ca43bb809a09e404043b98776106c1dc468d8cce1a32758ceb103f541f626f906c8ac300cc2b0507b8b8613bc3d54f698096049c0df81a6946b05c40b989a68b1318a42c4482f92a2026451a44a38c3e128a38fc61f00421c7a3d9c0470f65128e01084a28e3f12941bb871e8ec3008430f82068947128c3b082068f6719143d9481d8c3e3da240dc81b103a04dc417481b827a04e440d5079805a004283bc50b1c3d41d60c881caa0e706fc03e507189d2198a837cdbb040d12fe26a84bea0db046c0118080878f015c1e3823ca0d7175c0f850638b76110c3734f6d9b5e1202504c05b1ed9226e3cd847c8ef7364441c43378ef60cda3f6c4ff14111cee17d87ed1dc904fe39d813e90c318ac01484e520c520ce44d883301422182834c64d0cbd21d643a88951c330c8c432467f9c3219fa833c6070cb941963348e82a0c7142c259477b8eba1dea830c5d10591417e22b8480a0bb05c40f6505b8142076a82cc62b0c52158a82bc70b0b5a377c373479d8f0a1e7282ac5af1f79414e0ca819b002141461538318a09f11c42f2819d03f541362d7903ca09711c40c481f6a09317940c581f8a08f17940c581faa08b11c40cc81f6a08716bc81e90419c0a17ca39cc74f0be9106639c87d885931c940f842c385921064161503f901e36b4232901703e21a14064852a9e3b178478e852aa07b10fc04c81daa077179c37e503388660c8c81950398c62089211bc403046e0a4a81bc5e1099614aa18dc699062f0c6c2148316a06b053c783500d889a4032819c29f058940c611983daa0331b4c80c4aa395460f8c560502f829e1592816c5c11b9140ae6cf86eea05302cc0f0502788da1c3480f5025853e0c9422050238a9204c26fdc4691bf540860128080a03f11142038498a03b014c11e501b9ca61f5c1eb45558aaa201a80cc19107b1405e23285d70de140562ee85fc86f71e041bd50138bc6127a808c4f70129403e2348343092940360a681de9f9f04cc7e7500588d24012773c6091dcd38ce35187ea8edf111424c436f8192))) (q (q (ReplayFast.packedGroup 6 0x180431691faa2c3178491150b187ce0df20f3c0b703cd3b56237823308ca175c8588ed507ad1e762f485c70f7213bc6ec9160876b0d64229922d0f3a0ed2934c20f24d1373e342926486ef0ddc6e7527388e6179c93686910e013a7623684471d3949c633982ea9bfb37f47de526f88b60d643a5526d8bce183436886950e0149ae3698ee2a4d302ec17346a58d4a15241b3526786ca0f5a932c3390466498e2378df6a4c3137c03f525f801e0024060525d801e030292dcdad101e0dba92cc70f1f553f862338fe08de7174c3795157886a455a92bd2311be2129292ac37521c1494e29281f6a4a3083c05d82eaa49f008c060524d8c021a6a6f4c46b1bd1492e0b98e9aa4930d142359247888e126a922c6d30f591c8e0b881b8883f1c8c242437b86f6107a7e0c0c91f81490e34f86d8a2cb11cc8b2524188ce48fe1ff8496861b08cc7c8831708560c32818c0c902d60c5691f8f9083db07b40b5903121621bd418a43b388ba1e0c6d683b303d6089c0648312a47f10ac85851fda3fa1d1a1bac44306e90c3e2a2854306cd02461878090817f00ac05f4e9b88be1b1474d8fa68cff18a433f523985ce18b491c523d85423784174802d2477189c1115239804e088a7c9cdad101e3e4c215836ea46f189c1755235832248ce2f08ee286eb1d144018dcf06ea37021bbc3771b8148c621d85b5027a0762917c5bb027a37e2916c453090137be22185bb0e8a200c6f7436f88ca0dba86ac45d21a91ae630086b89bdf41f46f786e6a4573c647f487009ecb00d47b243798e8e1e041bc522988d20cec24b52279016365c7de52258012003403e51dda3ba3232711c4751c45488e29584c30a750b1621982c48cd719ac2955221873a00c41cd521f8016001406151538426454a90ec5d708ca07ba856c465215941ae232906a8f67134c3d942218442009c1cc40f58bd603d485586990f5a486e8d7852d1ca548663138623073d485e30586070db948563a087528437086c1cf52138caa1b72186c6f506194846153901089eb13d43d54fed8bc61c02760cfed076508861cc863104410b1e76082c68de71b14379430d861a0f5a0ccc19903260042907c0c520214836121920b80ae0c4a904c02b005a0e7a121c243063138de2e18e369ef32d2c59f824f167902460488f78a40f1a7c33286b6a40b15242d251618bd24582901c433090548062f091aea3ff1d4c8fec7410371458e7d8844d0b8e3d5c3dc86831c9e431a7c9c5d708ca3e4a161ce631d820b0a7c9cdad101e3e4a318c3990c620e722c5c6bf0b151efe2f491628aa31e3c3df85010b2a15427fbc4711fed43661ae90d8893b175424e42c3813a19dc1614fd59faa109c80f51fb852a0a74026824489e313c421643038d0a0c0a8aac15122a947e622c8707090547de02881a0a3eb193412251f39b96120a8f8c46b03f947be2f48dbca3db195436c51eb88d6379a5aacb6116aa09945b15193a3262d0c638825b191946a632391a8a3d3377424051e785420ce417451e59b2604328efc5b523bd478e75280051d2145ee8da802322f547860c38810a3bf04dc0ec51dd849e31c211dd0110d2e004411d831ca3b70124026831284871a5c1218312a3b3063480151d79f6a125a8eacb7119de093466551d388d612628e8c5e70dfe1bf434886d0a39f002c11e4ed58d7e05ac76a51918c92464436c45a18b4247360538094a397110c6ca51c984d209b41298cf2a38f3acc4084c058886373a5f2cc05075e2f928e2d10f0c19470e387808496771b140b98b3a893b14f424e44f38d321eb432a84f29b5711946d551c18a52161a8dfc35d07a9438e22190e2a2df36b48b751bd83f601440fe51bb8896055c05b81dea37301f48da802503bd46de400880f1f4d321617f8c84a36b008c03e51b39d6607da8d8c5990b3a14aa8d2c44b234946be277852aa35b012c0d051ab9cee197c8d4c6490e01469e011807ea34b0864311839a848319540298240a347204c7d351a18092467403e46fb8cbe39dc32486faa33f0124040919d800e03da8cdced9009601f28ccc54b0b49465e34287769da717542328fa702f63b4a8cad19504c6095c62f5195967e092c59e5193a326096412b8b4aa32731dc1378b3ea323181432f518d870e10b2843c189231a421a8adc5e903f6456c0fe518f84ca317a8c6c3d90caa090402981f6a317112c10b81570731462602581a6a30f193c77386d8a30b008c173518388da1262184c057061146060288e689b570a841898df701921a146d5906a9f7308647dc517f868a36928bec345010945ee00580c0894701842515179853a0a540268ea09b5736ac80b4ff783323fda833c62120ce19f28bbc0b705cd45d60b783b682b717140ad516f8bae399278dcf1b22dd45ce002823ca2e33c648b7ce0d047a015c2c3516d88a60fac24050e39b9e370409990e2a2d745ac0d3461b8bd611e430d516b86be049c1cc516988560e828b3c4370dc945963698700a2c7109c1af91619d6607f28afc155073d433622590cd073145761fe9074a2b7060475942a98552443a8acc0c70bd611e429281fca2af44746ca515584260e7a8a9c1510731454621a8d94a29f012402881c89f271bbc7c981ee8a2f166c2d18516a29b1d14198879b09050dbe80b836f20d5452e0c590aaa29337c483e4e258d32) (ReplayFast.packedGroup 6 0xcd2978c04900fd19862748660a23b00841044c7198c631c41268b42a05744746c5497588b2174c8158974a5df394c0e752ed88924a5a975c5a30b3a158a581ca450cee2c0a974c461019e174484b52e78bb23f42955d2ab20414b8e97189f4a3af111c8eb52e5888a4af424c52e3919a018442b52e19c0a17ba96fc16f21f711743924db38b7a36ca82cc44b041a43ea787d0591e1e19f277bcc051dee07ba96ecfbd1dee424a925c35924954b6e236870ea5b316bc41c52d78f4217d22aac4a50d621552761c43b03b107ce23281f28483090476152d588c62d827eac4071fa943fe22e90fea2ab10248aa52118892474a89dc145227542ee2de90baa123111c848505588764152076c0ed24210aa634982a8a07f175c81f4ead80a23ab27a8c0511ea1406e02c901a8743113488f910d07413ee622f8a5c8e5310d43944c858b9e2722611c6231f71303622c845508a6299a603c9cb180e308c17d8c0c9397272c6428ce4a5a710fc0ed52d188420f628f4c98b20b62452394d1e903b5050e0a18728a567033c95952cf9be2398a966c457212536a67e7907d085636a2739c4571ce521ce731885e908321cc420512b819e44aa890c5e10b052fc62cf9120972f01642674b278ba24102592cbf1164a2c9c0808b96a597159c2b286b5005e12ca964d21f03c947162158361238919c61e9858085570aac33852c7806a12c2962c5cf16414b0e21a8b20a583180426752bf887e0762508c32b06622842761c3d31d863c6248ec74503ae247295ec42708420e6a28ac5150a5544a622582e922520bb2904c4590fe93a2e2228e8a82b711340ad49dd88ca27728fcc54503552d065a08c8104b631ba85cc43f21712d7e88f81e294d33f3c3e7426b84d62d7a4bdc43503b520fe2d585a914f520f64bd883d066620fa4bac43723f120f64ba883c9267482474b47298a9229a20bec72902f9249e499892706562492499c331064a24ca958c7450f9e17d2933c191237d477670f84af1cba18bc1cf51c98c46189c1cd4e5182ae12c26c8c62509692dd63628aee96d336444b94b6390d221e4191889892b316bc2d585a912b100d601a8b6896c3173c7284157889a055c01781de84d747245b1825504d62d825b1d1c916c609445ba519986be0d848cc50e9886e417a7ddcf130b013cee23087249d6310240aa85f68cab19547898eb09d470d7423983d494d30d7c75149e988ae120a439c86b21aa21ca1c8c38f072120fe41f832d12f5223e8ee8c6290df001c00280f690ab21544378333065229a2437c88f064e21ba42ac85513ae0cac4f44d0f8bce439c23c8e5303f533ce3e7874515ca28c482d894e99cf329c63a82591915333e3a2905a9983112c7dd4639994e18e465049818c5612ba1f4c9b107d2260265fc4730d96499a592c0ff01fa2c925b6c3310666274a487c04f004e0202423c74f03dd1c962e8872503dd20ae4c5882b013a0264487482b908e02844154b57804e450a1c4c38921d12d561ae8f3a84c7098c5ac8b57049e099c5aa4b5984c609bc12c8b5496af2d5c12d8cbe84c72d645b6824b04c62d525b6ccf3049a2dd25accccf1982095c5ac4b69889600bc01990fa96bf2da46718ce704de2d7a5b4cd0f16da09645b44d0f84b6095c687454b899e18242a551698286054478851398c4e188c74a82eb05d200ac8b44975866225d2680c5410f5614642c1485390a2214a1c8ce1f072215a24eac44d221a10b24e6c409227121b62e885f290a721b49588853139921b650389d5065e21b24e5c2fd05f23402428c9cb10a14aee30486010d6d47ce21b91f322cd41fe059907e92f725ec4c2832f10894ae6226860b1dfe440a95bce6313150fa61f489a6a5671184830485386420c9442942c98ba2115c16451218b4614aa42dc39d0d3e18c6318912090a34acc42d832d10a1272e198832b0666272a95ac32b178f0cc45074b7398262dcc07d8bc6a1ef002c87b52b386460c9c42752b186520c8442f436f901e36b4150833d08de0dba957c5c51f3d4ab60729048a55700340028166a553416c6ee9202a54f11c484752a581ca1f82951c3491c154a8617680311fb54a7e02b8582a53b119c24d5271827a0de49184ea99cee191c754513388861d14401907d2266025c9384efd9dfa49d2846c5e908d6423294dc35924ed3b2e7658f9503bd48fe224923e8ea711743a9529988da1dba817c5c5205d4a5e2e281e4a52b11248c1519d8092467403f51f7801e47da949c621052945de1079176a52302dc1e7c14b03bd04b61e7812c9dfb422c22491d308f217ac0fd83cb0fc2031c096842d01220d1416e8efd03bd2fc65d28b4101f62fc2947c1c303f5491e2369246a31348948c4528d804e01f2007c00f001a03da24fc5e70a42127a945c36708594a2614a829300f61972943c37306e230ea096c12d0dbd45f6205917ca4ff171c0a5927ea50b10dc1f184a51ceb372c73a476f880a1dba90ac18f0092073a885c44f22150ece0b783b283d706dc90a81eaa50738441a741598b8a113c05b81588de7117c379510188c64402896c3e522593e4e2378f92a5030bfc677437d88620df293fc0b903c142ae0ce90aaa4fb0b841a8527b886e1b9a93cc5c50f55478675991e100211d4e3a9878522e949de14f84390ef949d62248f42a2eb0d641f39174a447)) (q (ReplayFast.packedGroup 6 0x1c147d342b7856e2ea415d8ba305722e925adc5ad26691dc6191847c875f1dc41d78c4d189d0ebe1d883af19c51dc668983af18a91bc6407873d05ee1bc23a5c68525020bf417d8c0a88ff1d2c2d8425f89ca15a2126cb5b04be33ac1268b6e883b30e461d82551889097e12f824916c90b16404880d0ee21e8c162841d08fd099e1338f7918ee093463443778e8a200c1ba837718c5145628f8514966f017c59b4c838a42161a44dc77d113531ae07d8b52856f0aec63582b719050aee15f82bb18c14ef621083d4a77711bc1508319089e10b41b18365062644fe053913ea773027404d89309143228443253b7a766090a9dace071bed4ece005800501813db67b681eea0070d7480147918ba24cc23a4c1551b65165e2dc809b0e5116562d985968a0316e409b81d709421d243a387910f8214042ca8552a233115419192a8902f115c195911922551d5e22b84351026205c40c87450eae1e8c0ed906b01fa120a9d8c1710e494ebe0728810a75b11d407181f6a75719dc7fa538f88ea4e3a9d4c69915e14e9e234833f1b494e9620c810a9f1711242e08f8b2736078a9d1c5e9216b07f48de90b4a7431734839539f8a9206542c2539d8d9e1b2430650a78b5e429a9cdd2f3271a4312969c5d122553fd621b8ff50905453621a8099229a4b4a9ccc5cf0b521c1470ace1509494e5e38493609daf130c890431385420c4c6f08ed705cd4e562908580a7271774386846d0df9385e34c8e16a72310d46ee924c9b5f1c1c6d7538f8bbe3ad46da81faa0df11645b050158b82405224ec17109390b8e34a86910c1908c600a824d007641bc11842d385a60b8c2164ced93de1c1c50047f384121a743ad87f30d8d0ebe1d783ab19d9313662a83ad18993dde039806b002118ee1298ee48c27184c01d825b0c763dda9c6c08b005636d29c5c1fd271310840f251078662441c81e53878206364c0ed50738b5217c209fcc05027e41f274bc5d91e45211e2e888470bdd05f631e825120e5044e0898e9680cb1b745aa86d6807300e40d7812302fa01929c2c1172285137e14184dea6a316b42e793508aab16cc2aa5383805212c21eccf4907b208f2032c015007201929c0c5ed0e1d4dfe1f1922c9d731aec75c8564a6fb285c33b8aa4a6f749dc3cd53798236469a9bbc025009606fc03f51018c021b5a6ecc12b1bb210840f14b27886a16bc59381da8ac715042b141d7826e075a6d7d0e51b5e44029bac46d1fd93c762648f1ca6e710ac21283988ff702b43fd5065919e278c1f889f09daf18b48324b4b80123b5a1dfc1d1077e07225a0cb4126e62d2c1298c76a6e709b412a8b3ea6e30fbc19684849ff705347fd4f93863e0f847c9536f866612129b6c57119414dae198920286b70d6c39e536988e206241fe8f6ea6cf038c825533d8b5a4cf29b2c5af214e1e849264f379e6e1f3a9b1c2a1067a0c629b0c43107e21202983c5e5260d493621a924ca6bf11cc37f535d88ca424e39c9092a6ab119c9aa535b87f238fa940cc11250234c26fbc469067637da9acc0b105cd4d5e21f91dea6ab0fe47b75321a64231b29a9c1c30b0d4d4670a86e6a69f11247a747a988d21ea29a6c4011bd548263849208a697117c3fa5349a56241525c5cb7d17162dfa983c0e3260d2e2e2698b8aa68f11542414fb3888e3eca9a2c70f1f594d0e21f82bb03b539f619d8e7ca683112424a533f81c61f8299ec43716414cc62d79330989705c4625533b8b5e10d476453398b5a10dc7645337a5c248c299ac70b22cd4cce3d08480999f333c3e747c98b5e1f22998c5ef1c0a41523a7c74f0bdd4b7623092dca65f0fe424c532d9b5a44aa995c70f19711ed61a587b4a65310140425325888a4c92814c479208d33262e39028998b13545a54b5b999233141298b5a8e6f10f439b84a49b97372c252532780f20742842d0851fa537766ee81d8a64b0d741fc839ca2db10dc8b6532386ba0fe423383d4a6432d4c1268c7aa32b32b4645837318cd31c68ca8c70a63f1f3c98ec80309494bee2e792fa9bff0cec6ff43c38786347298dc5d90b053e062358f80a633111c7db5317880e3a2a73ec4691cf918662ef85c10bf9081e30c8206a62b0ae43b0530185724c02989c59903c52e862b88ba0861b11cc1865311994e134c64b530f9a2e135468e530d8bc61692985cc97194213545a44b838a4a2e0a984c34909294c1e23a81fca60b36ec1044df19be23012967d2cf20b5499e1fe9266a607111424d524d88b212026f8cdf120c545268a49062878734a42b88c50877b0f0c1de466d8cd219b418c5073875a0bec1164f7598fe2d2407f8bf4991b18a475d4c818aca3fac2b3425d84ba32041328c7c84bb098412e8c8c9df719a4926867c8e7700ec129873a93e7012c83944df89be047c48749df93e61ac44ef47f180623dd238bc2571df51ace35987170fe12b0656083eb15bd2a8e5518ade822300b416c81111d2d3dde26c8f7692eb1c1c4ba45399e4e14e47be53018c8a09247788dbb0ec1081e15c8206a5ff0134013827301014bf63178db2a5f71c2480048a18cee228297cc44903bd4bde3238651052d0e1e1c387ea98bf219442b832d1129099e7bc826704b6317a97ac7d70a321eaa979c5df08d607ea8ffc16f1cca0f9c8ff4e3589de38d23b2cd67171213546a743358eca) (ReplayFast.packedGroup 6 0x61400854458e0a2722a21c1850282072aa20c4c309d550fe747842ca87b063ca0a540b8e0a22ca7cdc2e705d618847cd54058e0a241247ec6b111f93986730940aa7bb01540085329a08e109c824818b01d647849f390229ff7113c7fd51c7a08e109c0c5913b238d2aae1a293289203240482a8aaa83d711740f54ff7827206e2727c05f07e606ea5aac3fb041a0d745aa93731fee462c1518e4ea01311bc80447578b761c1c3ab86eea62737ec38784f3854213ca909c43706ea417a1e8c3d10d46484a790c375249916868e58e0527b903a623a82a1089e4a44989940501d23c842d081fca62706040a09312a87710ec0ed5439809606aaa1bc02903a137a622383451bd14a462279290895717ac71a8545277e11e425554358172380aa19c40b068a4d02098c0a70b364784790813096272aac3588b12a86317444e0531786764c5a279c69909e637da3e3c5ad0be61f1c7314da98e8a36a2a0cc5e924fe171c6ec881128324e2aa16cc71285a464a16bc2cb05ae10b2a17ce63149550b631391aaa85705340e55429829602dc97c54278106098a359c6170d654e3e2e0938ea12f018484b450181361402a12c061021937161a2941a820b41ac6e28104a39b3dfc72e87ee9ba313dc8e641a79ba21e4c0d353cf86624f3aa11c6bb1959508670187b9029202a40cc940480cb440c03251d7868a475a593cb27267603f4164436581924ea2189cdef0f9d07b611981ec861b3784173831306ca0b4a0f6c30d019207b2a0fc0cf08c2017c19490969db7407411e80571db550763869014a79b46ec6e4900d029a166c0538f21279a109c09891e0a837119c1ff93408ea71d4c732541981523c827aec7512439087610e821f1eb9505e1ae83fb1da950363e690bc999f333c85e43cf8ff60f3aa01c4730da6502299ac0770399486e31784aea3671a4499a503b8d7e40ea256c4730d961c02255c4ab095a0b8ca0191b32436439a9f0c45527c150262f39408a0a711ac2f2940d1f0107ae0b781ea83ff179482981fe817302a405c8010a82b132c89047a18f4245b2684cd091b1d28ee1f18a3aa29f022c0e4914f00460042a09c14d028640343fd818f2823019c0e44fcd889e3f32a07d2d7090550369c681faa81746ec75954098e2a1bf273ace63064639d2730c549032a051c7304f1f830606343fd41f983f2037606e8f1ea80f11ac8ad540588ea03a40fb504581ba4112a01ce350a8a3aca70ece1d1e0d5006224846b21694ffe23593cd1e514ff63848480a7f70d246d153f9899601fa687c7e10a52343a9fbc5d91dc54fd68298de2a7e711e48ad53f18966158a72cd0490316150472c538f889e389c05381e3016e4e3a9f7cc9727db4e0c5a453eb82d64eba9f1c6eb074a4f8a9f4c6db195d4b0625884af000a4b029f3c14123c14f962e0844f1c4e4e340f153e38db61b14657501986ba0ff480c53e18656455a03cc07903914f7e2a382e29ad31c342fe4d51888a3a1a118c3b1046105a60b4870b02d21c1457b489b88b20a7c219889a922324446a884d51ad1244626c84d71a91242e488890a9a2736b44078d12a7a34f447028c44a7bb16dc8b3c705214916462528555101616443db90729bbf41c45a44a3b886e377c8b348e791ce0f9c1f58a9c91cf239c1f188f2925328ec50a925712513a361258e8c82c300ac92e8160a7b70ce47c8450b8a1626029ecc5cf0ba226f29ebc1892096071c06c80dd1c3537662f484ef0b8e3acc6ec85a4a7ab4ac485953d386562c829e8c5ab21494f3e2198c3aa52f2dc412b8cee9bf300440af8165014e4a5a6f2cd9d0a752a862d983e512a70d646fc493f9e220c7247bc4271bc923962d685f29177239449f88bb027a23da49fc1350272254a472c93f11ca04dc550466b8cd219aa8dac11b004601247488fef26f108ae17c804104553bd608791b4808b011477a41e183be078421093cd8b3207ea9e5c431187541fe226907e816702cc2e385e901ca4e2a6e9cdd303bd4ce638593389c2b16b470a53c988962d522c5c16b0b154f1e3f0909d8a4a427261cc47718713fd62d6870b1fe94f160d98b4898d72ffc6358bac9ebb3d7401885688ce3381c33853c38536009c14a40d5807e021c06a5313a62607ea19bc4f70ab1081e10382b9066d4f062918316a77f150c71a538988021b6a0fcc1f903ee16649c4539f801200140d34911894a2442935d0551c0a426a7c3c5e31f0d0ed621883b483af16d40eb524b87ce492a7c3c19124d518ee2e88f86807700ec31d49f3804a27ca9b5c5e5273d48a62239228a6b7119c9ad45638b7a158a838c28f20e14d663118eba83e7175c0f94f718cf23dc2889d1bd22250ed61f183b489e711dc27952c793024b1a5afc44d16bd49b6239926ca44718849114e519f623942611c621184548fe233923e96b30f845ac517588ba45d28a9c40922a5474623991d0a66b178c9ce86fc8e731ce496653338a823b5a962c45726d5452699985f09a131084847474b863e1d2c61582f91a11438604d9148a0570f848704f7988ee10b274dc44f26b13a4e1ac8e9a9a2741ac17e901699c711b4749437d87c60d641be41098136042262ac435205530ee22c8c3a989f1d14626c7cf2179311621d8d9498771c249624c398bba1bfa084d2d3019e04225d1c1c30b092d962498c7a8577)))) (q (q (q (ReplayFast.packedGroup 6 0x230438785e10e0647c4331848d092616b40e7819121f2464c3f848c18bda1c3ca4a85e123e217b429d8d9d00da123424987030bc22304a168a0922e246bc184c3091ca923062d68b490bea322c5fa88c10f9e03ec0da806112394a7e2d687f0a527052489f525d875629928c2c20f230901b6a4a8345088e01b424a846d270149462a386d8a38317848b286d32381478e2a08f551e2601fa04ac2a301293d5601480250ac93c4e025804f1fa13ae60118005041e38bc17592931f3939562f091650da6320a651cf130b05323626185871dae3ba45f84bfd9c1a1af4325829a97e7488c78646bd8536520414946a785360a4c3138e6a8b3f03fc5f94513852e4bdc12242d597fa321c07f8b5084bf3ae42b34075850a3a52036c06d292a17b42898447068a102c6518541091610141ff852d1dae3b44789812d04be0b546f29145041e01d414b865b273a1c3a12fc40507fe102c1a284471f023b6435e81a1164a0a1412f8c8d1d29068676c93b30341144ea4a848b080a0ffc2058345088e144c3538e550a4647dc16a886f0b0e166c2cf85a30d4a14b484082a51d02518473c865b04220a5a72ac6a70a2601b4a4a85e5091607ec2f6852d0a4a14749c087f78bca439c2e48e548d4f525428984d1068a091c2618f7504fa1fda289d49508161014036816309160d142f6853b0a26149429186a71bca467461888bb2616142c793850d05d537962f081fb032a3aca353c5e124a219ec38794851ea9144e2f6853b292a101420583451eea0a44142870f0d761a9c289850d26f218d402584cb290a161a353c44705d60b9c33d842b290a1a9c171937491b7238446d42d5a3ee3b5a036d495068a102c1ff84050916379422385ed0e1e178c16a85410b8a05640a491e303c607946fc806d291e1b7c8a2842d273a0b4432d829685ab17b43879495068a102c1ff84050916379422386bb24c2478c76b8ed1025a4514216939d0cb6084414b807509ca3a9c31a82d503bd478e2f18e2f1c1a4a7a8c7cdff28fe0ba27efc42909352c063828b0084ab329c63a825518fd31de21686a50dbe16120d0d25d034131a68f1886f1fbd223e4478c6904b2463a634cc69049631da1d1c2cb05b2243c79380270a2e0e8ca2391209e0b3c142b453b5810632c4a0293f916913f7619d82a1088e3f746ff41a983522d22466c921119a4f544fc4f479f025252254c02f09523e721b3c6011e8d07de223846b03ee06541b3943e8a5314a49da47d59b5a1f343ea49dd8b5a25fc95989dd20c1153e6188cad0a9e325aa4ccca704b231d2988d311194119b623482a1088e37fc176866d0cf93e767ce82eaa89b3834750858694ab4ecc8d348e18bea1f346d688c30ba2399452a859114bd230e46189908e9f17443a792d291b7236c46c939911c14fe602f92e293b344842658e8e84a309445b347f798fe31d465087f717e9232e75280512899230646592b311811fc64ec92b312fd18b617387f105db0bb431682e6a697150493048c98b5a4d2c46446a58d4a10b29a5d34b15a94f66008913f012937461518dd0931f3b5c9fc91209187263c2c888c2a63b16b49ec88c9214a1f3c98e899ca7b34f642f987cd1b5a4b4c4dc54978b5e4cda858c359026a42c2385c70b15e5525657994938e16517aa39c19506cd41cea398a709c0b41cc70290b29bab112c6ea549189965242435c45308aa21aa963c4af0c5e4b1aa48c081121e008c86654858dea5212a47c5410b020164771548d86560ccc4ec548b8bda42824d4c45908a626a2593c5af164e27129e3c5ed278d52263258586a90f24e49698914a90b3dc49ce534786564d1aa41c5af164d51f6559947d16355206313865c98fb2b9404d894e90ab215463e547f805a3a42a3ed23112e5484e3e787d90f46484a4d0c9991356164446248c9937a26842c888c89aef134c26b93ee998b129c27544bd80521ffa25dc8b115e62c344b793e115190c4625e8e890976010c63d863f17fe0c4465d4ca3a0f614ea64ccc991946134c6624ca3994613645a34c99992a326426b8b449713359c5c484d71aed51ee0148033039120d6063847924a5208e2f687149037206c41a8823026a21f2a3cd4471dad3de61508f789c5301447144de58bda379230fc2ff18e908c6321861f04612a4e473840f1915239e54988e7157551dea2589baa8eb0cac5465473a5a626c2549c8e7152551c638a8cbca8bf17b438a8cb0952723bc1f88a928cb31964a2f546f953a1ac4575546d87c645229fec4590f9a1f6485687a327f901562c38f6700aa51ae89f8d9aa8cb51948174f678b363d9aa34d16d1115519e45486b1110151967f58ecea8c7150489054618c02192425b84eaa8bf0d741ef46798cf619e4306539788b24e5aa2ed23b1eca13aa9d2d3a50be93ee622c84631f71516e25288fe971717b429d45918272164220cc5f508320432488c911171551661b98cdaa8af167404a517785420ce48bb46a78a8e1a9a8bbc44f22ed51565f89120a7a710c49e9537f88624dfaa23c18f288d514e0c78583009e0722a28c71319614986227859b0a92366c0f180b702c91f7602792608c2f203c3778b5b24f643a434e8617215a1f7261dc437187526ce2d485ab1365513e35889b29fd3063c7ec4f199fd23c649ba544d8996161aa25c6b1133d51262cd81e2a88f) (ReplayFast.packedGroup 6 0x17b48b085a3092e198c26191210b02192432f86050db2064484c8308892f01d42f6916109ee168c24b84c10a7601cca3c44c1892e525403a85ed22c2168c03685e1068a111c0419225098644842c08f81235a119c1e58498892f18d4a4a88f900ea17b48b0859d00da0d142238f8903ca45c416c8270859b240c152c06115fd0a1632284c080eb149403a41a18802101c24481c312f901d6166806d292a02140d0949500da0b3403a840b248e3aa20d0d495088e01b41668075034207de2338401092d068638e8075059a01b4a4a8ee71bda068429093530109068638e8ee71bda3aac16685ed0a4214ec76884eb0a8212dc0178b2480eb0b340369495088e23240428075253a10440d08f41227239da0d0c8c900ea06848bd8521059a01b4a4a8085082207dc01382191eb628248c3858683ef0b340369495088e3f7c17341a1859a01b4a4a89d900ea0b348b88b4113fd01d62f682cd00da525422380850a7601d432382870cb6282434d82a5222d01d6a4a806d00ea3a7477d40758a42232414293b3292a01b42238aab059a490404280750a2600b41088a091dce37b40fb81a10b0d282623691b280eb008c03a4285a92a0b340368085164a111c1428e9f05cd27de2338e4291932324a4a82cd00da49d418449d9888e4a72464c71d292a0b340369275088e490446489c5280a17442d685ef0e9e1f34532916f15212326a4a82cd00da49d438e844724823bec4ec820d0d0a146c93c85ad11924acc46d49d9859a5254223806d1d3e0ba238ec2cd00da491ca4a40cd819a032c38e42cd859a18d6a4a89d911f10b36a4a8345059a3aac73b8ee70bc223e403684472852363c7c486b722e237b47ea822313fe099c44781c528922e8a166c5e1292a23e4166806d08da399c37e86910d924e7431a89f692fb1a9476b4635868a111ca148d8f085a407c6e894470d4a1fac35d8ed725f2198c25882d905c218d2166d49511f20b344be89f7a92a276685f831f021327145868a8d021225ba4bec2a328524be470094470282166c4ec42db93fe0b6ca2248f9a92a0d147a3830886230abc2b68bad18da2e2c00d84d10986082c652875b1ce20c42184c9ff138a0b6e2e88903283e2a32138c26713fd02ae205829a80db01b41389495269a02aa138d49500da02ac2f6833b088e4c4a11cc33b1cfa08e49dd40f386760a84223918e81574e04a4a806d08d20cec1508447248a4ea43d68e230d3213cc07986c90d9e37dc6f593a704e2479c33c842d0d4a38ac76b8b8a80db17b4387806d292a111c18482db1e9e45c485f88f9001e21bc29280c90156130c381846d26ea379c36f897d15023b5c3528e8128ba4ccc2d686bb049a27dc504947695034604216497da17e4a7a16dd495061242fc47c800f0a4a02ac03684470bda124c24692151cd210b4387848d0926178485f87031e6a4dd48b886cf0dbe4a7ca1684e9111e0b6c10c91c491f317b438780ab0612525422388f91e9e3234236849503863dd247cd381292a123424980ab0bc20c2485f806d0e063cd48b88c8d031e061494f942d09d201cc7bb888f1d1e0b64808467b9c360742287c38905cd12a69468e6e861301b42f685e10a1e149418484a920390c2628785250bc217b418484a9a2ca1c3a184c309292a111c2f6867b09524e023fbcc7f18ea32847a98caa895301b420894950916143c28e8525015614b42f083090e0617b48b984a903f64ccc47c897c89534dd422391f71bca398410b87f71cde12a40ae8f048a1f17b43878309292a111c03680ab0a5a3e0438191af1b461b4c768854124c2058c35d850f0a9e2a028d7cc8d23363dd28cfc6d326b50c262f69495091a124c055806d0bc245cc18485250e1e4dd48b29081285a0124274928d111d0c2618493809bbf322c63a949904ae377a184d17301561784a4a848d092601b48cf9171061245928cfc5e1285a13a4447928d00963954646517380da27fa7b8c329151923e62c685ab0b5220fc4d9941f11f12a062d68a81256626e279ac1911ca9282622e906092fb25f44fb92df138927de53292b3134d25f646f8923a566231a467c8cf124642cc4fd48cd8c4248da262c4c50c92161a460c5e322c9143e7be84a91e6a3a52055c5ed0e1e143c29285230bc2525403689d711821c0c2f6916526ea198c29d91710d921b3ca428d9d168219e42d688cd015625f41758c9904323d92466d0bf20f6233248ec921239627da332c6050cc9144684c917303fd143ea4a844700da230428880831e9e17842f6853b09de143c2958ee926a619ee96d84948a1f14ec27785e11ff21324487852105d63dc4387867b0a1e39e49ba4511918201b405dcb2501571784a4a84470bda198c29d84ef017602ac288850d240a00442658c9913ea2d048b8805708ce161c1e48494918301b4a4a88c1123a275e8cf90bf010524762f6870f292a230429280c90bc201b43318493063e1c0c9ba91652102464c2d6891d217e1fc24bec9d7256625f248ed2e3274923062f6870f0bda525429d84ef0bc2230433d850f290a16949ef937491832824a4a85ed0a76178403688c1010641ec6ce8663091a124c1d1891d2556072c83a90f9111d24762f0891d235e1bd42c389f3009641b4866491d809e2472504d4950bc21c0c03685ad23e21fc248ed02129212306a4a85ed00da)) (q (ReplayFast.packedGroup 6 0x113c02a49d79d1e4f62279c33b09e526a62258b54879f00241e74997a36a3b7a4bec14b27cd0e2695a838892ef113c94948f994121dda476c43b21610e561ca918c91b7101ca1548c988123fea437c4671aa120fe2b693e290471c249b247f78e162c7a3e9c45713511e860078b1c8f1f0a849ed474b86763a2a399c4050d75143e6f582a108d20cec223850e8a2b178428a437788860dda395c5e11a010b1621982c48e3b115c7b6423b9e2208ea37fc70526a11b262d785ee8cf3115422c8457132d18de22a8457132518d622a845910f118ce2d68437229114a62d78435229113061f584c085ef1c2c54685ad15e60bdc29485cf0be61f344e28d13074514a659185ad0a5218cc2e885f30f9a36b4481909f0bda1c547338ad48c670bdc4e2462d87c242122c9c7a3098914a62f694030a52164a30ace63143914a62d685288b270bdc4d841d7889644cc2c981f6813f17442d585f30f9e1d143e68dad03ae477c04f841720c207bc0b680d48c2742f457245298ba217cc3e68dad11e60cd67328aba85ef1c2c29482f7066a21da294caf308aa0bdc00783351c3222847fa42f795e6039484c82f70b5a4a9429488de8b2708342094529951e298c2e7908922d90bde072909915e64a9417b85ad0a510bde95280e521322bcc2d682f68a532c8c2e785f30f422b5217bc43708aa241447685cf241241bc1d185f305ee1f343ec87a30e7a0ea424045138f8e398c33b85931f41144617a873c88ff0a7c23f450387c20c7c0fb44f9864e433a262c4550646480a260c435245912a621b8e7488ff10fc1ac847e892f50942d587310e6a1e3c3e985030b2617ba1d1c5ad18750cd6007833507120e8a19ac00f066a0e8e1a888230e1632221c4ca71064a28ba0fec1fd0852515c9c542ab89f20aaa19ace19178d0c466508ca71aee1fda185c4d90c25090e234833b05425054890852904850c262f080bb9c1a02ec89041f7900607da183d2df111909a63258580834340740d0425389522d02128c2511a2a33dc1298b7884a34a5c134825085b7119c99742cd888e11b49238f6b093109c6412888925be212212bc163186d088e63a8c7f04aa09248d4872b18cd07de7eb8da8834342648e78510817b1b7ca1f40bb9c1a3eea007c00f116101d61a284471fc101b670f90b705d1018e107870f0c363ae4149400fa92a01b47d5800e80ab442c05e862c801f003c296949500ea02ec4eb805500da111c33189ff151a0ca403181f7203a2d0205dc00f0a5a525403a80bb010642fc02e89ff151a271419492e88177015403a80ba80c70b345b5405580aa14b40074055a92a0c7c03a81a1217e088c02a89ff16022714546806325d1088ea4a85e100da11b437f8525292a01b4236844709325254036800f034242fc4e285d10bc241ec58b807513fe11b437e86c90dfe1a5433c8e671e323674331840704460e8c5fb80cf1272525c52d42238bc211b437f8a0904ce18cc24f820599322bfa0d0c1a100ea01b49da41a180ea020c2f094950cc601b4223846d1cce1bfc5048f190932104410c827080fb1d2c9404075a92a01d4036917c80eb003c2968075059a01f48ce8b4880fb01b4924949480eb5254036917d292a0d1400784ef00ea40dc036852d088e3a7c934807f1ee901d602a949500da003c74e852d09de1784223834516023aac0428e9f24d238dc25a8f750a420a44988405580da32c2007d49500da003c02a8447093611ac03a9013288a16b43a7807c80ab5254036800f010a0154203917d00ea32ec64484470936119c235845108523c6c63d82fb034203246348d8f107e41844ca41a197fe03f407f8bad16a63fe40e1945480ab01b40078c89292a111c24d846708d61144042807500aa32ec78d8c7b05f6068406491a116a6094c2d6906112ed06865ff80fd01fe2eb45a98ff92336515202ad495001e01b4223849b08d6119c157847b010a322403a8cbb03422ffc8fb840520262e2c99980548343091c17e80ff16a60a4413e8cb518f618dc19a8ef082172c448e5897280fb1c1454840558b5a236c3a7931c80a349442c3400fa92a0d1403684470612003c4eb8051217e3a040d08f89203a377c4ff4051801e41c4a4a8309001e01241a2807d10de11ac036844700ea4a3424c904f08220da42f081fb02d63bd402e80c90eee0c7c028810b0e661d0402a410998ea093c633405587c201740dd940480a332d463686150621003e1849495068a0c7c10290bf10de088c18389ff001e31c40e8923b029a0422007c06d292a111c1028f8900ea1ddc85f83450446198c184831f021242fc007805100aa13149288ed680a301440e08ea525f1088e1849495040a42fc007886f00da0d1422389ff1f12407413391930596101c24482230c0a4a2a102c3090192525403a806d0eee0d141858307040a21bc16d834516a631ec4ee82572642324c165923b09120e22102d495068a0c2c33184c309a20c24183807500da1ddc22382af08d6413c6f284990822004c1b48217040a27fca02805f1691081663d8ca526420814636430b863e0c2c0848309292a01b41a2844708d6413c6f28499203a104410b827086170c24a4a807500da1ddc1a28447092e0b6c0648b53196a277412d826f18f6324c80e830b0779125e908904f1cc21042184d49500ea01b43bb85e1068a) (ReplayFast.packedGroup 6 0x10c450d41478162113c8dd81df208a051c74790d896ab0fd49b7471b8e3617fa568c6c51111295e3628ad48c7305cc31c45738d8a15ca0dec1bd037604cc0b593fe941317b4502c70f196127863e3892e93bb185c58e49ad935a4b7c55c49d988d602c47cf834925f216649a091bd1c7207ea4e5ca9b145e112c19e8dee9217482c0d348fd8b564b7c56848f996ea2aea470c0e3241a4eb246ec7cf100650ba46cc4652761233e49c896d0c762452463d08d15dd230e846894e8f6b423457b463b88c24ec20d8c4350b5e174422b85f1229206c4392463980be0fb40dd4617813e2c3208ec3e71fed027e04f8e1102390c462f69258823b0474463809f0c2e43c408e86390b5617442f987cf1006003c1884639823a185c04f90f10ba218ec7fe809e8c2f185c08e94048c2f0474482811d0c2e047448285ed023a18e42d585d10be61ed43e64639920e18e43e6809f0f9e200c234834324b60a8418846178b5615b423285d10be61f343ec87a30f9e200c3fa861711e518ee3e388d6823b0474381809f1c1e18ea3dec4050f5119b63828a508c770474261c7051645084633b8988823b18ec2618211001e04744c5463b8f7a047608e809f0b5617442f992450c75047608e86390cd9047608e89c48f7b0844425411d84222c8c08e87cc8f6b203c6d6906b202e0324342858b0a32458208ec11d171519a62378e86842317b410887f70f690cd62e887cd1b5a0cd2186c32d13c10bb6237844f054202c419e830d26c5056622782a101620cf40ac8e9b1bc20bb47ed867d0cd249923dac21128bd1e5e96f8aba8da7104c1f48c928cdb321485e45c5886624221f9d06507e63b1a094c99d0b2226e206fc4690686382c387844906860a84058850f1ef23a6c2e2866d25f204a410780df1bf119461a18da328360a842e2450f8162143a31dc7cd1b5a399456a46398ba242f2307d2cf149d125e1fc874a8423027c23482110e061c147d68445164627142f18e670dfa1afc3284211813e125c7fe834308d2039c3d6869906360c64212900f0f2e048404b8211149d125e04f85ed0e1e3eac3408cb90cee293a04fc09f15190bde970905a813f16b458682f7013e1b4c31c88b10e06003c527863b120627143da84971dfa49d494c834e892f1c0c733863b138a186c0078681064a02742b685ed018a251c33b849717722f0429d849f04520d3c47c8bcf0cb6183c3f18bda8f6b18ec4e2832508da178c86d87c88c7318e459147918e8a51f2369c2f70da61b7e84689c48da7027c31c8b23120611843818e6715aa05bc42346518ba22b543a98aae8c731c1404f45c5889202c474d92a125f1151e231929a8a27027404d892e89eb4ac481e409f813e2c32261c09d042316ac289409f8612084404f800f141d084604f8211204a003c527421184220c26731880b0f6e17d2108c00f10cd067e7318a0e832f3a9c0ef414994b2415449b411d8986162a08cc5ab0231027e29a809e8233276446e409f99620bdc2f6870f013e42340a4866302321bd408e8f19195e112423685e30a4a146c2908c8324f23b642588581194e31d45fa8ca1192e166c0218d771f3e3ca40f287bd1d4e3d141c18c8a823b11242f185211906067c0cb87fb0b02166c0f24119889211b44608f190422046408e81e503be171472e8c970c3e3eba108c449092a10447d88e51192e08447d741498bda1c3c0a486f502920bdc1a5941b08da36942f185250a36320c93c90f90a8e31d463f82f917e9052617b834b283611b42f1870102920c24706908117e1052617b834b2836369422481490422151a0a4c5c5255e052493c84f50dbe2e8a2a3c6bb11c232b447e88d8813f0bdc846809e81af1944892409f8bda1c3c06b86f5013e150429085ed0e1e178c2c040d781ae0bdc2f6870f11823c642a386390232187e5fa861f195518e62a385ed0e1e035c17b88c11e32084210dc6b502ba086a2a3c5ed0e1e23042d589dd11b9035e17b809f0a82035a188ce6311a9095696f8ad481af0d2c2f6870f0bc6035c3da811f04221bd49ca421198fe31d417d8caa823f237449c934914b1035e2f1830916aa1484460409f8bda0bdc84682110cc61c3c07c85ab013e047c1a483110dea1a542928521190644940b58f3b18fe2fd412a8c750c72035a188c8c11e320c4208fc2f70bda4234108809f0cc617d43e787450e1e1b4c78c8547023e124c8c988ce8da716ac72a816b1e7628222a3c2f70bda4234108809f0cc617d43e787450e1e16ac78c83110dea320c0b58f3b23d10c4660381170a462d04188409f8bda1c3c07c85ab11ba027c4ee846d0da623048cf83f91ede1a54892421193960bdc2fa87cf0b561e441a585ed10061c3c2f187b511861bd42908c830b0205ac2a38f3b05c6242c108913291870d2c23685e311821c0463f8cab05fa0bec5fa908118e91e4617b85ed0e1e03e446e87b5013f230c49c8791013e295a4e5c2f7069617b42fa87cf0e1e16ac5028a0908c23cec830816b1caa272c37a8c82939703244e58e0d28a928162f685f50f9e1d1438782f711ba1ed449c934920b628125e3c34b1b492e8e27b8f7a96ab328c2c04a8f9d5639aa2c5c80f1b5a178481f921d0dde168c2c54a818f9e28263a291e890d31744667483ba77220ec050886893bb264c4ecd2df14c506c60d88f3680ab))) (q (q (ReplayFast.packedGroup 6 0x3e437587e11c221a040788b8b09a232a4292852321ce32ac65086550cce18fc63a8e890f621fa4345401f803e037c9e38a08834f116c1db412985464f2487b401f9412037c712801b01f2282406f85eb0c2e069c3f0940101e203ac7768cb11716149429184d121ce328432a8c751d121ebc3d38129273e43f46da84b71862325c00f8e09195904a62688447074a3714094856a834f25bc2d5801b01f21e842e685ef0f9e1d148e54197888e06641fc8f4a8233111c0cc83f91e55037e00d80df141227742f690a10b5617342f787cd1b5a41ca06fc5ab0c2e2c742e685ef0f9e200c06f8a09256e179c2d585cd0bde1f3c40187450f9a1f0c6d680f9225e4ec40b8905d082e03246ca819f0d321eb435f8575097214ac8d884f713c2112488440df81be03e42238a0908da04648bf8cb11716179c4ff812988da03e402f8b492372013427482230926339a08cc0df088e282430b8119023f0a847bc86990f5a0f446fb4119938a16ac07c87a10b9a17bc3e887410f9a36b48978171023237143f88e4f14b1037e50480f90f4211b406f917f023e125c279411f8b5617342f787cf0e8a1f346d691cb290d037e07c85ab0f4217342f787cd1b5a2714897905d06ca047a00dc01b1412185c0cb812901bd065e00d80df0d0232a484688a082b302440cb40df8036056406f415b88da0cfc0f687a882b316ac2e685f10f9e200c7318a4e81bf006c06f4129825216ac2e685f10f9e200c952887282534a9445640df8c2e50c42d588dd0be1018e7318908803704a406f801b00c6225c2258a090c2e02c40ac8eed0fc24e7c75681de82b3185c0ad85ab0b9a17c419a89b080c704a406f801b00c6225208ec2cb26e5018e50480630bd611e42d58617023a0cf41a3861b08262bbc2e685f10fa22aec3a0817313e20d1c1f681bb00ba50b208eca0900c611e430b811d0542038c485841a823b018c504861b0c2e16ac2f687152116031c90b90fd0c9e183433e80e50d3e1a8c20d816b15de17342f887cf0fa21d0408e820d210a33041f08dcc823b112c209811d073a3da4128411d83ae246a031ca090c2e3ff42d5815b04e24b7c4d8401b8896282430b846d00c6006c08e85eb0fc246ec77691bd21ee36d40d389d5221a077c30d82d105ba31d46338da518fe092442c411d8b5622b42e685f10f9a36b408e8841028f1d2c20284f2823b18ec425401b88da112c1b482af0c2e0d2428789d9016224040d28bc703be31fc1c78393174e319c6568c471f3a3e6c00d861d0c0243f4653820b047e32bc130875b18ea1f6c02240639412047411c8e250c2e282408e82390b5622b42e685f10f9a1e0c2f6888902e6018c555908b10ae1afc1f681470771018e30d85eb08da018c1a2849310ae3bb48c4942c80c7186c2f5846d08960564202820d00c63a54911867d17e6065e90b90e682b3215c2f5846d02b246f41294159889646a479e91390cbd051e1148876823b42345048ffd023a05644e2411da11a185c47e89c081bf04a450485ab0c2e037c0a3844f04aa17342f887d10e82065c442887b02e64b7c08e8845112611e42f590b4832f065c7fe8b1284e3297431d89a284ab051c456815b032f02c42278eed255e4e7c0cb415b8b5626b20a3cc6915dd037e0948a090bda051c0ad80df1c4a08e62d5827082b7056c6418a09267e16ac12a8bf682b7282430b88ce828f04a4504861702b6051c45885ab0b9a17c43e88741088e11b448089d901620f840ef81330e4627120adc6170252051c6418617028e05648468bf682b316ac31d8118828f22b447e908d137d04a60948793025216ac30b815904722bbc2e685f10f9e225c2d581470162056c176853d0b9a17b438a8bd90b2a13f46a78535258d08e60ac81290c2e2bbc11c8a0885db26ac31d8a6c847316ac2e685f10f9e0d742258b130332253c10cc8030e8a438a0dcc63b135d0666106844b21b20a8c239835d228a086410b86d10332439c32c841a82b304a41ae844b141211cc1fc8159047224048c5842d05462ffc0dc8848847304a40ac93fb08960fe42d585cd0be21f3c1ae8fcf106d06e62d581b882b304a430b93fb115904a650485ab0c2e04a41e082390ca217342f887cd1b5a225c17681590192038c82e89a08ca3185c4568a9902b2164457442398ca208e445680c90b9a17c43e68dad20ba389442543c1825228242d586170782233c2e685f10f9e1d1441885ab0b9a17c43e78745055e30ec4e5893c878304a450484471ef237ac1e087ac919f3ff445641298252233c6388a0908e60f84458890186924d02467c129119e24046344bff83323bb2480c3e1141211cc22393091905233e30b8bff120104a6467812918e3225c957946f28452c4e2d589b10c7629ca094c61714122c4c09488b0837318ec43b41298b5617342f887d10e8202c497692f902661c8c0dc816b1dda04a2589c8ad01624bb435d8b131959233e30b88cf17fe31c4641483190623ef443d4c838b5617342f887cf0e8a21fc82a883898e3233c8468c698b5617342f887cf0e8a2a7461dd055129d2ffe46388ac919f24044678bf78b5617342f887cf0e8a296e48a8fbd133d233e2d585cd0be21f443a0863b0e46296c09a88ce92032404a1890bc92031f3c3a2890112d92e8e327806494cf0a9c3344a27944e13145334b758866) (ReplayFast.packedGroup 6 0xd3c256860304261adc0ae8f4a869b086483d834d12dd0626222856b093504463f080eb08f217ac8de844503ca1e7488f811107f206221a6d2b1209a42cc523423d864a293a0abc8371c0a229a06cc5c9233100e620b83cf0072423457b80d9255a055a01cc3cf082e08f401c4169907e222a01cc89715ee00e42f68463069a003c2db81690ae916de35f936911f115d62d78b60869b17b40b480390b9e410c5184039807208f62359381203d00e62f68169129e2bdc9e6814d218e16646de85ed0e2600e40abc6db11f232ba01cd00d1eae487c0a690c70b3236f42268d8f03d215b40c5904720924ca42138edf02ae454c016834d10a608f46658b71187a475462b8d1b007227b425089ea8ae7185455a43cf882e0f3c2ba908d0ae6086483f894e8aeb105c1e7857515e504462359341088a17a48f881fb237a03ac88f92f902223d2c8b545758aea240a0f2c1e50c2d15d610c85ed0e1e15d44b74595a0f6259a0f2c5c71e52414c0f2457588d6367493a856b8ede0d3a1e7c3cf082e15ac2ba458f9f4e23a22bac2190ae74234479456b8a620f3e26183cf0a7f086448145358bfe1e3429f84ed1e990f3e20b83cf0a6a16bc58e909b0f9e1f443a288030e8215ac4828af511662944221907d180a1b94373809702661aa4339932520b22b5c31c8a008ad7413445945358a6a173c2d785f10f9e240c3a290b3162d14d62a684630b9e16bc58e87f525aa17c434386890d821f3c40184430dfe1acc37243cfa0f606f6591800f0b9e06f45228e0511a906f62e785af0be2410c3e78745114e4d5c412412588c60a7c21f85af21361fd496a86ff0f9a1f3c3ec86870d8a19d439e8745037a04940ec418781ca17a484793af084206040c387fb079e07f48f041f99f9a3e7c94881410b3a07e20c4c5eb08f246f4776939f221a1f842268fb12572056431840d988e20d7482583fd0312421c82280d88a1f0c8c49644fda55a2c7227ccad51f4e25aa274d34304710fee522896507f62c62176d4090e2a485c17644d188aa0cac3e544b78b522c8220dc71521dd105e23d949287ff1b147d387c521050fee2d7870908b24532163c8ab1f4e221a0eec5af258505667998159085902862dd843901420b1c731880110161cf46cb81dc859b40d40a782cc858f19dc05082c71cc50fb62248eca87830d6411490d502f63b021dcc4230e310ede0048005035509661db825904ca092c681425999ba096466143b79a8e33441278cf4874300cc25940df81be1f14379415f800a057a128c98104a10e761a48f4e81bf174c06f4221838e01dc11043938ea20dac93b438f88464ef21c4c363028a3f921b2c3f906ba472432f90690c924d6a1a3c54710250d061a58fe085630ac439e413b824604ec06a41ff89ee07fa06cc0d900ee45040e3433580ee100c9eb42f7a1fa39e2176c7e108f2422c0638eff17450a8e1a082a2815f0cf415080ae83f302c406e81f9030e275a168c0e100210b3678f81c681c70cb495440afa75a4d9c23a80e30302061c47080af0599035e2398e3f1ede035c38042cd80ee0d0409042a388060c5206dc2a301b50ab636288ee84e319dc73190331011098e2de856684c310941539108848316dc120406588aa0f8c1ac937b00c9095619183e306b2226a129c5190af909467be82ee849322e4478813d11c504fe091813e84830c8c22a93aa847f173499841d787ce075c7de415982b20ab211cc5ad24f5088e1ff815a8417173c22f86c50416163c5b0421980362c32105cfa702e615ca0dec46325aa1e5436086c30e35019621984550ee1006e032870b0035067e3a187c3210504a61a2924080cb082c00d8617033e1c0c09484c3089211ac063908b0fc23bf4327809100c904a6381921124ea11ac8488345163a17340de85eb018e422c7768efd237a193c1e58129273e391c16683a0837b1c0c90883e10b56502c4ff85ef00be1f443a081bc833f185c0cf8b1d0b9a16ac52782f712dd067e30b8b1d0b9a16ac2f787d10e821f3c3a286170416006c3819091163a111c0cf80c72116193c23585ab043222c45558065123a10ac150863915aa09048e8819703320fe41ea91c913e6098a105c19f0c2e006c58e89c502e21c0c2d5820b108d08663a2896f1f7a2aba105c46103db383c54641d7826a47f20cfc4c30035037e0b986c51bad018e3828972803f17342f8401b8b56185c00d847b1412075c9528b1d0b9a17c43ec87a30f9e200c2f6801f0d021c5470781bb06a234bc45090e5033d007e00d8a0903ae16ac30b801f254a2c742e685f10fb21e8c7128a8d08aa13e406f936100c5075e00d89dd0b5617342f887cd1b5a4b344e241bb871221d20d8c3fb237d037e872946880c7018c4d490e51101018e8728858803f007c00d85ab0c2e018c307896d0b9a17c43e787d910061e8c0a48e1101bd0526262892e80c716ac0a4896d0b9a17c43e687cf1b5a200c9668062829306c40a48a81213505260d892cf130d037e7318924803f282400d85ab13ba17342f887cd0f9e1f646d687a3259a007c22585ab100649ec3398b5b0d5245b423d85ed0e2a383c06f8993126e298c0cc835d0431037e21b845509f238f424089ff063e18b200fc5ab0b9a17c43e787d90f461f346d692cd0e8a296c712814908aa4d84557401b803e282406f85eb0036)) (q (ReplayFast.packedGroup 6 0x216c3d6403d807a1c9c25f41b9a58a20e20a3c32f066628c2091c32d10cd02d648180ad816a1c2c05640b5815a1c0c13683691f56007a056c26d06d2007c3c98369003e02b42f690a104da02b41b48147003d02b6136844b06d2007c15081230bda1c3c05680b50f42003c33481b8816b048c1368369003e0cf410c80b508960a8433485ed0e1e3eac05682db0fa6376c2e885ad0c664b7c1fa89e685b716b43cb40ad8bda0da400f812304da0864387844b05420b6c3d0866901590b6e1b4801f024609b47d5844b05420cf405a8ddb0cd21b4a044c5f10f9a36b423287f516c241ac90e86670c7a1b042b7878d1e9a022427642ad922e213481e898c84db09b429f42838ba21f1a136c369003e09b43818e0f098509b6298826c8373069462581b884df11a4981426d86d2007c5048e0f0bda09b41b4801f04de0cfc38a426f84da0d54249852d0106198c6458b49194e09bc971426d86d2007c2f6826d274e1c52136cc7f0a5a020c3318b49194e09b4971405585420152105c33113a106f62c788f4837315b436d8caf055a241a0bfc43f0b5e0762028c0510b05055e22287bc82470da4708801f803e240a031c6050c021b8200fc0630e06007c22282db00062a3401c801f00c6130c10c856d138a048c2e1846d04321c0c2f384ef0eee1a5434882f70df9048e23684610e062c5c81d849c80c7000c546803900c504662f38f0a80c7018c4e240ad934e082c4e4401f80062a3401c80ad120617b43fb815702321ce422a85ad003e1f643d18e3d12260c7c09141578b5a06e2056c003151a00e4481870b0b5a18ec191801f0fb21e8c71e89ae813f0a0c7a5406388c2424a001cb1d0006018c27d809f015a1c0c80f846d098502b654684a30006018c27d809f080e17b40ab80ad05ea003a056c4fb013e101c0bf80ad037905fe27d86810b564acc2f688a12655055e54680630b56128c95985d1000613ec04f846d02ae05fc6f38349037b183c4b7417f801e313427d88a11006418c41b41578006018c27d809f02fe40346e4859d0072101c05691270bda45847a2921f0b32053422281bc80c7055c2518003151a0c1c3818063203e11b4298836480c7018c18183658e0a2c3a031c00f0ba23d5c181940b225619b43a88745209a018a183c307069b14c458640ad8286053480680a3015a1feca238067038d0c1e01c8a8d0006128c0ab8307069a17443ea92d311610d362d692b310710c1e00785ed1b923d5c2ce900d224e45841838ee71d56430c38786b71fa90c1e007900d1e8a3d5c90f8dc90b32053420384450bda06f623690191c5e12541a786950d22440c3069219042a0a6403d853a82af128c20d800302ae2a320c4c3251d7d055e0ab800f0c2e11842e88189280a502c067866d064a0c1a0c4c61720f616b40ab8617037a13bc2f0800f08c2174495990610be21c943e6816b106e171c701834d240a02e40c484cb207d0c1e296909716010626183882882af185c83d830308c216b40c483030b5a174495981571049062630b84ef08da003c0c485c70d060d945af84cb0e4a41840b580c90b0e3ba481b4303801e11842e887031162293c809912b019e0a7c192830285eb0d248e142eda71a073a0fbcc85208505fe85187a08247112c21b87cf0fb240ac0fb40d3964207742e240d1a1ae3622001c70b0005006695d8f7280072c7454684a305da113457984610ba225bc2d7843503ba14a416487250be20bd406880d30f9e1f643a2897b1b16006409185310c2e000c1d38794800706b4001817e894700e44e2444d963a504c20dc5310c2d0c8e4d7832313110d6e667889085db2c7400782ec856705ac09983e1266908861ae844d029a403478f82208473115c21b85d10b5a4e8476486330e4a1f343e7832d02f605dc40183f716b608e43c386ab05660d6a09dc5af08ae17443e687cf1b5a1d146c481f11b1604ec4bd4175807e07c209fc44b086e115c2e885ad0be23b2429485030f9d00fe01f813f03b103562e88dad215a36240f88729272205d406a441787fa064436a83db0cae161a06ac01901a90f3e0bd90fa86cb21bc4608f451c050d36064844508ce0d744379355264613c4366857d24023aac3378e8285db17b40dd841a8253111c094403980722a320ccca870db632bc54886c514c9065e30486b8823b43f487341199b3a086201cc039155d0366147808481af17a422487b91bb247c201cc03908f2423c06b40918fc217ac23c8eff0122363487340d781ae00e48148119292a11e43f08de72246186c20393cd22fe112c2f585ed280e44f410b9131023a0e6406c86b52356085c0c9c88f13fd03662f58edd21fa18a48738dd50a4e03620acc7cf2741046601c80d708f204642038de70fc20d3ca03913d00e2074208cc03901ae105c0ac81bb0fc2032408c41598bda40a44a785eb08f211346de82ec8233225c3e48a3081af00e495280d682232d9463740d7807252540888903116211e48bf85eb237a3bb400782af088a086427d9163069a0fe40cc81970232064c06b836513e60564742865523262d2463384a3192d0d3677691891692017c4ff41598ab638d2088c8b1120600e42f594950fc23bb407583cf08f206243818111237a11142d6834d163a4e7c0ac801f0f7e29a44b743cf888a0d741fc886f1b463d4491080911dfe) (ReplayFast.packedGroup 6 0x42fc4a7806f02a242fc0328e11007220e449385ed28060ab46e5848482a3384401c8b1d01a74c7c9d0406580ca034c2d78157217e38440a881db0b9e0fec8218a2a83b7076c576415781a601940ab82b10b9e0bd48218a4285eb47bc17a883f143d0bd68268743101e3e9c56642b1962a292411dc5cd2085055e708803900ca01bc43888ad02ae218a0edca491b322a120a8c06500de22a2069c96700cb01bc2d4806503b605442e780d3044341049184151807e05443a287cf27422c7485f8af683b701942d4806f1c2200e491887450f9e429401c92310e8a1e6c09e843503b64d1c54841db88f618d45b18c5482f7116421a87cd0f9e1f6440787450f464bec0ed924d24060ea41584151a462220c8578a1a80cb47bc0328151217e253a0a8c5a902f501962f48dbd1c2200e40a885cf12622524032893a82a3384401c8151086211ec0378837124e12da0a8c45508b224ea037d2a5254e08ec708806f211a4ab401c853102a22c545648a4314fe0954574415184420544576422184420b1c50f8a5f22322b0a163cfa71b3e4dfa11dce11007201bc4b492a7128608ec956896284773e9c40c87a326fe08ea110ca49159e2c1c22980dd87c642e2037c5a91c2200e4163923108761d0c3a2880f0f361f3c2988221274200e42d4806f05ea36f42e585f080df411c228818b2092413c01c937f0902289c1f085cf20021afc9b581cf00de037217ad37f14c2131451042c78b524ab4953817b82f625b2156c3e3128d0aa614f845b0141054670892a714da2adc0a891a2847742344a54221a11a00fc110823b1c22423c95692a708a22b8c5168a6f08fe2ae211dc03922962a62110c5cd15ee034c95393af02d60ffc55a8a1d208216c20bdc5cd12e605d6718856d101e13e20abd1ef1156221c1a382c682a328ac2a38ab6824b143c49b40d39c2200e201fc0d306d200fc25140d38b5a049405a909506d200fc00185cd0be21f643d187cf0e8a2a3423087250f9a0544092854d016a06b40ab84c501a6253a0abc46106d202d40d6892f01a7110c069412586d202d401f8039000617340928157122a3d5c4c587c7136d055e2d6817502a20da401f8a8d08c2049400185cd016a06b42f887250f9e1f640bd88030f46055c4b3892f0472253a0abc14d1992055c2b984c5144905d62d68369007e2a3400181510b9a17c495987d9112e1e8c262886682a305d41b480b50b5a00fc5468461024a000c392816b02f605440a68947080e11149aa932306823d24033c067039d05d62d680b5007e2a34230812525661c9441c816b11b504961b4803f00722714527843f06d200fc546829f08c216bc00180b50bda426c39287cd0f9e1f640b5817b0ee61d1440187a3257e1314099815115760ff40928af708e63a8c1138715226e1a1418093430dcd054620381ca8247480c196892081a736b40ba403f824602d401f8151007e034c9d3948a82af0ff4110403f816a00fc2f68a4f0e1e055c5798b23228e085622b84330ba217c47649149042a3e4c3e64215886617442f893fd15a907de3a2905b136d050e82d8745138e1f3c853413ba086225a06ac5af2906115c06a403f9c2207dc4c581f7125a050c2d682f306d202d40d6821508ae110c2e885f105921c943e78745027600fa10ac1f7028602d44339005146107de4b781431162056e967834c82af02d4802815701a50546802948a828703e409181430ba20bda0a1c92f0b5a048c2e885f10f9e200c3a287cd1b5a05442348445016a034c204815b163a050c2218fcf20fa30146e086e708560d8404b81330d5219cc8aa839f055208ec10a860c82b7034c22280b5081243540ad8a53282e28920adc5d102b628920a8c5ad03ee17442f887d90f46054496282f483ef384415685cf060e07dca45891683ef522c0fb4307a9162632156c2ad1315054649794831461034e0a880d3016a3d5c34082b5914232a2069c15125b2034c05a8897088a101c18385d10be21f3c3ec88390e8a41f440184431f9e418c1ab835d10ce0ad43ca845d11150c1e708815110950c0e86a8ad4855b410c48a415182a20c0c18380b5029a017415643078bda522ca2843038246174452782f7a08625ba17aca312086253a156c4691bce4be418f80970831048e70889c481a73844069884b086e219c42c85ad065a3b22069c0d316da4ce2069c47b1c22034c05a8f570605034e21b80d325b20ab42e88ec90be21f3c3a28803024620b4274884e855b11ec708883d0746522c42640d381a6174422b9483055a4cf2069c0d30b9e11ec708883d05ea2c7405a82f707d2406448b81f713190bd621b85cd01a6520c15682db8b5a3b22156c33306622462069c47b1c2220f42d680d30be2116415687ce82a302d40a883fd080e0f8470882db029a37247ab81c90b4e05ac18182f521f62aea17ac5d105e90c0e4db89b11316110442542db85b602d40a8840707c217b418189f1112e051ca45871321d90c0e2d685d1211243a216dc0b502a2101c1f08e1105b50bde70885ad090a1e6c156c74529160ab216dc9150b5e0b6a17ac4370e390b6e48a884b1362441c4c541238666048a153c17b0e3909b60178fea82a317b450280b503a205446df81cf08ee522c222826d0d321eb48b483d3063a10ac153944721fa3824888426d816a0d748ec8a672282))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec451881714f904ee091814f1e0e3c7ca0887fa81eb522c09d40e7963a035407a81ad0506039c58240f5806e270401f803701aa26cc2e680f4828709c44ca413b81aa17b43898681197219dc58640d19cc619dc40090571b5a0f8406840f58be21f3c4018e6316b6513c4cd40d595e6293c06a80f506624ce207ac5311161039e069823881ab00fc01b853101ce212c19884330bda1c54707835101ea2c7483d85ad0d7634cc06a944b101a164c4c840f5806e14c407385ed0e2a383c42583310c6e1f2a073c84b0b5a4f3c4e440d5807e51dc37240a195da495c54f406580ca00dc05080f50276035407389af0ba203240a184610b5e41820a1ca6b199e281a09dc0f5014200dc51789af0ba214c409d40f5929e02860a180f50142174403280c908ae07c46d687991ce60f843a887451b1604cc0e884350906520c01f81bb18be21fc038923126fe3c4445381231111050e01b80f501422c9c42540f5814216bc03280c9059201bc01b80a10a62019407380f503ee1e6a091c1830711028603280c9024602842e8845703e236b43cc81b9125d048e03280a10ba2032422b81f11b5a1e640738122824b06448e040d5807e03544c2885f1452284c2e88c4f188903564d785d120860d6a032c0d51462050c06a8065024a174409d412581aa04920a1c94f01ab050c06a8037164d0356032886500ca050c0a480d502ae087c18f81bb065a0c6c3d68857044e1afc11983b51111087e0a1933b0291055e01f887e81ab219401f887f1166035499d831f03760cb442b8889080608820a4c03700ca212a0a1c0370286244c496843306620b6a0a1c065107103761648ec905fa4822032c14901ba1744032853102ae050c51441578ba2333c572414980ca253a0a1ccf32179037601b80651361024601f8aae80df00dc4c540658a62019403781430ba202442f887cf0e8a0374527406f806e055c01f8037133a10c4037898308aa503a037c03725ae03d2032c53100ca01bc0a1c5af0b562572037c14308ae17442f887250f9e1f640b587450f460244739806f26fe0fbc06e8a230546274206ed05b161901be01f806e8123024406e4143806e00fc4ce80a1131226d40a1905b0e8a1e6c3e7937f213626947c389be824b00dc4d8406580ca00dc29881251356252c515886915c1049601f894f024a1d143e789af0ba2184a092c1250291077601f8a1881ab09549bf80d50f31061e1f182a680cb05ec2988b1700ca256410f84350ba200fc0ee8a15217a1f343e787d91d9236b43a287a3030e36240ec82b320bd019649680dd00ca256443642219daa10ac7c8421f8ba208820eec5d10be610d42d78457007e1f343e787d91b5a1d143d18d8903b2417c901816b02660f8499a8187861a285a032c4570f9a1f646d687a31b124dfc9b8920302d601920bdc0371389055e1918992829348c45094125a0b605fc570813d152d048e0a4893880df01bc50b40f5898a264a050c0371229024622b85d108623b242f8872522921f640b583e307de1e8c032c457024a01941518ad480cb048c48c4037807e17b403280a102ae024407a90c3280e1f84062803681eb17b40ab909d01e900de07880eb1c3614ec29184a700e6331401b81d1050e129c2b4821f006d046671d877a81eb1f840ab409182ae11e42f58065007e170c0bd912301ea12ac08c93bf280e02441878153218210b4247856903a219fc011851682f7019483d806502ae17ac2f693bf08f2502438a80c70d2a121c41a415781c6055c85f8b1c82af01940718b1d0a82062ca0a803f209203ac70d904f0392072c8e380710819054641d88a481c7038c8f78ad481c720fc59140dd807e2502050d2a500ca4ab4684853101ba038c7088039254e2b145698a21128a2a1c23180a081c70374708815101c605ec0c392a7007242340ab8a1c830f14c406e818682f74a9c8468abc81c7054470885cd01ba14c4032817b08b2061c07181dd144a283c193833513a505ee5488b110482294a0abcfb9014229720a8c17b01bb14c403292ad1a120374708803902ae05445268b0b05522a220abc92b12b624d484681571299028614f80a083b7257c731892e81c74ab4071911913b60cd40cc4187a54e2b1a0bdc0651a124a9c4a34151918e4ab40a88a4a81bb03740bd845f1f4e204c0c38e1100720d6421d877d211a29cc14f8a30830f03740328d09118505ee3da80dd81ba1b147d388150f0a384401c93eb0f4903762298531007e05ec5888ab301ba294a0bdc0651a1225ca0a8c5af0b9e05ec2f9406fa0b62a92032c06500de40a4a0c8151163a1734582818710161edc47241879cc6291a0abc3e309510546037902902a101be0378157030e22a40ed8b05204a291a0edc1571c22061c03788a903b6173c50587c714f5076e5248b07204a2a120abc1571c22076a0f0c0090296453c0f041db8072173c70a415780de061c0ab8151217e452c57388991466409453a415780de00fc5ba8157163a411c8a5904f08a200e40ed8a111b96120a0edc47b03b5055e0378e110b9a11ec2d4803923de30340ab81db90f22d8c942888c830f50640324157807e2dd45088b2080df061c032c06502ae01bc85f8aea80df01bc03288a9163a259c11d8a4682af3844032806f1152291c4b385af1b322a0a032c0651c22495c01c406582a2) (ReplayFast.packedGroup 6 0x11b4a19934f09e5069e0c48d9d026106264818111000600dc223833b0b5a1e840c487cf000637bc4b741898b9a000c2f94111822203d42988003022203d40b9803901ae16440c48b1d0b2a067e00193488313000c0888173007203d406b926b12dd05ce2d6800311622a3495989c48223240c5468173026200e400180652246186c6f4800311622b544ff912d04520ca4088417382e6237c0b985ad0312000c491418982e605fe413817b800603720b9ca8d02e627142d6874e82e7000c03288b08263000c01b890281ab000c80380d4800717b400187f681cf039c47b4003898611b40018703203e02d2090c7cd1b5a0c0a001c003155d036e32683da8007000c261406f81b605044be806f001644fa06dd29122b6109c22781df0262078a037c5e9029605044be8eb303f9019e82493290316078202ad03d2462292200fcad11169000e2f687f70e06383c3818369003e3bf44b780031162422c063864f0bd611b4546805515aa186c0338a4f001e111c3d090fd0dba04843518de923a610b492389ff0df64a3c165826680cf10ec826829f24dd01563818369003e3bf44b791231cce240c11f8b1c803f271400f80671206000c45880f50ba21c0c998896f221604cc8ff8ad500de27fca0f8a8d24520cec02a406f868a48fa033c0031162271400f87a10ba211b43818e0f151a4b4c033896f252a50cc20081f080cf36b43e686c8803f27143818a4f03da000c458870325a6033c23087550eea465c0c440038e06007c3858003155e130c385806706961c0c2368e0b1f46036c0b9890312de178c56a90550dfa0d641f387430d7e1e0c8ba89c5260e3bb4546816b034d000e001834304de000a033c06713fe05cc56a870b0e0601bc042406786d2019c20881738e06130c73380da80cf1c2c20083e106d21c0c26189ff15aa11b41ac806f248e382c24d8a4f12de10bc10185af01b6178c37e86cf00ce05ec0998b170a820874a298ef91cde138c9ac856881b7007c58e406f8e160d241a18a4f151a10e406d406786f23b0a00fc4c321e21c2c033801f00de240c4b78a8d155e16bc96e86de8243240c56a896f0b5e048206dc32103c9019e261870b0e0611b480f8aaf0e161c0c0fb8f89151a42344e2846101b6293c7d189ff00de25bc211840108da407c2e6820302fe3e34631817302d6019c1ec417f81b61c0c7c48a4f1f4627fc037896f0846100480f85cd07ae0f5435f816b033e07bc58b87510e8a05fc09993270cc6087444741f78e164234546870308da407c7d18aaf03e327fc4e2814915a90796101829f08b60d641f282c10dc60dea0eec5af0b9a4cda0ebc42325a1067e0cf923082930f940a4417388c207bc1c98ef6829311841e0413f82922bda090c17303ad01be03790070e1501be29f84c30a621c0c385846d2546430c7d1901f0d02293c35d83ed00de2aba070c3f108aa18ca06ec53101a902ce05980d580ca14fa057c36b01c1029621d87cf24aa1f62032c065006e3ff4032803701aa0d242368de7155e0294057806501aa00dc1a4846d1c26036c54684610b5e174421d8ad513fe0d6411485e70a6248ac5868c6f20c21444a0640d5814a00dc05780d5027e2bca06acaf3014a02bc55785d10b5e0482057c065254a2712032cb23006e01942f680af088e4d12057c065014a00dc05785cf0b5e2bcc4e284350be61f3406a836f15a90196591803700ca0d2405285af0bda173c8468a8d0e1e27146448d131c61019659180a500ca2bcc06e89c480cb00dc0328af3254e2b5416384fc8243484c2f940dd951a16bc21a80dc822b3c844d840e188c61bc2058c431064e3ffa052c03701c20d24223896f022a02c40ef94290242050405282d0837301747f841838a9251e2070caf312de00dc058844f03be05047cf85a7252204540c18437014a00440708121063e3b220c1c96f006e07e44e2417b887649c20adcf7f04a1055e2d98952829315b447c41438bca396209dc44903c9036e223839c815b06b4056401f86d2007a001c3690005006e27d801a814b029406d40f5835a0862073c42b07a1035638493fc80cb02bc01c4037949e00dc03280d50ba2410c45840d582b6019603280d5218625ba01bc0e700ca035486180370b5a244c27a884881cf019406a90c3006e245429892cf136d035658b817b0ba200fc70a8aae81473e547ac81d080f30bb40e8406f961a2c5c4ff867704061ac466f406580ca01bc518407795d6128456f406f80ca00dc4d8828300ca0354572406581aa028c51f806500de174405185ab01ce01dc2f984310b56115c2e887cd0fb236b43d18d8903e2417c241816b0192219c51283e107de0c7c95989d3062a283a03bc5ab0ba242249bf406580de028c06a8065147e077403b80790b5600fc2f686bb148e1ac451d8cbd144a500c38940778b56174484481dd086e4dfc82f8a2514960f841f780d313a6291c03b82cc81cf028c0ee406f814601ba068c1911b85028e18480d101aa019401b89b708ae039c0518ecf0d5216b48f983311145039e06880d500ca01e4051c03f01aa17b435d8aa7160a1ac4a384079829e40bc783802f01465194a23807881a304ec073806501ea053c22b80d081eb0194073814f1e0e025c09d803701ea050a09dc0d51612039c21980d500ca00dc01f85cd01ea26dc5538187158e)) (q (ReplayFast.packedGroup 6 0x203c01b801b057622dc46c80e1121902960448037015a024201bc039001e000c2f6803724b2000c05780a521361f3440780cb1f4e1f3c1ba88231575032e00180370072003c2f69259014a000c057909b0fb21e8c007800315b24dfc57b40a5815e1734001801b012216b40ba40898112029406a80ca81d300e400180e90f41035621d85af0072000c05685cf0dfe17c433987cf0e8a4154a1d8097104e37fc069d04311ad02b6001934903bd02960568089800604842e780d3019616bc2f880a50b5e173c00185f10f9e1d1482a8803003610f401c882101ba1bfc2d08dc10f421abc0448e1103c1034e00180cb0242034c9e885af015e426c3e787d90f46200c01c85cf087a1bfc6e086af0112446c08a40d3800602bc84d8003014a225a065c01b12dd02ce07a907b12d90286410937f103d024600d81e480ab00e400185ad019601542e785f10f9a1f3c3ec880f0e8a1e8c048843b01aa4154a1d92311f4e025c47580370dfe0dd4339924d1bfe2ada048c01b00aa4e644b340558196000c069809101664ac402a409181a6003c00180af0262024405040cb803616b401c80030196173c2f887cf0fb21d143d1813b08764154a1d8ec32462025c088881b0dfe0dd48688673249a234c6ff8248822316b400180cb0b9e17c409d80ad0222029622c80a48223000c00d85ad0196173c2f887cf0e8a04ec82a81108277006c4b393990197006c007800301a6032c05781a72135032e069803901662c7406a80550ba21d34406813b2156032a09dc00f0006516a098c0d30072000c01b80af01d30cec22383132135034e00d800f000625a42c880d3015e22fa06ac7a1015e006c00185af0be21f3c3a290551d8648c440d904311a50246218801b033e000c2e6809108a651b2059c00f000649ac05940558f4202bc00d819f001e415402a88288167077447f40ad800600e49a680368123006c007894903ba2b3a00dc09101c2006c05980ad001e03d406a8d9d01d2285c19883a3156103a60ac80e881ab006c05980ad01aa04c405980ad00362672098c5ad003602cc056800311b22c7454d85cf0b5a000c2f9813b0f9903a605980ad003603d46ce80d50072000c421887d10ba16a410a40d5801e2ac2065c00f000616444de401b800602cc090801b25ae4e5a00dc43d000602cc2c885ad01aa2bcc09085cf01ea17c437f87cf10061b9435786ad01d22c74098801b20f626e200dc5cf000617c43e6880f1b5a06b400d906b243a405c37780cb02da18f4333853481d303a405981210006492c56a40e9800604840598af30b22173c00185ad0be21f3405980e911b204ec58e40e9816603d401c8b1701d2271209dc5e1016603d427785c70006162c26592052869035609d8af301aa048405980f50072000c0b4813101d22c74925888a82d304ec57980d502b302cc07a907b163a212c0908159016504ee57980d50166000c2c888a68123024405940e988925082059c0b3120503867088038816702cc09d816901c202bc07485ad08b2000c52b8b6081d305fc07084590072000c01b80e90b5a0a84227866907460ccc3fa8dcf12f105fe07080af0072000c01b80e90b5a0b1c4d384590072000c3fa93cb0d0a0ccc932897e82e720fc4d340e18072000c01b80e901c226ba0b4c13b0072000c01b80e9031104ee2d680af0242000c7698ad50276048401c846f000600dc150920905921a140648319063e4ce209dc0af0242000c7698ad50072000c01b80d715e504860078b22823f0f3c55e40e1800600dc007831081af0cec9a740b39162000c0328902815f000c01b80650f4100e654680e1007216b48b3403982e602bc07a80b301ae00e43e7874520aa25ba059c0030bea02bc0b980e100721f643d1939715e502be4818003006e05cc05780e123de03e43d0883f15a902be0578173211a209c0578173211a0384001803723de05a43d040af815e03842e78173007216b40f88af2815f02cc0bf800300ca03840b9803925b2225c2e788390be610c423187cd0f9e1f643a287a31d86120c0578480816705cc0598131163a112423580390006047c9d18120816705cc08f80b301c200e42e785ad03e223ca059c1730166047c4134131a17e04ea059c003016503860018173007204c42c8800f01ea038458e907b16350386007813102e6038401c800324d625c2070c173026203d406b81ed02e600e4007813101ea000c83d8b1d0b9a038457b41ed82e600e400181310b2207b20d3c7910f9d04c60ef8131001e17b43878173000600dc6f4800f1406111c2358f891e86126456c8edb04522d92098c00300ca00dc3d081a709a2000c032813083e3000c22a93d283db003c58d41e5801e25ca0b9c17b02e5078600188c524d626620efc00f120d069e0078af6833f003c2d785a912d1062600789c882b3000c9ae4131801e22d2073cf110f5a1a64073412181a623ea08fc00300de00da088c00311e6253c575803724621e843a2815881bb000c01b88d1208622e2007c00f2929024629880f4801f000c06e80910222003c223811e8123048400180908243048470881108243062409881111162048458e89c50ba21eb492286bf0ea62b52090c0030bea27140b885cd089204443e687d1024236b43a082231c9e27fa0c4c131033e25ba098c131034e062429f81110676) (ReplayFast.packedGroup 6 0x5d62a0854902c905ce9878b6a82db2dac68e84d71a4505a65228a3710ca140451e4159830a0514811410d821a364c0ea4157969a2ea407d8bf8829f0cfc546414d907602644b0414b94a219dc587413f842226d209dc92d0cee2572098c52f001d04962fe800e82473e2c0074121991e2d340da8c34823f139c73d4001875a1a743f986c700021fe43b68e8c8007000c5568e110a5e29649f08aa4822b19946fa41118e061fdc61c803c821f00140068dd31b3503d612e89fe81d31e3c292926481cf4c2c070c8bb1861022e045810f249d03769d9906c81af17046e4803881ab14bc72e40d38b72026c9c3409d81a6246404e891e81a7026404d89ce819710847b040b981f200fc01b84091192053458e835f201a4a44053913f288e01a40e340b58352074448140b389aa3cbc3b040b1a6da32ba057c0030a6e2c7a056c6bb28ce227c43388a91146128433b8d528073003c2978037163a003c01c85d90b8217f4388803f1162019463f85c1006e2c741aa828b06a209e4038944308ee098434c893e814b11dc34c8f1120a100e601b8b1d001e01bc05280ad0bb217042fe8703007e1c44092852f0a4647349858038815b003c297800f006e2c742ec85c10bfa00fc058871100de029433180af04fe0a3418d81bb1eea02b2058c00f00de00dc58e80a5239a17642e085fd0e0600fc3888f3500723264290851911621a84032835118fd00e65518adf113e28e401c8afa815f00dc58e866301a2073c0e8818f0a3e052ca2384f70a561bdc73586990c4e0d447178292815b1aec3409467114234b2032c06515e502960a78ecf206a40bc136927f03921cb40549446814314347bf4097811a31da01fc03f285200dc58e844f012e0a842348dfb01ae1a947ee80a7288e090a04bc03f2852367401b8b1d2186003c2ec85c11fde17f4a0e818f1fb21aec29984b10cc6132c7e4809722e2461ca2a92150092124c64c8cad1682277a04bc037163a003c7f7818f007e3f642998fc90cc6389c233934f08020b7416c83cd032500fe01f82a1001e00dc58e85d90b8217f47f7844f006e2c740c7800d0e2236dc0508c76807f003c2e08037163a17642fe8fef0e2200fc05085d90b8217f438887031c4e025c7f7818f1f92505437a85a3206e032490a83e1014a51d420f40a5889e17040f18133153a113c6c78aeb02ae2aea050c18f1ca900fe0078037163a17642e085fd0e22113c6c781e302661c0c7f7818f1f92505479a86f50b4640dc90a83e1014221ac43f8877007e22a2050c87b1126055c4424037806e0246816800e806f00dc557406f8a66003a01bc00f006e1c0c7f9403d81222bca01bc03d218600b4224800f1bf601bca0e8fa90266028458b843d0d6216cc01b8ad481432b6458d8aa1140501be01e90c3005a003c7d48133089237ec9a6934f063e029405088a913f6080c161806e814b291c050c53d0aa900f6016803d15e638444e2843d0baa061c56a40658662293a01ec00f007a170402ac7111f8d00f6007802d0ada22c4579803d029e048c7108d8f206a4054211842500ca0d5402a8a4f13fe2c341f78038807b2bcc458800f1f8600f44e28b17149e115c35885b3066247ca037c52f160901566c78425206a048c237927f00aa3f2c3658e7e80cb11bc11984031b7232fc1eb85f703a202e473f8997063900f6016856d089e3fbc9488f79001a039a01cc3310cee02741628e62805b003c816802d155d00de8db86e4805b00e4007802d006e01bc01e80651f165064050403d8e0642ec01e40a18e220d440dd868121762c0c697406f806e019401c800f005a3e2c03780918e0e2c8a037c54d06d21aec358871106a206ec69940378072003c7e18f8b0ada00b401b403d8e0e2c6a016cf8b1f860da40d687e108f2186c037835103765064299915b1a1e004c0a587ef1dbe00b4017803d162e07442b4840d1be60a5a01ec3690a9a1ac435d8b6f19d6347c1268d190c8a135401e406580de00e201fc4a5100e1e04358837d101a1e8c058843d0e6e0dfc18f820110ae08dc4444039938a00fc03286790ada175445880911c4240d404b8039152206645078707066211044ba8a7d0d7e0152048c3690d76024454186b1195902466d78b22811314bc4514065938a22c401f84570baa019421e8089029e388481a9015256a025c38184830f321e7c6d6873503de06e4086408980ca0da435d8b170d622c5c299852f15fe2c348e684a1193d019600189c3007e006c00185d508f610f454587f7102d015681a8d8f029e048c05c818d039201341dc403f951a2714458800f15e6430c58b852f1f5204cc7c780970892033c29e86b10b662c342998aff094215542a887030ea23e2487f8ad48073033c1958f848037000c457400f963e000e01c8e11001e006c05a80af007e05cc001801b016a00fc00780af1da62b5201fc0390006006c3c9803e801f003c4e38003003600fc05a803900ca003c3c980910b5a0154a4188b280ab006c05a80af000600fc01c9317001e047a00dc01b155d00de09f93e8803705ec0018089006e02942e780550b5e17c43e7874520aa006c07480d3104d006e2e780030b5e17c43e7874520aa1f643d187cd101e006c00780a106ea208c06e81bd0f41015602a8089015a00dc00d80b3117902b604480a50b5a000c2e785f10f9a))) (q (q (ReplayFast.packedGroup 6 0x22b203bc077104d066e2508afe8127024c9ee40399c0200e20cac5411e1d064e869903121bd060e68b8c07056e1fb46924169833e240a0adc4b325fa12c209bc33b088e48f47a08621026d05462e087ef03c6469c0248eb6829b0ec45f341439bfa23b209bd0691bed03d65918fbf15a903c6302910081cf27ec35889e281cb2abc063c6b1162d02ee586867713a102ce157814d02a1019e07093f080c3190478b4055801e018403391b108f211ac02a406780ce003c03081f501ca11ac23a84210a5e44842cd81e31f8e1c0c25d4067801e018429981f500ce11c423c80250066161c57f81151931019e033800f0bca14ac27b93f480cf01840fa8eb30a924482030c0611bca01842f281ff0a55018600780610bca07ec75a80c70a66423c07380030a5e019c05d80b30e221862059c00f0bca07ec75a80c70a66423c708852f000600f405940bb82461114223816311761a0406280f1173602ec41740f1818a22844198b9c80cf003c030908f0a5e019c09180f080cf0014708800f0bca07ec75a80c70a66423c001852f01ea4ddc8d387ef00cd03d600785e503f63ad4063853301ce14bc09b803d01e904de00785e503f63ad4063871081eb1d947268b8881e3111c075c0c501e1039e007812d0a3a3ad2070c563006636ca05dc5131065018605d80608167240c57e889d01662b6c4a88a770b7604dc0d740bb8fca003c0638eb480c3003c29b87e50a5e384475a80eb01ea0184033c03d0975018600780611d6a147409687e51bca14bc29b80eb01ea384403385330336067421580030ada02ec073814326ee009c07084050731050e0a187330d764aec1228db08287050c0b184052441050e12389030352101445d8c33186e30bc30887e281cf240c0a18e4d02b610140b180e682b706a40b18019244102ee007852f1d6a147409680670a6602ec0a18e4d2615050e1489071092902ee007852f00c21f9475a8de500ce14cc05d8029262103c608c8ba6817738440cd819d0006240c0078c991c3e00cc0d48193052e0d142498eff2016180c2574067801e14cc29b87e5032a067403080030a5e020c33180bb082610448628e111db63acc28e80f1042e019c64c92c7025b16f43d540678cc6019a078c6631dfe0d3c30586030c0e1b6474b84af19322d044fa40bb801e14cc33185370006020c3f2819d120603c4708834f092a02ec429816c81e31f940cd819500c20a84747819d0342003c29986630a6e000c0418903035200cc0188c9901e227d205dc49515822152059c95515ba4f8453c4061801e14bc29980b300c2003c75a8de50bca423c8278e110006147405d85a50f561a940ad917f042e020c8b88663193245fc03340bb8bca07ec827842d0b3616f42fd85810176056c24d8499025a397c7b583450cc63264033c26713e90186007908f0bca07ec0598e11085a01842fd849b0932062c1a7840502590186007852f161a003c29780b3085a01840a187030d02019c84782b48287003c2f285fc80cf003c8478eb50bca07ec07580f50a261a040628533209e384421680031206019c5d684930a3a16943d586a502d20e0415b4067925e144c340867717ba124c5e08325126d0186007852f211e3ad42f281fb01d603d42998e110006240c24c84950e060c7c1a7814f0a3a1eac0338b0d1162060c06480610a26041c39888030286076a0c1c8b1161a409451b40f58b824f948844067895e477430280668167003c75a85e503f6031c05981bc8003190c00040b3801e17940fd8eb50a3a031c0c18de50a6646f4847904f1c2210b4001852f120604b42bd86550b4a16f42fd80b301060d4c33181a904d60e5467680f518d902ce8ee82130166481c1cf40b3848e3c241498351055e32845a48c67192e02cc63a40c7801e439c063857b0a3a17ec9864183830610b20dec7110315064e0079081048a392c13e8e970c0212bc64c41838e22003c2f2818303173c542fe4183801e402c29985e503f6423c8278e110a5e000c09686a30db219941b38649095e00f4209838107060e1412381830516244464b8c4319b61c7c6c04183807a43ac0dd8d2a8287026c9858997174d03c6123942680ef225c1f5888a80cf0674a394051889e079a001c00f031601bc07881bd00e2073c1f08193209244f4099814300ee3f0c823845100ce40a42978183255a179429191210b0e01442cd86491f4a32643818abf12ae227c00185970b6a2be20ded049031617940e3419380de03c482384272092062c0e49023037903c60078067209214bc7e192ad2296062c85f85e51cb63acc0c9914f01e1064e89e8025032503c685f83532092411c2148421031607245ab82e710a604645de4077a296062c0078fc3209203c4a269047084e019c29792ad217e01dc0e4902301163acc03881d59576225c4f88c7d14e608a45db4077801e412407880eb00ce14bc0c192ad217e386c29981d51d6600ac44b8ae518fa01dc5e441d5a092062c2f28e5a838f396c75941bd80e23aca0c1d029031651ec0c5904901d63acc2a4818322421324827936b1c924dac89d8665096906e670f915e836b39742588029039906be21a81ae800710d40ec87450f364dfc00141af9bba4d1a0d3c1371be1067e6188b49035e311a0c9c40d039d06263eb8ea2830f14dc458417f815e22c20bdc5dd1ad1) (ReplayFast.packedGroup 6 0x47ec106852f01d5028e2058fe9014602f62de8e970a3e4fda051c6bb25760064122807b0bee0e5c1494093805e023e7b889fe80cf3ecc36d8541201638842de85d90b4a019c21384290916056404781bd0a0e032a047c4471e1e3d8c174808f276641e2033cfb30db615042ec85bd0b4a19942238de7092a3aec6d980e10ac607040a285051fa202f42638066805f003c18f84691bce00bc6f58085092a1c3421280930b7a03b405181170bb215042d281370cca464475d85630a0a019c4ff84e51d9904de3ac8e9681db024c007831f005e02143868deb01f204dc08b81530b7a17647f485410b4a386c72b80ec826f003c0498469063e00bc042870d1bd6084c6f380e301f2072c0e8816b00d201c405f81970cfe40e49218caf02020adc07a80c50bb206f2080c703125e2864529898b06ee3d7205fcdb323f2098a049c00f08d20c7c0178deb0426379c07c809304322e9a049c093013225ba049cdeb0a260c7c04287030a5e24a2017c31f001e11a46f3840b023602fc2238fb3054204dc08b85d90d4a00bc35d8093039219c45a080e71959024e22382a108d21a940e085851c66071a017c0bf088e0a8418f800f08d2379c2058fb3022e1a9408d821301f200bc0e08217012500be15081c91e6248347b2802f05cd02fe205811b063e003c2348de7017e072408085bd02f608540cb9243022e3a5c29185210a2908562de817b1b66045a080c40b0236084c18f84691bce1aec10a800f01f22d440808bab043314bc06240bf8816046c109831f08d2379c07c81c1042e024c35d8b5105aa040405f8baa81270704205811b063e003c2348de70b7a05140a9817b022e17649fb86651d76024c16a42178816046c18f800f08d21aa410a85bd02f6045c2ec93f70ac63f4433284db0a462c9210ac31f1bce0392109c31f08d2379c86186bb01ca32b2100c51b1cf100de01b8b1c805f00bc2868e908303039c199946e823b102408d40e3801e080407c831f1c2206ec0978003163a038c77681811f86186c3f08eb300e2083c14b85df08f246a42998525023a1972108cb4902022e9a105d47515e5024e2de85411fa2024c2d2412f81f2523409742019c220804101c23d1519080600792f302d642fc58e846b063e47ac7e18e111bd2111c7d9849509360f843818a8d06522abc4f28e931401045e36d8116828f051c10589ee83ff07f4019943683f7279c3628a0283ef12d40fe41d5a4be059a0e1c02909664e0c300819c836732445a781b3189106be62c8d3b0ae2350a0ccc5c1035d00b62e0802d033106be01b81999f4a2c72081c0cf02064e1c397858d2659052627581fc827b124c0ed411b801e14cc084c045001e04242ec8663080e07147d4840103860f84557896f15aa0d6408d813d1fa24c6c58b859b245e1c0c7d2413d955e013c854852f03f62c3479886bb01ca2c5c09e819b187d046e7d4896f13fe101c55785d908023b8c0bc85870d76039458b84931c0e04f420e4109801e14bc0078537008a003c20081090e1a4e2408bc0f5195d04260078045080e07147d481c308023f1c06e85bd0d76045c084833b0d0204646588ba90dc62eaa084cfc70b7a166c0fd8fa90cc64bcc0fe8b1d093e1aec2a7819902122aa44fd81491599045e0e2800f008a3ea406e8407022e111c24d84292472032a08bc045001e101c7e385bd038a166c0fd8fa90cc607f47ac868101ba198c3eb80ad023207dc4ff832f149d011608d800f038601bc0228de3022e07548a14045808a27120bccf671f49042635d9477186e24544dd813d133d03f606281ae808b01bc07e8045021200a400781c3038a176c2979383096616f40fc86050bfa2c749c280b11cfe2fc2084c029001e013c29b8080808b01bc04381fd1ff20112043c06f0cc5011607e806f001e070c29b81fd163a329c291804f0102004c7708caf0fae311c5fa8c7502122e9c0bb8179010e201402240fd801e070c0ff87031f4a166c98d803d0a6e3fe42918e0f174e2fd40ed80fd116107f60fe8ca683ff01bc08d800f0a5e32c40bf80f901ba01bc3318ca702fe0714007806f0a5e07fc0fe8ba70e22003c2ec81c31caa17ec28c85230a421a845fa81db01fb03f463f41ff8052056a0fecca103ce325a0fdc029096207e62de8c808237003c06b81c502361fba097c9ef025e22c20eac1c3001e045c7e185df03f611d487980230a5e076c0ea81c3001e045c2ef81fb08ea008c013842908423bb41738851007a1c4469541f78d022ed45d78bc1177e093c05d4117822e378a084c7d7121e04220fac4d915fd07c626b8afe83db135457f41e789a62bfa000c24b0001043e227810e8073432401c41e5835a0fca052c007014901860208060805b0bcc01641e381f2035a08fc625023d078601981310965077e02080610ed21fa417f86410d1907762e087ef004a371a0b9c6250741057e006815e82db2bfc0b98e4d02d905360ee814d17d20eac60a414d875a05320eecbe51811076e057835283b32abc8428a2e816302c462341c78542111c234842c831717640c541bd8a1238da0d7c681105604fc5d440b38d0203e40a58ba90a2602cc52041a9912e0fc4440412f86660ca4538412b825604bc0b4c1c902d106861448662812b168c2a480950021067e70f8f270a0a38da0cec04f0a3204b4267401f803e)) (q (ReplayFast.packedGroup 6 0x1c3c38886230bb61884076865b0036189c31286030c021814297853702ae3ea47c784490056087472b81130186487c0ac808d0366085424a8fe108d2338c33282450a5632dc14984e1033a15b4056820318c233a468880011a590856147848d020a10b472087eb01a205d20d9c71102ae3e3c29b852f0c42189c00d8449043a487c7d4802b0226048c076865b0c464af46d2821507364e9c816828f04f6053c7158a8f120630840d982ff19fd055e29b852f0e2203b4313862102ae12340fd821e82af14dc297871101da006c31386250c42196c110821d092a031414781050a46055c45842218e2203b422386210a5e14dc10fc0c502322ea210ec3451f6d08661b98c86842f4a1c6304215a22a21ba108c4ff057e28fa105c3452631053600d8c8a81db006c3138623232a082c057827b0cb6006c31386250c462abc95e871122fe053c0768665155e11141cd839f1162003c2ed852f0bf6084449980c5243e4e6c56a902d027e38ac067814c84232c3455792bd1162003c7c785131792066c581856325d6457c58e9113034a240c51a8c468417006c31386230422082a109c62718cd084600d86270c464652105caaf257a369438841fb88423ed20cfc19f045d07de31086231ad63e0c0f68b8c838f071c5c941e799fa07b45b341d59692325c0f68ca0838f356c0f68d70837b2de45c88b9316fa2d74030819f80424c120cbc117192d00ee6a68d6303da2e1200dc6210522006c0cf8197007603fc5a6403b832e067c01d801b04fe188429081bd05fa0be468241bd8076148c13f828d0a420c5c0578876832f067c01d801b04fe189c0cb80ff18ce31d415c873b0a4232aa0cbc03b033e065c00d827f0522189c1238b3d167e4c543ad87db00c214845a7419f8076071c0de819f0a46006c13f862717da2fbc15c873b0ab9071e291862117f106f60cb803b0a46006c13f82910c4e18841238b2b16522cbc98a875b0fce14840b08b30833f00ec291828d05223dd20cbc03b0a46006c31281970b3e065c01d801b04fe189c31286211936319463982b90e76148464e4197852218945a2403b8c4a00ec64b4187982e14946ab418399ae4c546b64101801e03fc0c3403b8cb6060c0f6801b04fe0a4431386210c0a091c0808cfb19aa4c543ad87db007635840cb8d670a4a306c1158ef1074a190c74c8d64832f196c0c181ed0c420a4408086230dc6358a0c1c291168e065c0c1829104fe2cfa0cbc2910c4e1d6c59e801b0522188412393151701060e12382910036191402387db1dca3bc45c18b2c82c3199c17d86410d1d057602382848037196c3128291051a006c29180b98172347200dc28d04fe0a44312865b0036102c007853712062dac68b81ed02c2148468e401b801e14dc00d4089854a22c200dc28d0522189432d8b6b1a2e07b468e815d00363dd4044401b9eea006a0aec65b09f614ec2908523015e13ec13f828d0522189c3108623032e17042de8183018a4ecc0ae80e505aa22c20cbc52304fe0a3429085190cb6176c057819b09f60a4431386250c42188c0cb8183018a4ecc0ae85a5055e390485485630a3e067c0728317180e30945c280ff10e1067e6308b6b19ca34a41188c5083070c5c31386250c4223340dd81831779065e290852301ae240c18b8161030b082c4584161862e2dac60382a510ed057692f8409198236840b0815d1d1d05662fd85a4820304045c0415384ce039a0a2c46f0fae406c757413784ee176470386712635045e0f68ca4822b2e3c6b681ed1aa904165c08d4b020307b46af40fd83f627f2076c3f9088a0d748e486631bea09ec9ad40e38b82003a070c19b0aa502fe68d8d2103da2dc205ec0991f0902e65b581ed1a2d02ce6918d1703ce3472051c0c505424eda049c19b16f500666f38445084e4af41cc81550031019e5e88bc903ce2f32018c0bf039500be007831f01c600bc049840b010a1c340518067195e03d42ec8031016647ec14e82950c02195c038807b1e4607da059c031001e024c20580a3063e038c0178067195e021438680f5017a03b405980b904e63aac07040ed817a14bc7be80ed01565104706820481db01ec29181fc81730c7c007802f0126102c07180a300ce02143868caf01ea00c405e80b300e201ec13984b503fa0c7c29080e0816702ac7068539029100c6007831f005e024c20580850e1a038c0518067195e03d401880f90816021438680671fd247d429780b90526488c755805d016603866038a8c8167021438680f90192232c7c78f63016603f408c81048173176420580850e1a0a4c944852f00f6192c32383670b0e3c0c295816b26ee232c7d4839f1ec60adc0804031801e024c18f802f0816021438680e30146019c65780f51fd2176413a8289039e07440c28031002213dc29986a717fa14ac03c821080cf102c042870d00ce14cc08a40678816021438686db1fd23a8433286bf0e0603e48bc829b278601ec03384b503fa394c32981cb0db214bc30586a30cfa02e48168de71fa6450421480fd018a02cc7e090108173102c07c8225017207547b1406780ce1d2411240a3863e003c049840b010a1c340518caf0db61994903869f2486176475d85bd0a8247b432481551d6215940cf829481470c7c007809308160214386802f01f21afc07a80a3081602f435d92bb205a) (ReplayFast.packedGroup 6 0x460a00ac445080a45fc10692bd0b120872000c6210c4e006c03b800123ae18840108017002a01dc311862700360004057800f0a5e189432d808525ca0a3c0a7802d120604847f9816302be00ec2b18b771a7239040f68d3c8077031401d402d801e00b40628c8f007700ec5b48bb106e62aca01dcaaf08c6293c14f843906e60db408c877e8043005c03b86230c4e006c000800f0a5e02141a292e526fa1b8ca2c8d44802f01dc00d8001010a005c00a80770c460004057800f0a5e189432d86030c02181418f828f068a053c19f88a102961a6c2318021038e293c01d804102460154062813b0dae02645f186ed17bd010606488a1027e449c2eb8f8f017a04ea01dd0c5027e033c60e8041182d00860008623015e003c2978017068a22840a78523218a04fc0678c24802f005403b862300360004310865b0c061804042828f04f6053c19f81f71a0e1a6c2918d8305fe30a200ac0770036000432d849f002a005c06c81f6802f005400080770eee1494311801b015e003c8628685093e14bc312865b010a0a3c1a2814f00862284067813e802b01dc000849f003602bc31286210cb6005400b80d90229005e3bb8525001e14bca0e8085051e0d140628c6b1141005603b80010eee149470786230c42006c313800f0a6e322c97286e3002a22041b98cd8802b003c8628a8d138a2abc06783731801000603b801b0cb60534000800f007a0054010828f002e1b8c01d40178bb6189c31180168077188c312803a808730740c3804183da2cca010c00100ee003c29b88b1007a006c32d860100421af47078041048a014c7ba4041801e176c9af85251ee9008600080770c46003c29b88b1007a383c2ed814d0036189c312865b048e0a0402083a508e6399c9af8043163a1384292818518c22abc1b9821719d6346468f8c0f26ee0084779925318a61dac4e281770199010600a80770002003c01e8e0f0a6e053400d81850c4e318402e8623001e14dc29788b115aa01041cf8c230266293c57982bd057e0fac086890301ae04ea020c219155d005600d8077029a000432d800f007a00541478e0f0a6e0102021c39f26ee06c2020c621030a349200ac5db0c4e188c00a80178a4244dc9af92bd02ae239a00ac6250c420412000c0770c4235f40a680770036189c31286210c46196c1238017000201f400a804118c2067c69080bf0eb6010c14087db1ce233bc746815d1a69010603e8077029a1884311865b0c4a189c00d80170002010408b8b528083005403e8077029a003c29b86210c46196c31286270036005c0008247050231ec6368041262a4c043ad8d710fb608ac74683a5075635cc62d90fd26ee158c076401580fa01dc0a6800f0a5e196c31186210c4a189c00d80170002091c07f8b0d09fe060c3ad87db0fce011c29280150502265c5dd816117c1005632d8077002e188c31086250c4e006c0a68001001e14bc03e80ff161a13fc12381830eb61f6c0238113057214943f381c703520dcc00a8ca48227335c5d981ed0225060e0c1931503da300c5d98113932e2d7207fc6270c4a318460880bf132e23341088bc4808f01dc313865b048e307c60181ed262a2cd43ad82811ce2302c0238e8d02ba30b203ec017029a01dc31286231ab6189c66983731a36006c0078aaf0a6e308c03288b0802b006c31086230cce18fc0078aaf03b21a3c29b8c231c31000612385230a42000414087d700fa2df468d8cd31832356407f801505fa081a03ec00f0a5e158c0894001848e0a4c18b807d09c215b40cb8001198e33bc6858373057228348428aae800306cc000864100c206241168e53075a30b2000cd311b0a338461580010456361c1d58e5318b906ce3b387690eba1fa40cf931502c233820cfcc61223a34ca0cbccf91a3630646ac81610f16018200bc14d00ee006c31386250c46196c123828f04f6005c5be8d5b19f2334c00a82090eb61f6c73887171aba05746a485230a42394c0c48d5882bb18043028ef31dde057200bc6230c4e189400b81e7038e065c5ae8b7f00420824023819e835335bc0f68b90833f1d6c3ed8e711d1a3bcc0ae8b95074a15b487e40178c46189c31285230a4206a400b8cbb0a46188c3138c2718f601840cf8c6c83532cd40de8b66833f1d9c3ae82091979062632080611e022faa0abc5db0a424bbc37c40ed873e039203bc077051e31fc3128c970c461884313801b01da003c386853700ee0a3c31281570bf60a040d98ca1048e06240d48d7919fe33646bd82fb033d06ce2f385230a421464270831b03be06ea0d4c6210c4a189c00d80ed001e01dc0ab82810a6e1c34123818918ea084c02386010c0a4c543ad87db1ce23b947798e8d02ba0e947758d7e83131a640c2415785020a3c1238d3f199a34dc6868cf1262a1d6c3f381611a8214842928d3b2602304a03bc01b1916003c29b85fb01da1c3432d801b0c4a18843008157020a148410a81cf12064f1459c82a500ee06a4460818882af003c29b85fb01da1c3432d801b0c4a18040ab81b303f6073c0ea82158a3e2e5a0fdc90300ee06a41ae91a48367196c31280ed03aa1bac2918521036632aa0efc1fb0afa1c020d9c2471eea2fd413d81df18e9055e29b852f0bf61c342f388a103aa148c29085191eea09ec1a887ad11ee15f40a286a082272c340cd8b1681db)))) (q (q (q (ReplayFast.packedGroup 6 0x2d240f88ca0812324e40d38a8280d702f405491e28073364408f803303a100863318021051e0752010c6010cc60a3414781e103a1007605b80a90249003e000801d00f601c409881170962158406c4001803a0084000807b03fa09e4145807b00e202bc29080db00d60d140a785230222038c0a680910072510c2248e57001d04460758131018a04645cc40eb8262031408c8bd305fe2eda035c07b0a4209e41458003015e035c03581bf0a4604c4075833918ea311c30f925d1915029657988b1161a455c4b7406b839615fc088402180020074057806b0042029408e857f039609f402a8122823b008405280db0222047435d854f162d044629081cb0af202f428c815121ea00f465840a5881602140e580990a3d0086010807b000602bc458802f18fd008605e811101b6166c09285770a9202bc06b807100d206fc03d8521000604c42918711002202947f6944d004104460e28521017a02bc28c8151010a32c40888123830a31fa010c4290042483a06dc07b017a150409f81bf1dc6194c0914021804227340b3406b8002007403d81fc80030074000807b0cba192c64a801d00f6000432e864b0086191c0ae81bf05020a44144828f048e347467d8d3b19aa31046b08d65103a36ec0be401d803a036c027806b0cc607f200ec11b1916046c0bb8025039601cc0018027035a05e4703857f02f6319c6188ca706e2099400e875f0f1231d40ac8cae82f7192c04b417980e6198c08d807303fd05de057806f0101036e05e80af01b63c4c7af40db815e00a408d80db09ca035206dc4e52269036606c80db0a8202f4a1e83371c3505d622b91510b2e1d0c59190ad15a9056e05e815a82df02f404b804304d1058621a89e882bf150409f415d812e010ca44415b815206520acc3ad07ed055e91980db019a103432980a72485011e1db81ab096204ac0a0400f808e003a00bc017001d0086010800e82a305640074137826e003a0a6c199001d052e0bc800e828f070c007414183f2003a09fcf31001d04ee0bd800e806300c400740d781ae003a096c1dd001d048e0ce800e8243062c007411782b6003a08ac12d001d044e0a8800e821b3e9400740d581aa003a082c1e3001d03fe8e6800e81f3265c00740eda726003a06fce97001d036e2b1800e81b336cc00740d1a04e003a067cf8f001d0336805800e81973f1c00740bf8e42003a05ec5d9001d02de2ed800e815316f400740a78e1a003a04cc5fb001d01de2fc800e80c716fc007404d9a2e07d45b5402b801e0134119802b1fc6008454940558a424f02026c00f1fc600844818055009a00ac473840f116201dc5a14055801e01340158fe30042239c0078fe3004201548bb8063009614cc03f4063801e018c02a91771fc600844c781750131018e007805522ee3f8c01087dd001e01347f180210056103c007805522ee3f8c010804d014e018c29992f080c7003c7f18b1d271e00840d281af0bb6170470b831700c61a4c34b820080ab003c7f1802100a9029e0078fe300420ce402a4099801e113c7f340558a66020a026c0e9001e3f8c0108903001e00ac0f28fe300421054645402b801e113c1508fa91f1e0cec2348fab014e02dc01589f7009a498c73e8db50a4e02f473f83df06c63c42026c44f054200ac1de8dea8057003c2348f8f014e37ac7d48fe30042113c1508411009a003c9c780a9134e003ca0e938f1f523e3c73e8df71b3a149c05e86db1fc62c7434280211c5211a419d80a91392026401580a712060a8406f8b3b1376476c02a40bd801e3f8c01085c10bb24d2c2d240a9801e02640158deb1f563f8c010841107c21c0c234833b1f5204cc481941d054202f473e8dab019202a40f58a94815302a456b40bd801e3e3c05384691f52113c150804d8ec60132054c16f06b206dc1d9873e8133003c7f188b0812f198c000865c811b119c6d38f4e80fb001c00280231c39015670e802312ee030a023c5d9092612340ac800301421a9404694470022073c027907103f900ae02e80f91f5201dc481819900aa00ac24581c1006e17040cc85f91f52050481680211f1e11242978097221100ae03b890301f2017401b85c10332015401785f91f1e3ea401580211cae430c8168449039e511c023808d0a66056428f86a5091a05b203bc5330549015601b84010ff901368bb8234808f380c79f87b90152049c7538011031e00da01fd1e520f9000e0078191000648d497385bd04a5000e057800f032200fc20180d120ea01c4001804d0bf6011c7a7934f1b46075c0b382530ef1011e0c880af007e100c00780d100e2000c02685fb0a5e011c0da83bb07b6094c0fe404d9f1202141dd838e80073cd400780af01ae064400180550d7e22c44e28af316461d5c4b7403f801e14bc0578191007e0ff480c902d082e45748ee81cf004a408406e9385008e132c026900328aa4c8c93381db1d7a032c42980b2807f003c29780af032200fc0e79075255640842e080d700421124964403f801e14bc05781910802046c0e48e5d1caa011c10285210a4600fc1aa81db054211bc18e83c900ab1c440bc403f807e31fa029c147116100fe01e86bb0e2200fc6c040478cc6100c000804301b61972021c663008300046fa403f8302519a01dd2270dd100b60008662804340b401f401b8cc6000473540178e1a) (ReplayFast.packedGroup 6 0x4c0028019024a124c0e881cf172e18041d0809480330034098801301524b0404a4005801a04c40098149003202a404c84af01aa12c40e881c9000a100402390fd211603d408e40198262004c0a48e1f016e003405780370276049424981d1039e0e8472e803301e20cdc08e8db51c3603044588b73031a015c5ac829901f9004e01a801308020064046864d00b5006600c803880270064009803980de008404b40138032021c205813100de02bc0098053017100d60378042803313740bd400d801a01bc01a8003015e05bc0ae80970cc615e4010840b007200640d0813102da014e01788b0807300340378663081605bc2cd815d0086006c0988515007203e403c4039801a01bc0b780350cc6102c01c813120ce05742bc809700424aec00180af1ec6014c693802f0159014e006806f02de00d4331840b0262419c0ae8579012e00847b180cf000602bca338119005e2e9201ac54102dd003601a8053001e12e405e80a9001a15047919463037e097a029c06f006a014c00784b903f9014e09884e527050116205811a806b05fc01a8401005e31fc01a8407081601147b2840109260434066859b026e054c01a840709260334a114045806a10042058407035a052470380450392055c7e2805318f22d4464f830b1965014e01a81490802102c203804502ae039c02281c9006a100420581491c0e101c5a08267092612247ca814b1c660b5a022cca7029200d420381c102be1aec20584011c0e01142a78c7916a2096c4fd4045806a101c0e0815f01c900d60e88131006a01bc72e8094806b073c0c780bd01521504178867a801b01bc006402b95aa2bcc22980a4801b04c4034802b08120114331809501520554034802b081201141fe81c9001a198c2598601042a0362006c391015202bc065866300021c4403b80350ace4b2c09f838d21960d54029800d024500d605785a30a820edc7088d0f03b6048c0a480530aae00d2015c0a9015e032c00080690e2205546df81cb00da002403880291eaa009c10d80230cc600ac2a190cd26e60b8c1aa8053221e02cc9368d0f287101b66df81550396012c05480cb000201a43888077028215042a18545002201b42b486b505c60aac93693f3287101b62d18557037101a605780a9019600040aa8445080e36fc0e5804b00d202040a094070a8215140d5809f1b4501a62038445015e05540048071004e008c01590cd1e9650e494191ea80c3044c012937725e2204202dc06f012d00ee2dd803a80ab2f5c5d08bcc8057150405480bd1eaa3c4c040401382e602d2006c0b70a32155a005c0b70a321562003c15102490006009800d00160d9c04b8f970d0201b42918521068a01d45788e0d0002013c14b829b02d20e1c24582d280030034005851900ee1a04036834506ce148c2908af100ea38340538f970db2026400984b9012e001c38184cf24664814a35802b12060004055402b9c1a19cc30f8090802700341b38099042900361b3809701ed002e833800703fa02bc00980d700da148c2908061001600340028059009e016c266816900d23ec4340802b021e49f402a406981c6371c0b280c305c24412030c01301c601dc28c85a500c2038c340854528d5018600980af01ae001c04a87dd26f20024096401381ee148c0038c970026329c0fa8b48802703dc057851900ee0544290806d0132004c03489030fba013c52a8009004a047c8548ba70a963b1478e811905160152009c0f700d202bc003806d048e148c2908681055e2fd405492f5192e31d46558ca703ea01845a487670fba1d74009802717f6319a07bc00703f901a600381fd00d2001c04a4069800e12e4036800100d20d9c26740079c3e18ac1c5810901ee02bc00340f78926123c7ce8680800f18ac4c0807700da1a041b38f970e2219f4786815b0ffe001400384bd1f3205a40848b970cd604bc07d80f6825f05a470880e9008d048e6918b6b03e2347208ecb871aea07c46b241099f3212f405a40fb9c8a439a06dcb4b1cd9025665380db1691015604b805517e207f404c80771e1e142a02ac055012e01b404a83dd0fae0a5a04ac077013202bc10a851902a212e402a809700da1cac81b857713021c4470b8e550e0251342108429052e461400087dc80ab02bc03680771c3e0b9410780fb0a32054402a90370129015604b83dd0fae013402a818481f7387c04b814901664bfc18b818480db02bc340811d0cc6042403681490a460b845a48ba717ea03ec458411d823a198c084806d009a1a040a485230e22385c09788b0823b0474331810900da013434081490132111c7a783671f2e381c017821502d2073c203848b0fd621641698266809b0134691406d8246047408490770a1604f43408f9902d202d4315806d091e112c7cb8711081a0f2c939406d8ffe00141c58f9902d202d4331806d054239a41e38267164a216209ecf99016a3ce416782df0ffe00147cc8169016a04f40ad8046827b0efc1e24123821238440918f99016a04f408e810902463e6405a838b0c5641dc03b8dbd0d023e74247844b0819048e33181491a1e148c3ef8710811302bc044411f8a46147c0d1411d9206042408bc0af116204461528b48821302bc04c810902220d9c10a41118cc612f40fe41098106042425e86630396408402781fc81b707d464b40d9994e)) (q (ReplayFast.packedGroup 5 0x3bc3818b0d01362e7c011814302522b2a011c0af13f245ec59b4021887a0da4072803a803f259c00dc6b102720da435d800504ad006604d803e802f1c0c06540138152147c06f4011800a240a004c009004604b2006c0af01b62c7405881fd015e0104041400b815e0612003c09502f60752002c06f000a04c40054005800e001400684e1005a0084330400b8022002c00280af0a4601240068037000e04641a28f5f03f9002e00280af0022147429180c9001a00dc0038013016e002c0bf831f008a0174033810700524e0c3978731280e15646d68745039605ac4e281f3021500460088005015e003401b800700262c74005801703fa3b8402784df0fae0f741b3801b068a053c00c80eb1731006e3ef8007000a0114057800d010240840e583b708ce3c941eb831d08460bbc1a74019868a046200bc005001a00a49c184b30c0203c41ee8bf1028206fc0584011800a02bc0068037000e004c58e800b0a42004400b81fd005212cc755833f067604647af804b00a9005e01687ba802300142908007001641c400b8491019602a40084017800e193c006801708d20c1436d8e430dad005e006855e802703141a280dc801705fc003800d000a02bc01b8045017e04ec06880171c5a148483880a900c6111c0058011a70607f2005c0af018a1a0403d84e5069e3d64179800b111e02ea005c259013a2f6c5e78bcb0f662ee2003c0af116204c4003800d000a02bc0228085163a029c01b925f018a022c2238deb0fbe3d3c36d802f28720f0c70683af15a9001e003800d000a02bc0228085006e00440388073004e0094331800105d6072c08c800d000a0114042800b00ce119c7a7842320350046003800d000a02bc022808500de00047b1801100163d3c2118425174a080c8ec81450102019c00d90088023003405780370231002e053800d0db600bc07a8bc2800f0014014800d015e01140428b1d014e00dc43084e51c3e12cc0a3940701e2001c062820b01b9001e796802909ca12cc31793831c3e218405782eb0232015402581bf1ebe00c414a8233040631fa002c007000a02dc00584011b464d3c0e881cf0066049c0c68011066e059a005c00b0262001c00686db21fa04ec03780a9095d002e0098005001a03b4005806f015e048c08e802f003d002e098800700320724037800b1cb9006600c85230fbd006600c81c100b2001c098800d00de011a00cc007001a07440e78033024e0164a0381aa800f0014009800d029200d403b809900de146429187d70032001c3ef81cf0256394c02c808d035500d60378005010a006600980af000a1004029804c800b01bc05b8131001a) (ReplayFast.packedGroup 4 0x38443c98018800304c4586806f015e05fc004813100020014006809b1206045c52a8ba6800300244b780030002240c0098af302fe4f848a887450f3627140bf84c116aa05844ff8a8d15aa03a4032400382622c32000c131161a02dc0378131024a00040048013001a2bcc0bf91510e861d146d6879b0032000c58e802102c22712010c17f063e0ccca3a89c513fe115c2018192803305fc05791510e8a1e6c00c831f28ea01944e28ad5054205d49bf8e1722522aba00cc17f22a21d143cd915702c2114c4d34013815e04c40048e11030a004c8f7802a802704c4586806f12060024708896f015e05fc1528185003100364b7800980de05fc01089030012003400980af02fe00840308b1d004a2712009c17f00420444481400d815e05fc010811500d6004c28c804301b10026057817f00420034037813101fe009c00487dd00fe012c2c3804303f9009e037813101fe001a006c00d00de05fc057802112062c741528025004e26ea006c17f015e2c74010806f0262240c07f82a5004a00a44db809300121f740064029815e05fc0108903054a009e0308b48804b05fc05782a503d205c45a480db188d004e0099232801301f4004402381c60142010c0050209007e057800501ad006e1b486bb000a058c00d801f0b7604d40108b03018e))) (q (q (ReplayFast.packedGroup 3 0x1bc0008703001e05ec0218120801f04c400d84b9003a003c2659379002e038c5868021174d007600e8094802f005c0004021800625ba00ec00102620064050850b1cba12c490d8b0d19521b8c33b8bd5149e000c011896e803704c400c81fd2706036200cc0010e06007200ac96f161a000c01f817e802702bc52a4005a2a205fa001c09b02fd00060bf80030002038c0548063000a240c00d8b0d12de2abc04d844321c24b3c3398a4f002a27fc02f8013011e2a34069810301921f7c4e24013815e11a46ff80f30676125c051400382fe000405480e300c62c3458b896f15e64f8422090e124ae2a345278673155e) (ReplayFast.packedGroup 2 0x11f41f081cd0266005429e80e0801304c40018903003e004400540078006004402e81311206007c00540038012074c00b81ad00de04c40038013161a000c5d3400780de001a00bc06f0032022409893ec801301bc00c8089026200244b3895f03364fba00ac019162d002e0008703007a0054707800a801f)) (q (ReplayFast.packedGroup 1 0xc00880010e06001401e9159138900160988b0d08ae175400684350012001c001890300de16e400287430e8e1d146d687c10f3643740f7810102d6) (ReplayFast.packedGroup 0 0x1e2c74001801115e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25688 : (runProg 6 (evenMask 217) (s25688,get4 s25688 0) p25688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h80 h103 h104 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u62 := (R (R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124) u126 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s25688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z5414 u56 56) u120 120),Z883,Z883⟩,⟨Z1445,Z7090,Z1445,Z1445⟩,(R u113 Z2506 113)⟩,⟨⟨Z190,(R (R Z4835 u60 60) u124 124),Z190,Z190⟩,⟨Z1025,(R (R Z5568 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1629 u16 16),(R (R Z7428 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z365,(R (R Z5044 u60 60) u124 124),Z365,Z365⟩,⟨Z1170,(R (R Z5785 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z1946 u40 40),(R (R Z7614 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z3263 u125 125)⟩,⟨⟨Z539,(R (R Z5205 u60 60) u124 124),Z539,Z539⟩,⟨Z1335,(R (R Z6864 u44 44) u108 108),Z1335,Z1335⟩,⟨(R Z2236 u108 108),(R (R Z7831 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4740,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z932 u81 81),Z5448,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1484 93),(R (R Z7153 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2549 113)⟩,⟨⟨Z267,(R (R Z4872 u56 56) u120 120),Z267,Z267⟩,⟨(R u93 Z1070 93),Z5610,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1723,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1723,Z1723⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z5084 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1202,(R (R Z5865 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7659,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3333⟩,⟨⟨Z559,Z5246,Z559,Z559⟩,⟨Z1358,(R (R Z6925 u44 44) u108 108),Z1358,Z1358⟩,(R u109 Z2319 109),Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4770,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u81 81),Z5480,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7258 u44 44) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2588 49)⟩,⟨⟨Z295,Z4921,Z295,Z295⟩,⟨Z1117,(R (R Z5669 u60 60) u124 124),Z1117,Z1117⟩,⟨(R (R Z1791 u33 33) u39 39),Z7495,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z3011⟩,⟨⟨Z486,(R (R Z5124 u60 60) u124 124),Z486,Z486⟩,⟨Z1233,(R (R Z6781 u16 16) u80 80),Z1233,Z1233⟩,⟨(R u109 Z2110 109),(R (R Z7714 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3434⟩,⟨⟨Z594,(R (R Z5300 u60 60) u124 124),Z594,Z594⟩,⟨Z1390,Z6977,Z1390,Z1390⟩,(R u109 Z2359 109),Z3710⟩⟩,⟨⟨⟨Z159,Z4803,Z159,Z159⟩,⟨Z1002,Z5526,Z1002,Z1002⟩,⟨(R u29 Z1567 29),(R (R Z7399 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2677 u120 120)⟩,⟨⟨(R u103 Z333 103),Z4978,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1137,Z5718,Z1137,Z1137⟩,⟨Z1854,Z7563,Z1854,Z1854⟩,Z3051⟩,⟨⟨Z507,Z5164,Z507,Z507⟩,⟨(R u93 Z1287 93),Z6807,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z7778 u44 44) u108 108),Z2182,Z2182⟩,Z3495⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5348 u56 56) u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1413,Z7033,Z1413,Z1413⟩,(R u109 (R u103 Z2419 103) 109),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u17 17),Z5422,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1453,Z7105,Z1453,Z1453⟩,(R u113 Z2512 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4845 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1031,Z5576,Z1031,Z1031⟩,⟨Z1637,(R (R Z7433 u16 16) u80 80),Z1637,Z1637⟩,Z2805⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5058,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1181,(R (R Z5804 u60 60) u124 124),Z1181,Z1181⟩,⟨(R u104 Z1954 104),Z7629,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3274⟩,⟨⟨Z544,(R (R Z5218 u56 56) u120 120),Z544,Z544⟩,⟨Z1344,(R (R Z6868 u44 44) u108 108),Z1344,Z1344⟩,(R Z2240 u108 108),Z3585⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z5455,Z941,Z941⟩,⟨(R u93 Z1490 93),Z7164,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2553 113)⟩,⟨⟨Z282,(R (R Z4886 u60 60) u124 124),Z282,Z282⟩,⟨(R u93 Z1083 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1754,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1754,Z1754⟩,Z2946⟩,⟨⟨(R u65 Z440 65),Z5093,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1207,Z6734,Z1207,Z1207⟩,⟨(R u103 Z2022 103),(R (R Z7671 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3355⟩,⟨⟨Z563,Z5257,Z563,Z563⟩,⟨Z1364,(R (R Z6941 u16 16) u80 80),Z1364,Z1364⟩,(R u45 Z2330 45),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4780 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5493,Z990,Z990⟩,⟨(R u93 Z1529 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2603 113)⟩,⟨⟨Z300,Z4936,Z300,Z300⟩,⟨Z1121,Z5687,Z1121,Z1121⟩,⟨(R u103 Z1808 103),Z7509,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3037⟩,⟨⟨Z492,Z5137,Z492,Z492⟩,⟨Z1241,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1241,Z1241⟩,⟨(R u109 Z2122 109),Z7740,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3455⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5311 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1395,(R (R Z6994 u44 44) u108 108),Z1395,Z1395⟩,(R Z2381 u126 126),Z3735⟩⟩,⟨⟨⟨Z175,Z4812,Z175,Z175⟩,⟨Z1006,Z5532,Z1006,Z1006⟩,⟨(R u93 Z1581 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113)⟩,⟨⟨Z340,Z4991,Z340,Z340⟩,⟨Z1143,Z5732,Z1143,Z1143⟩,⟨(R u104 Z1863 104),Z7573,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z511,Z5177,Z511,Z511⟩,⟨Z1307,Z6818,Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z7786,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3501⟩,⟨⟨Z724,Z5363,Z724,Z724⟩,⟨Z1418,Z7066,Z1418,Z1418⟩,(R u109 (R u103 Z2423 103) 109),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3881,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z922,Z5430,Z922,Z922⟩,⟨(R Z1463 u124 124),Z7117,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z232 65),Z4850,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R Z5585 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1647,(R (R Z7440 u16 16) u80 80),Z1647,Z1647⟩,(R u103 Z2827 103)⟩,⟨⟨Z382,Z5066,Z382,Z382⟩,⟨Z1193,(R (R Z5815 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u104 Z1965 104),Z7638,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z548,Z5228,Z548,Z548⟩,⟨Z1348,Z6880,Z1348,Z1348⟩,(R u45 Z2302 45),Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z960 u17 17),(R (R Z5461 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2557 113)⟩,⟨⟨Z287,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z287,Z287⟩,⟨Z1098,(R (R Z5649 u56 56) u120 120),Z1098,Z1098⟩,⟨(R Z1760 u97 97),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z455 u77 77),Z5101,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1215,Z6744,Z1215,Z1215⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7684,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z3393⟩,⟨⟨Z568,(R (R Z5265 u60 60) u124 124),Z568,Z568⟩,⟨Z1380,Z6954,Z1380,Z1380⟩,(R u45 Z2334 45),Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4785,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R (R Z5505 u56 56) u120 120),Z994,Z994⟩,⟨Z1553,(R (R Z7336 u44 44) u108 108),Z1553,Z1553⟩,(R u113 Z2614 113)⟩,⟨⟨Z314,Z4955,Z314,Z314⟩,⟨Z1127,(R (R Z5694 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1818,Z7517,Z1818,Z1818⟩,Z3043⟩,⟨⟨Z499,Z5148,Z499,Z499⟩,⟨(R Z1251 u120 120),(R (R Z6790 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2157 u44 44),Z7758,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3462⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5323 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1404,(R (R Z7016 u44 44) u108 108),Z1404,Z1404⟩,(R u45 Z2386 45),Z3760⟩⟩,⟨⟨⟨Z181,Z4819,Z181,Z181⟩,⟨Z1017,(R (R Z5538 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u93 Z1591 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u103 Z344 103),Z5005,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1147,(R (R Z5743 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R (R Z7581 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z3235 u61 61)⟩,⟨⟨Z519,(R (R Z5189 u56 56) u120 120),Z519,Z519⟩,⟨Z1321,Z6828,Z1321,Z1321⟩,⟨Z2209,Z7795,Z2209,Z2209⟩,Z3531⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5370 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1425,(R (R Z7070 u16 16) u80 80),Z1425,Z1425⟩,(R (R Z2458 u16 16) u44 44),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z927,(R (R Z5440 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1470 29),Z7136,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2529 49)⟩,⟨⟨Z261,Z4858,Z261,Z261⟩,⟨Z1039,Z5602,Z1039,Z1039⟩,⟨(R Z1655 u80 80),(R (R Z7447 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u104 Z389 104),Z5073,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1198,(R (R Z5849 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7649,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3321⟩,⟨⟨Z555,Z5236,Z555,Z555⟩,⟨Z1354,(R (R Z6894 u44 44) u108 108),Z1354,Z1354⟩,(R u109 Z2313 109),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4765 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R (R Z5470 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1505 29),Z7224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2578 49)⟩,⟨⟨Z291,Z4910,Z291,Z291⟩,⟨Z1108,Z5657,Z1108,Z1108⟩,⟨Z1765,(R (R Z7482 u16 16) u80 80),Z1765,Z1765⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z475,(R (R Z5112 u60 60) u124 124),Z475,Z475⟩,⟨Z1228,Z6774,Z1228,Z1228⟩,⟨(R u104 Z2067 104),Z7692,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3399⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5294 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1384,Z6966,Z1384,Z1384⟩,(R u45 Z2338 45),Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4796 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,(R (R Z5517 u56 56) u120 120),Z998,Z998⟩,⟨(R u29 Z1557 29),(R (R Z7346 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2652 u60 60)⟩,⟨⟨Z328,Z4966,Z328,Z328⟩,⟨Z1133,(R (R Z5706 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1834,(R (R Z7547 u44 44) u108 108),Z1834,Z1834⟩,(R Z3047 u124 124)⟩,⟨⟨Z503,Z5158,Z503,Z503⟩,⟨(R u29 Z1255 29),Z6800,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,Z7765,Z2171,Z2171⟩,Z3467⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5336 u56 56) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1409,(R (R Z7021 u44 44) u108 108),Z1409,Z1409⟩,(R u109 Z2409 109),Z3764⟩⟩,⟨⟨⟨Z185,Z4825,Z185,Z185⟩,⟨Z1021,(R (R Z5547 u56 56) u120 120),Z1021,Z1021⟩,⟨(R u93 Z1595 93),(R (R Z7420 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2770⟩,⟨⟨Z353,Z5022,Z353,Z353⟩,⟨Z1154,Z5754,Z1154,Z1154⟩,⟨(R u109 Z1917 109),Z7596,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3258 u125 125)⟩,⟨⟨Z530,Z5195,Z530,Z530⟩,⟨Z1328,Z6838,Z1328,Z1328⟩,⟨Z2230,(R (R Z7823 u44 44) u108 108),Z2230,Z2230⟩,Z3545⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5399 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1440,(R (R Z7077 u16 16) u80 80),Z1440,Z1440⟩,(R u104 Z2469 104),Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3874,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z894,(R (R Z5416 u60 60) u124 124),Z894,Z894⟩,⟨Z1447,Z7094,Z1447,Z1447⟩,(R u113 Z2507 113)⟩,⟨⟨Z192,Z4837,Z192,Z192⟩,⟨Z1027,(R (R Z5569 u60 60) u124 124),Z1027,Z1027⟩,⟨(R Z1630 u16 16),(R (R Z7429 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z374 u16 16),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1172,(R (R Z5798 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1948 u40 40),Z7618,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3264⟩,⟨⟨Z541,Z5208,Z541,Z541⟩,⟨Z1336,(R (R Z6865 u44 44) u108 108),Z1336,Z1336⟩,⟨(R Z2237 u108 108),Z7843,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4744,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u81 81),(R (R Z5450 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1485 93),(R (R Z7154 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z275,(R (R Z4873 u60 60) u124 124),Z275,Z275⟩,⟨(R u93 Z1076 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1735 u33 33),(R (R Z7455 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z5085 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1203,Z1203⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7667 u44 44) u108 108),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3337⟩,⟨⟨Z560,Z5247,Z560,Z560⟩,⟨Z1359,(R (R Z6932 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2322 109),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4771,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u81 81),Z5488,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7277 u44 44) u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2590 49)⟩,⟨⟨Z296,Z4923,Z296,Z296⟩,⟨Z1118,Z5673,Z1118,Z1118⟩,⟨(R u103 Z1796 103),Z7496,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z3016⟩,⟨⟨Z488,Z5131,Z488,Z488⟩,⟨Z1235,(R (R Z6782 u16 16) u80 80),Z1235,Z1235⟩,⟨(R u109 Z2115 109),(R (R Z7716 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3451⟩,⟨⟨Z599,(R (R Z5304 u60 60) u124 124),Z599,Z599⟩,⟨Z1391,Z6980,Z1391,Z1391⟩,(R u109 Z2360 109),Z3716⟩⟩,⟨⟨⟨Z160,Z4806,Z160,Z160⟩,⟨Z1003,(R (R Z5528 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u29 Z1568 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z334,Z4980,Z334,Z334⟩,⟨Z1139,Z5719,Z1139,Z1139⟩,⟨(R u104 Z1856 104),Z7567,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u62 Z3169 62)⟩,⟨⟨Z508,Z5172,Z508,Z508⟩,⟨(R u93 Z1292 93),Z6812,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R (R Z7779 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3496⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5349 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1414,Z7034,Z1414,Z1414⟩,(R u109 Z2420 109),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u17 17),Z5424,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1456,Z7106,Z1456,Z1456⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4846 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1032,(R (R Z5578 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1639,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z1639,Z1639⟩,(R (R Z2808 u39 39) u56 56)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5060,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1186,Z5806,Z1186,Z1186⟩,⟨(R u104 Z1962 104),Z7631,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u62 Z3280 62)⟩,⟨⟨Z545,(R (R Z5219 u60 60) u124 124),Z545,Z545⟩,⟨Z1345,Z6873,Z1345,Z1345⟩,Z2241,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4751,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z957 u17 17),Z5457,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1493 93),Z7169,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113)⟩,⟨⟨Z283,Z4888,Z283,Z283⟩,⟨(R u93 Z1088 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1755,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z1755,Z1755⟩,(R u62 Z2952 62)⟩,⟨⟨(R u65 Z441 65),Z5096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1209,Z6735,Z1209,Z1209⟩,⟨(R u103 Z2029 103),(R (R Z7672 u44 44) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3357⟩,⟨⟨Z564,Z5261,Z564,Z564⟩,⟨Z1368,(R (R Z6943 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2331 45),Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4781 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R (R Z5496 u60 60) u124 124),Z991,Z991⟩,⟨(R u93 Z1531 93),(R (R Z7306 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2604 113)⟩,⟨⟨Z302,Z4938,Z302,Z302⟩,⟨Z1122,(R (R Z5689 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z7511,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3038⟩,⟨⟨Z496,Z5141,Z496,Z496⟩,⟨Z1244,(R (R Z6787 u16 16) u80 80),Z1244,Z1244⟩,⟨(R Z2133 u97 97),(R (R Z7749 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3456⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5313,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1396,Z6996,Z1396,Z1396⟩,Z2382,Z3756⟩⟩,⟨⟨⟨Z176,Z4814,Z176,Z176⟩,⟨Z1007,Z5533,Z1007,Z1007⟩,⟨(R u93 Z1582 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u103 Z341 103),Z4995,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1144,(R (R Z5735 u60 60) u124 124),Z1144,Z1144⟩,⟨(R Z1868 u108 108),Z7575,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3211⟩,⟨⟨Z512,(R (R Z5179 u56 56) u120 120),Z512,Z512⟩,⟨Z1310,(R (R Z6822 u44 44) u108 108),Z1310,Z1310⟩,⟨(R Z2188 u108 108),Z7788,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3505⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5364,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1419,Z7067,Z1419,Z1419⟩,(R u109 Z2424 109),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z923,Z5432,Z923,Z923⟩,⟨(R Z1464 u124 124),(R (R Z7121 u44 44) u108 108),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z233 65),Z4852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1036,(R (R Z5595 u60 60) u124 124),Z1036,Z1036⟩,⟨Z1650,(R (R Z7443 u16 16) u80 80),Z1650,Z1650⟩,(R u103 Z2829 103)⟩,⟨⟨(R u104 Z383 104),(R (R Z5069 u56 56) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1195,(R (R Z5840 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u104 Z1966 104),Z7641,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z550,(R (R Z5231 u56 56) u120 120),Z550,Z550⟩,⟨Z1349,Z6882,Z1349,Z1349⟩,(R u45 Z2303 45),Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,Z5463,Z967,Z967⟩,⟨(R u29 Z1502 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113)⟩,⟨⟨Z288,(R (R Z4900 u56 56) u120 120),Z288,Z288⟩,⟨Z1099,(R (R Z5651 u60 60) u124 124),Z1099,Z1099⟩,⟨(R Z1761 u97 97),(R (R Z7476 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2970 u60 60)⟩,⟨⟨Z459,Z5104,Z459,Z459⟩,⟨Z1218,Z6745,Z1218,Z1218⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7686,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z3394⟩,⟨⟨Z573,Z5278,Z573,Z573⟩,⟨Z1381,Z6958,Z1381,Z1381⟩,(R u62 (R u45 Z2335 45) 62),Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4788,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z5507 u60 60) u124 124),Z995,Z995⟩,⟨(R u29 Z1554 29),Z7340,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2615 113)⟩,⟨⟨Z317,Z4959,Z317,Z317⟩,⟨Z1128,Z5697,Z1128,Z1128⟩,⟨Z1821,Z7530,Z1821,Z1821⟩,Z3044⟩,⟨⟨Z500,Z5150,Z500,Z500⟩,⟨(R Z1252 u120 120),(R (R Z6792 u16 16) u80 80),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2158 u44 44),Z7760,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3463⟩,⟨⟨Z671,(R (R Z5324 u60 60) u124 124),Z671,Z671⟩,⟨Z1406,(R (R Z7018 u44 44) u108 108),Z1406,Z1406⟩,(R u45 Z2394 45),Z3761⟩⟩,⟨⟨⟨Z182,Z4820,Z182,Z182⟩,⟨Z1018,(R (R Z5539 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u93 Z1592 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2734⟩,⟨⟨(R u103 Z345 103),(R (R Z5009 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1148,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z7582,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z3237 u61 61)⟩,⟨⟨Z522,(R (R Z5191 u60 60) u124 124),Z522,Z522⟩,⟨Z1322,(R (R Z6832 u44 44) u108 108),Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z7796,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3536⟩,⟨⟨(R Z750 u13 13),Z5375,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1427,(R (R Z7072 u16 16) u80 80),Z1427,Z1427⟩,(R (R Z2459 u16 16) u40 40),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z929,Z5442,Z929,Z929⟩,⟨(R u29 Z1473 29),(R (R Z7138 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2530 49)⟩,⟨⟨Z262,Z4859,Z262,Z262⟩,⟨Z1040,(R (R Z5604 u56 56) u120 120),Z1040,Z1040⟩,⟨(R Z1656 u80 80),(R (R Z7448 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u104 Z392 104),Z5077,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1199,(R (R Z5851 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7651,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z3323⟩,⟨⟨Z556,Z5238,Z556,Z556⟩,⟨Z1355,(R (R Z6902 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2314 109),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z5474,Z981,Z981⟩,⟨(R u29 Z1506 29),Z7235,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2579 49)⟩,⟨⟨Z292,Z4911,Z292,Z292⟩,⟨Z1111,(R (R Z5660 u60 60) u124 124),Z1111,Z1111⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7485 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z477,Z5114,Z477,Z477⟩,⟨Z1229,Z6777,Z1229,Z1229⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z7698 u44 44) u108 108),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,Z3417⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5295 u60 60) u124 124),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1385,Z6970,Z1385,Z1385⟩,(R u62 (R u45 Z2339 45) 62),Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R (R Z5518 u60 60) u124 124),Z999,Z999⟩,⟨(R u29 Z1564 29),Z7369,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2670⟩,⟨⟨(R u103 Z330 103),Z4972,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1134,Z5708,Z1134,Z1134⟩,⟨(R u104 Z1845 104),(R (R Z7551 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3048 u124 124)⟩,⟨⟨Z504,Z5159,Z504,Z504⟩,⟨(R Z1278 u17 17),Z6803,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2172,Z7767,Z2172,Z2172⟩,Z3488⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5337 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1410,Z7022,Z1410,Z1410⟩,(R u109 (R u103 Z2410 103) 109),Z3765⟩⟩,⟨⟨⟨Z187,Z4827,Z187,Z187⟩,⟨Z1022,Z5552,Z1022,Z1022⟩,⟨Z1606,(R (R Z7422 u16 16) u80 80),Z1606,Z1606⟩,Z2779⟩,⟨⟨Z354,(R (R Z5038 u56 56) u120 120),Z354,Z354⟩,⟨Z1155,(R (R Z5758 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1924,(R (R Z7598 u44 44) u108 108),Z1924,Z1924⟩,(R Z3259 u125 125)⟩,⟨⟨Z531,Z5197,Z531,Z531⟩,⟨Z1329,(R (R Z6841 u44 44) u108 108),Z1329,Z1329⟩,⟨Z2231,(R (R Z7824 u44 44) u108 108),Z2231,Z2231⟩,Z3546⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5400 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1441,(R (R Z7078 u16 16) u80 80),Z1441,Z1441⟩,(R u104 Z2475 104),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u17 17),Z5418,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1450,Z7096,Z1450,Z1450⟩,(R u113 Z2508 113)⟩,⟨⟨Z193,Z4838,Z193,Z193⟩,⟨Z1029,Z5571,Z1029,Z1029⟩,⟨(R Z1631 u16 16),(R (R Z7430 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2787⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5053 u56 56) u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1178,(R (R Z5799 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u104 Z1951 104),Z7623,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u62 Z3267 62)⟩,⟨⟨Z542,Z5211,Z542,Z542⟩,⟨Z1337,(R (R Z6866 u44 44) u108 108),Z1337,Z1337⟩,⟨(R Z2238 u108 108),Z7850,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4747 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),(R (R Z5451 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1486 93),(R (R Z7155 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z276,Z4875,Z276,Z276⟩,⟨(R u93 Z1077 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1736 u33 33),(R (R Z7460 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u1 Z414 1),Z5088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1204,(R (R Z6716 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7668 u44 44) u108 108),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3339⟩,⟨⟨Z561,(R (R Z5254 u56 56) u120 120),Z561,Z561⟩,⟨Z1360,(R (R Z6934 u16 16) u80 80),Z1360,Z1360⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),(R (R Z5490 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1527 93),Z7280,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49)⟩,⟨⟨Z297,Z4926,Z297,Z297⟩,⟨Z1119,Z5674,Z1119,Z1119⟩,⟨Z1799,Z7498,Z1799,Z1799⟩,Z3018⟩,⟨⟨Z489,Z5132,Z489,Z489⟩,⟨Z1238,(R (R Z6783 u16 16) u80 80),Z1238,Z1238⟩,⟨(R u109 Z2116 109),(R (R Z7717 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3452⟩,⟨⟨Z605,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z605,Z605⟩,⟨Z1392,Z6981,Z1392,Z1392⟩,(R u109 Z2362 109),Z3719⟩⟩,⟨⟨⟨Z165,(R (R Z4809 u56 56) u120 120),Z165,Z165⟩,⟨Z1004,(R (R Z5529 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u29 Z1569 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u103 Z335 103),Z4981,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1140,(R (R Z5722 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u104 Z1857 104),(R (R Z7571 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z509,(R (R Z5174 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1293 93),Z6815,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R (R Z7780 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3498⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5359 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1415,Z7055,Z1415,Z1415⟩,(R u109 Z2421 109),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R (R Z5427 u56 56) u120 120),Z920,Z920⟩,⟨(R Z1461 u124 124),(R (R Z7111 u44 44) u108 108),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u65 Z226 65),Z4848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1033,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1033,Z1033⟩,⟨Z1641,(R (R Z7438 u16 16) u80 80),Z1641,Z1641⟩,(R Z2809 u56 56)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5061,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1187,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1187,Z1187⟩,⟨(R u104 Z1963 104),(R (R Z7636 u44 44) u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3300⟩,⟨⟨Z546,Z5221,Z546,Z546⟩,⟨Z1346,Z6875,Z1346,Z1346⟩,(R u45 Z2297 45),Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z958 u17 17),Z5458,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7172,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2555 113)⟩,⟨⟨Z284,(R (R Z4891 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1091 u81 81),(R (R Z5643 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1756,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z1756,Z1756⟩,(R u62 Z2953 62)⟩,⟨⟨(R u65 Z446 65),(R (R Z5098 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1212,(R (R Z6741 u44 44) u108 108),Z1212,Z1212⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7679,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z3385⟩,⟨⟨Z565,Z5262,Z565,Z565⟩,⟨Z1369,(R (R Z6945 u16 16) u80 80),Z1369,Z1369⟩,(R u62 (R u45 Z2332 45) 62),Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4783,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5498,Z992,Z992⟩,⟨(R u93 Z1532 93),Z7320,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2605 113)⟩,⟨⟨Z305,(R (R Z4948 u56 56) u120 120),Z305,Z305⟩,⟨Z1124,(R (R Z5690 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u103 Z1810 103),(R (R Z7515 u44 44) u108 108),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z3041⟩,⟨⟨Z497,Z5142,Z497,Z497⟩,⟨Z1248,(R (R Z6788 u16 16) u80 80),Z1248,Z1248⟩,⟨Z2136,(R (R Z7751 u44 44) u108 108),Z2136,Z2136⟩,Z3458⟩,⟨⟨(R Z615 u108 108),Z5316,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1401,(R (R Z7002 u44 44) u108 108),Z1401,Z1401⟩,(R u45 Z2383 45),Z3758⟩⟩,⟨⟨⟨Z177,Z4815,Z177,Z177⟩,⟨Z1008,Z5535,Z1008,Z1008⟩,⟨(R u93 Z1583 93),(R (R Z7410 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u103 Z342 103),(R (R Z4998 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1145,Z5737,Z1145,Z1145⟩,⟨(R (R Z1894 u33 33) u39 39),Z7576,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z3216⟩,⟨⟨Z513,(R (R Z5180 u60 60) u124 124),Z513,Z513⟩,⟨Z1311,Z6823,Z1311,Z1311⟩,⟨Z2189,Z7790,Z2189,Z2189⟩,Z3506⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5366,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1421,(R (R Z7068 u16 16) u80 80),Z1421,Z1421⟩,Z2435,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z5434,Z924,Z924⟩,⟨(R Z1465 u124 124),Z7126,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z244 u77 77),(R (R Z4855 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1037,Z5597,Z1037,Z1037⟩,⟨(R Z1653 u80 80),(R (R Z7444 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u103 Z2830 103)⟩,⟨⟨Z385,(R (R Z5070 u60 60) u124 124),Z385,Z385⟩,⟨Z1196,Z5842,Z1196,Z1196⟩,⟨Z1969,Z7642,Z1969,Z1969⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z551,(R (R Z5232 u60 60) u124 124),Z551,Z551⟩,⟨Z1350,Z6883,Z1350,Z1350⟩,(R u45 Z2306 45),Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,Z5464,Z968,Z968⟩,⟨(R u29 Z1503 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2574⟩,⟨⟨Z289,(R (R Z4902 u60 60) u124 124),Z289,Z289⟩,⟨Z1105,Z5654,Z1105,Z1105⟩,⟨(R Z1762 u97 97),(R (R Z7478 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2992⟩,⟨⟨Z471,Z5109,Z471,Z471⟩,⟨(R Z1223 u56 56),Z6747,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7687,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z3395⟩,⟨⟨Z579,(R (R Z5281 u56 56) u120 120),Z579,Z579⟩,⟨Z1382,Z6959,Z1382,Z1382⟩,(R u45 Z2336 45),Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4789,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,Z5509,Z996,Z996⟩,⟨(R u29 Z1555 29),Z7341,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z4962 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1131,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1131,Z1131⟩,⟨Z1822,(R (R Z7532 u44 44) u108 108),Z1822,Z1822⟩,Z3045⟩,⟨⟨Z501,(R (R Z5153 u56 56) u120 120),Z501,Z501⟩,⟨(R Z1253 u120 120),Z6793,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2159 u44 44),Z7762,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3464⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5329,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1407,(R (R Z7019 u44 44) u108 108),Z1407,Z1407⟩,(R u45 Z2395 45),Z3762⟩⟩,⟨⟨⟨Z183,(R (R Z4822 u56 56) u120 120),Z183,Z183⟩,⟨Z1019,Z5541,Z1019,Z1019⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 Z2752 62)⟩,⟨⟨(R u103 Z346 103),Z5011,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1151,(R (R Z5749 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7583,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3242⟩,⟨⟨Z524,Z5193,Z524,Z524⟩,⟨Z1323,Z6833,Z1323,Z1323⟩,⟨(R Z2214 u44 44),(R (R Z7821 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3540⟩,⟨⟨Z767,(R (R Z5378 u56 56) u120 120),Z767,Z767⟩,⟨Z1430,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1430,Z1430⟩,(R (R (R Z2460 u16 16) u40 40) u44 44),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z930 u81 81),Z5443,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1474 29),Z7142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2531 49)⟩,⟨⟨Z263,(R (R Z4864 u56 56) u120 120),Z263,Z263⟩,⟨Z1041,(R (R Z5605 u60 60) u124 124),Z1041,Z1041⟩,⟨(R Z1657 u80 80),(R (R Z7449 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u104 Z395 104),Z5078,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1200,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7653 u44 44) u108 108),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3325⟩,⟨⟨Z557,(R (R Z5243 u56 56) u120 120),Z557,Z557⟩,⟨Z1356,Z6912,Z1356,Z1356⟩,(R u109 Z2315 109),Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4768,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u81 81),(R (R Z5477 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7237,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2586 49)⟩,⟨⟨Z293,(R (R Z4918 u60 60) u124 124),Z293,Z293⟩,⟨Z1113,Z5662,Z1113,Z1113⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7487 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z478,Z5116,Z478,Z478⟩,⟨Z1230,(R (R Z6779 u16 16) u80 80),Z1230,Z1230⟩,⟨(R u45 Z2084 45),Z7700,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3427⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5297,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1388,(R (R Z6975 u44 44) u108 108),Z1388,Z1388⟩,(R u109 Z2356 109),Z3703⟩⟩,⟨⟨⟨Z141,Z4800,Z141,Z141⟩,⟨Z1000,Z5521,Z1000,Z1000⟩,⟨(R u29 Z1565 29),Z7394,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z331,(R (R Z4975 u56 56) u120 120),Z331,Z331⟩,⟨Z1135,(R (R Z5713 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u104 Z1850 104),Z7552,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R Z3049 u124 124)⟩,⟨⟨Z505,(R (R Z5161 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1281 93),Z6805,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z7768,Z2179,Z2179⟩,Z3489⟩,⟨⟨(R Z696 u13 13),Z5339,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1411,Z7030,Z1411,Z1411⟩,(R u109 Z2411 109),Z3767⟩⟩,⟨⟨⟨Z188,Z4831,Z188,Z188⟩,⟨Z1023,(R (R Z5556 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z1627 u16 16),(R (R Z7423 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z356,(R (R Z5039 u60 60) u124 124),Z356,Z356⟩,⟨Z1158,(R (R Z5770 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1931,Z7604,Z1931,Z1931⟩,(R Z3260 u125 125)⟩,⟨⟨Z534,Z5198,Z534,Z534⟩,⟨Z1330,Z6847,Z1330,Z1330⟩,⟨Z2232,(R (R Z7826 u44 44) u108 108),Z2232,Z2232⟩,Z3555⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5405 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1442,(R (R Z7079 u16 16) u80 80),Z1442,Z1442⟩,(R (R Z2484 u80 80) u108 108),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u17 17),Z5420,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1451,(R (R Z7100 u44 44) u108 108),Z1451,Z1451⟩,(R u113 Z2511 113)⟩,⟨⟨(R u1 Z195 1),Z4842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R (R Z5574 u60 60) u124 124),Z1030,Z1030⟩,⟨(R Z1632 u16 16),(R (R Z7431 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2802⟩,⟨⟨(R Z376 u40 40),(R (R Z5055 u60 60) u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1180,Z5801,Z1180,Z1180⟩,⟨(R u104 Z1953 104),Z7624,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u62 Z3268 62)⟩,⟨⟨Z543,Z5216,Z543,Z543⟩,⟨Z1341,(R (R Z6867 u44 44) u108 108),Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z7851,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4748 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5453,Z936,Z936⟩,⟨(R u93 Z1489 93),(R (R Z7157 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z281,(R (R Z4885 u56 56) u120 120),Z281,Z281⟩,⟨(R u93 Z1082 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z1753,Z1753⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z434 65),Z5091,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,(R (R Z6733 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u103 Z2019 103),(R (R Z7670 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3351⟩,⟨⟨Z562,(R (R Z5255 u60 60) u124 124),Z562,Z562⟩,⟨Z1363,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1363,Z1363⟩,Z2329,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4775,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,(R (R Z5491 u60 60) u124 124),Z989,Z989⟩,⟨(R u93 Z1528 93),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2602 113)⟩,⟨⟨Z299,(R (R Z4934 u60 60) u124 124),Z299,Z299⟩,⟨Z1120,(R (R Z5677 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1800,Z7500,Z1800,Z1800⟩,(R Z3023 u60 60)⟩,⟨⟨Z491,(R (R Z5135 u60 60) u124 124),Z491,Z491⟩,⟨Z1239,(R (R Z6784 u16 16) u80 80),Z1239,Z1239⟩,⟨(R u109 Z2121 109),Z7718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3454⟩,⟨⟨(R Z612 u80 80),(R (R Z5309 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R (R Z6985 u44 44) u108 108),Z1394,Z1394⟩,(R u109 Z2364 109),Z3722⟩⟩,⟨⟨⟨Z172,(R (R Z4810 u60 60) u124 124),Z172,Z172⟩,⟨Z1005,Z5531,Z1005,Z1005⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z336 103),(R (R Z4988 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1142,Z5724,Z1142,Z1142⟩,⟨Z1860,Z7572,Z1860,Z1860⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z510,(R (R Z5175 u60 60) u124 124),Z510,Z510⟩,⟨(R Z1304 u81 81),Z6817,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2185 u108 108),(R (R Z7781 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3500⟩,⟨⟨(R Z722 u77 77),(R (R Z5360 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1416,Z7057,Z1416,Z1416⟩,(R u109 (R u103 Z2422 103) 109),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R (R Z5428 u60 60) u124 124),Z921,Z921⟩,⟨(R Z1462 u124 124),Z7115,(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2522⟩,⟨⟨(R u65 Z227 65),Z4849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1034,(R (R Z5583 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1645,(R (R Z7439 u16 16) u80 80),Z1645,Z1645⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z380,Z5064,Z380,Z380⟩,⟨Z1190,(R (R Z5813 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u104 Z1964 104),Z7637,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z547,Z5222,Z547,Z547⟩,⟨Z1347,Z6877,Z1347,Z1347⟩,(R u45 Z2298 45),Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4755,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u17 17),(R (R Z5460 u56 56) u120 120),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1500,(R (R Z7193 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2556 113)⟩,⟨⟨Z285,(R (R Z4895 u60 60) u124 124),Z285,Z285⟩,⟨Z1095,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1095,Z1095⟩,⟨(R Z1759 u97 97),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u65 Z447 65),(R (R Z5099 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1213,Z6743,Z1213,Z1213⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7681,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3392⟩,⟨⟨Z567,(R (R Z5264 u56 56) u120 120),Z567,Z567⟩,⟨Z1370,Z6947,Z1370,Z1370⟩,(R u45 Z2333 45),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z993,Z993⟩,⟨(R u93 Z1534 93),Z7332,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2612 113)⟩,⟨⟨Z308,(R (R Z4949 u60 60) u124 124),Z308,Z308⟩,⟨Z1125,Z5692,Z1125,Z1125⟩,⟨(R Z1815 u97 97),Z7516,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3042⟩,⟨⟨Z498,(R (R Z5145 u60 60) u124 124),Z498,Z498⟩,⟨(R Z1250 u120 120),(R (R Z6789 u16 16) u80 80),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2156,(R (R Z7753 u44 44) u108 108),Z2156,Z2156⟩,Z3460⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5318,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1402,Z7004,Z1402,Z1402⟩,(R u45 Z2385 45),Z3759⟩⟩,⟨⟨⟨Z178,Z4816,Z178,Z178⟩,⟨Z1009,Z5536,Z1009,Z1009⟩,⟨(R u93 Z1590 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2720 113)⟩,⟨⟨Z343,(R (R Z4999 u60 60) u124 124),Z343,Z343⟩,⟨Z1146,(R (R Z5740 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7577,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z3234 u61 61)⟩,⟨⟨Z518,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z518,Z518⟩,⟨Z1315,Z6826,Z1315,Z1315⟩,⟨Z2205,Z7793,Z2205,Z2205⟩,Z3527⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5369 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1424,(R (R Z7069 u16 16) u80 80),Z1424,Z1424⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z5439 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1468 29),Z7134,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2527 49)⟩,⟨⟨Z247,(R (R Z4856 u60 60) u124 124),Z247,Z247⟩,⟨Z1038,Z5599,Z1038,Z1038⟩,⟨Z1654,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1654,Z1654⟩,(R u103 Z2832 103)⟩,⟨⟨(R u104 Z386 104),Z5072,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1197,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1197,Z1197⟩,⟨Z1975,(R (R Z7645 u44 44) u108 108),Z1975,Z1975⟩,Z3318⟩,⟨⟨Z554,Z5234,Z554,Z554⟩,⟨Z1353,(R (R Z6886 u16 16) u80 80),Z1353,Z1353⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3613⟩⟩,⟨⟨⟨Z87,(R (R Z4764 u56 56) u120 120),Z87,Z87⟩,⟨Z970,(R (R Z5469 u56 56) u120 120),Z970,Z970⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2576 49)⟩,⟨⟨Z290,Z4909,Z290,Z290⟩,⟨Z1107,Z5656,Z1107,Z1107⟩,⟨(R Z1763 u97 97),(R (R Z7481 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z472,(R (R Z5111 u56 56) u120 120),Z472,Z472⟩,⟨(R Z1224 u56 56),Z6761,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z7690 u44 44) u108 108),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,Z3397⟩,⟨⟨(R Z586 u16 16),(R (R Z5282 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,(R (R Z6964 u44 44) u108 108),Z1383,Z1383⟩,(R u62 (R u45 Z2337 45) 62),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4795 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,Z5514,Z997,Z997⟩,⟨(R u29 Z1556 29),Z7342,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z325 u39 39),(R (R Z4963 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1132,(R (R Z5704 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1828,Z7538,Z1828,Z1828⟩,(R Z3046 u124 124)⟩,⟨⟨Z502,(R (R Z5154 u60 60) u124 124),Z502,Z502⟩,⟨Z1254,Z6795,Z1254,Z1254⟩,⟨Z2170,Z7763,Z2170,Z2170⟩,Z3465⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5330,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1408,(R (R Z7020 u44 44) u108 108),Z1408,Z1408⟩,(R u45 Z2398 45),Z3763⟩⟩,⟨⟨⟨Z184,(R (R Z4823 u60 60) u124 124),Z184,Z184⟩,⟨Z1020,Z5542,Z1020,Z1020⟩,⟨(R u93 Z1594 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u62 Z2754 62)⟩,⟨⟨Z347,Z5014,Z347,Z347⟩,⟨Z1152,(R (R Z5751 u60 60) u124 124),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7587,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3246⟩,⟨⟨Z525,Z5194,Z525,Z525⟩,⟨Z1327,Z6834,Z1327,Z1327⟩,⟨Z2229,(R (R Z7822 u44 44) u108 108),Z2229,Z2229⟩,Z3542⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5386 u56 56) u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1437 u60 60),(R (R Z7076 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R (R (R Z2461 u16 16) u40 40) u44 44),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z931 u81 81),Z5447,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7144,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2532 49)⟩,⟨⟨Z265,(R (R Z4865 u60 60) u124 124),Z265,Z265⟩,⟨(R u29 Z1044 29),Z5607,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R (R Z7450 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u104 Z398 104),Z5079,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1201,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1201,Z1201⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7657,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3328⟩,⟨⟨Z558,(R (R Z5244 u60 60) u124 124),Z558,Z558⟩,⟨Z1357,Z6914,Z1357,Z1357⟩,(R u109 Z2318 109),Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4769,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u81 81),(R (R Z5478 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1508 29),Z7254,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49)⟩,⟨⟨Z294,Z4920,Z294,Z294⟩,⟨Z1114,(R (R Z5668 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z1788 u33 33) u39 39),Z7490,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2999⟩,⟨⟨Z483,Z5117,Z483,Z483⟩,⟨Z1232,(R (R Z6780 u16 16) u80 80),Z1232,Z1232⟩,⟨(R Z2107 u33 33),(R (R Z7713 u44 44) u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3432⟩,⟨⟨Z593,(R (R Z5299 u56 56) u120 120),Z593,Z593⟩,⟨Z1389,Z6976,Z1389,Z1389⟩,(R u109 Z2357 109),Z3708⟩⟩,⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨Z1001,Z5525,Z1001,Z1001⟩,⟨(R u29 Z1566 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z332,(R (R Z4976 u60 60) u124 124),Z332,Z332⟩,⟨Z1136,(R (R Z5714 u60 60) u124 124),Z1136,Z1136⟩,⟨(R u104 Z1851 104),Z7558,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z3050 u124 124)⟩,⟨⟨Z506,(R (R Z5162 u60 60) u124 124),Z506,Z506⟩,⟨(R u93 Z1286 93),Z6806,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z7777 u44 44) u108 108),Z2180,Z2180⟩,Z3493⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5342,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1412,Z7031,Z1412,Z1412⟩,(R u109 Z2412 109),Z3769⟩⟩,⟨⟨⟨Z189,(R (R Z4834 u56 56) u120 120),Z189,Z189⟩,⟨Z1024,Z5566,Z1024,Z1024⟩,⟨Z1628,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1628,Z1628⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z359,Z5041,Z359,Z359⟩,⟨Z1167,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1167,Z1167⟩,⟨Z1943,(R (R Z7613 u44 44) u108 108),Z1943,Z1943⟩,(R Z3261 u125 125)⟩,⟨⟨Z536,(R (R Z5204 u56 56) u120 120),Z536,Z536⟩,⟨Z1333,Z6855,Z1333,Z1333⟩,⟨Z2235,(R (R Z7828 u44 44) u108 108),Z2235,Z2235⟩,Z3559⟩,⟨⟨(R Z776 u77 77),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1444,(R (R Z7081 u16 16) u80 80),Z1444,Z1444⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25688 ok25688)
