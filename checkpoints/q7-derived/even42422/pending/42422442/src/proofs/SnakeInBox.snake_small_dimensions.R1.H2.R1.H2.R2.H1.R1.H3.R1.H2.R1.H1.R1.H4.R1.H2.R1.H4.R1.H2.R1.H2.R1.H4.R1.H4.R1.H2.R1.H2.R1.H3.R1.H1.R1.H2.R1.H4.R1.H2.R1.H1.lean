import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s38896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719069) (lf 118760543928328) (lf 57349)) (node (lf 11068316684945203691532) (lf 12885450816) (lf 1107993268392165444) (lf 11068316684945203691532)) (node (lf 6912794631) (lf 112163071557696) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 138004682096648) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888517) (lf 3293453) (lf 828752495148040206) (lf 24740957888517)) (node (lf 93091568025198314593337364) (lf 1144003926154002462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698319) (lf 9298113862040845713436) (lf 7449698319) (lf 7449698319)) (node (lf 8389501035) (lf 137999715794980) (lf 8389501035) (lf 8389501035))) (node (node (lf 819742003734659206) (lf 3408193) (lf 7305658333195195957270) (lf 819742003734659206)) (node (lf 11511056563710617616424) (lf 1144019869408149568) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8191327264458147414166) (lf 9371810772940340330536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 140750642700356) (lf 16443662515) (lf 16443662515))) (node (node (lf 56628003282983) (lf 3539313) (lf 8560181054193896308774) (lf 56628003282983)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 9371954894725486215220) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905775308983) (lf 140754334695542) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1335431) (lf 141304358953151) (lf 17181638664) (lf 1335431)) (node (lf 34637770711055) (lf 15033172003) (lf 140751985492038) (lf 34637770711055)) (node (lf 44535120453641) (lf 136353133035596) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 17181925388) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3490077) (lf 101160438923278) (lf 1204243)) (node (lf 134702322458773) (lf 864785697394393132) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 8264925058224903012382) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1130511269750145062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990895282651873428) (lf 3539273) (lf 8781397866791225835556) (lf 990895282651873428)) (node (lf 1116998273120780456) (lf 1135019267223158860) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1117015867454570708) (lf 9150593959243499175976) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329169461) (lf 14496784464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 127005338427527) (lf 3473785) (lf 1108004266729979942) (lf 127005338427527)) (node (lf 17114325175) (lf 112161460944936) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 8265096213702441074752) (lf 14967038111) (lf 14967038111)) (node (lf 66528306077753) (lf 127550328258568) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630683653) (lf 141304224555201) (lf 891794094777597964) (lf 4630683653)) (node (lf 12953444525) (lf 756694358065217564) (lf 140753058463824) (lf 12953444525)) (node (lf 127557845983428) (lf 139654620758136) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046450943836164) (lf 3227943) (lf 127557845188622) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 878307492130979886) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 9371846796239801221150) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040495) (lf 891813891691561016) (lf 1040495) (lf 1040495))) (node (node (lf 123158188507292) (lf 3408215) (lf 1153030367264423972) (lf 123158188507292)) (node (lf 1548443) (lf 1135024762163740739) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 8265096202707324796972) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 130856380489838) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112224777) (lf 3473791) (lf 9002902921859335503928) (lf 57727112224777)) (node (lf 1581241) (lf 136350985551916) (lf 1581241) (lf 1581241)) (node (lf 1153045214564942040) (lf 9298167931624653324364) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956283625) (lf 882795691481792520) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 1098987168514752524) (lf 4765048839)) (node (lf 16308953267) (lf 756694358199435294) (lf 9076870070726705397868) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 9150359765465805717532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 1130512368188047382) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 3424565) (lf 7305658332095684329492) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1116992774085738550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 7895990182247599030312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449976937) (lf 1130538758749208632) (lf 7449976937) (lf 7449976937))) (node (node (lf 88255274414894044026257412) (lf 3539297) (lf 9076861023945032040484) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 95667980976156) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 9298077843139431333934) (lf 6241820749) (lf 6241820749)) (node (lf 66528440148023) (lf 1130534364192292972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3020251147) (lf 11544059948) (lf 8781695115361749106744) (lf 3020251147)) (node (lf 97926681079912863791333380) (lf 109963242962996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 137999849668616) (lf 1990887) (lf 1990887)) (node (lf 2056315) (lf 891813885987192840) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 90119) (lf 9445872513900345131228) (lf 1098987168514752520) (lf 90119)) (node (lf 11068532865973856010252) (lf 13422362691) (lf 1153049061109858372) (lf 11068532865973856010252)) (node (lf 127007083520135) (lf 136352327729216) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906709733) (lf 17181925384) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797112474035109892) (lf 3178773) (lf 118758261948430) (lf 9887797112474035109892)) (node (lf 134702591025331) (lf 783718705078321192) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588385046542) (lf 6420223629252828135454) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792478765) (lf 1130531060825522212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870386419851398) (lf 3522881) (lf 8781541974282720559126) (lf 963870386419851398)) (node (lf 106115288719541) (lf 963880277192015907) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 8265042157312772997160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 118760544624710) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 56628003266567) (lf 3195253) (lf 9076689888258703278118) (lf 56628003266567)) (node (lf 8523358271) (lf 116558836432926) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 9298059833138968330294) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 91262015340552) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 9445881521099734106302) (lf 140753058463752) (lf 1335443)) (node (lf 11142328850567594852390) (lf 16644333688) (lf 1153049061244076102) (lf 11142328850567594852390)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 137999849668622) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570224147) (lf 3440927) (lf 1044942872669356046) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 954857689941966892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 7896026205547059920926) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 137999850012710) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10551960982613777399822) (lf 3359055) (lf 972878685588095012) (lf 10551960982613777399822)) (node (lf 499739) (lf 1144026468625399884) (lf 499739) (lf 499739)) (node (lf 778333) (lf 7822203208151649861676) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 129752774836304) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8486285992611741450374) (lf 3219847) (lf 1153049059096592422) (lf 8486285992611741450374)) (node (lf 9371810785588483047582) (lf 136350717116456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348688) (lf 9150593972437638709312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264484920) (lf 738671705165299720) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13221798021) (lf 9482770506747171569856) (lf 90165322481676) (lf 13221798021)) (node (lf 12953428137) (lf 878300893853155356) (lf 1108019656671526992) (lf 12953428137)) (node (lf 5167996939) (lf 7895918118056491204636) (lf 5167996939) (lf 5167996939)) (node (lf 8121032807) (lf 118757658886164) (lf 8121032807) (lf 8121032807))) (node (node (lf 117108525670547) (lf 3457321) (lf 1071984262045827086) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 1144009973803499566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509764628) (lf 9298113863140357341214) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69826438324271) (lf 138001057972280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 352291) (lf 3359067) (lf 1071946878650286116) (lf 352291)) (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 9371954890327439704108) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 138005219836022) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11342766245) (lf 116561319460899) (lf 1062950674377605176) (lf 11342766245)) (node (lf 1597507) (lf 100067235512366) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 9372081019704308629600) (lf 827427) (lf 827427)) (node (lf 136905641238713) (lf 1044925280483049480) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 108862792450183) (lf 3482023) (lf 130849266335756) (lf 108862792450183)) (node (lf 31339638579237) (lf 783713201077731358) (lf 1153056760375722092) (lf 31339638579237)) (node (lf 1062970472097464516) (lf 7379562406379015110684) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117020816129196200) (lf 1130533258909286422) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 47830836371463) (lf 3506487) (lf 972878684514353172) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 900825483422752832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 7379508369780556333096) (lf 65426781003799) (lf 65426781003799)) (node (lf 1657385143260479568) (lf 1130512371275055172) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 125906229469349) (lf 3309923) (lf 828753596270444582) (lf 125906229469349)) (node (lf 8389107765) (lf 109961632350236) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 9298167915131978907694) (lf 6241755165) (lf 6241755165)) (node (lf 69826975031351) (lf 1108015261108060268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 90068884478223274941366282) (lf 11678277678) (lf 1153051259327840312) (lf 90068884478223274941366282)) (node (lf 125907840344261) (lf 138550545711156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 138001863180296) (lf 1925315) (lf 1925315)) (node (lf 1007723) (lf 1062950674377408520) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9335178535360133824700) (lf 127550328799240) (lf 77978150488493595035746308)) (node (lf 12684992677) (lf 13690830915) (lf 1153055658179723332) (lf 12684992677)) (node (lf 1035937878814244998) (lf 117661166649416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 138001863180300) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3162391) (lf 140748494503950) (lf 25840603750411)) (node (lf 103916265447589) (lf 918826688060915747) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 7895963155152276619294) (lf 6510223437) (lf 6510223437)) (node (lf 8389500973) (lf 1130534359360454692) (lf 8389500973) (lf 8389500973))) (node (node (lf 1302683) (lf 3293509) (lf 9076861016248450646038) (lf 1302683)) (node (lf 136901614297257) (lf 1135017070347386952) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622509769) (lf 7822338313941447966760) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306159669) (lf 1062958374113345606) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952352403462) (lf 3211639) (lf 1062940778772955174) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 138549069316126) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 9298122883533751631926) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968232630) (lf 81365202747400) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 872488965) (lf 141304359002361) (lf 1108019656671526920) (lf 872488965)) (node (lf 11745452199) (lf 16912449603) (lf 127557845188688) (lf 11745452199)) (node (lf 12101532530700077006856) (lf 123159664394326) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040927463) (lf 14496784398) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3178789) (lf 1044943972181000206) (lf 14161207443)) (node (lf 31339772796967) (lf 1116987276527599660) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 7379562407478526738462) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413527748780) (lf 1062940781927301158) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1302685) (lf 3293523) (lf 1153022670682914852) (lf 1302685)) (node (lf 516123) (lf 1117009266760155220) (lf 516123) (lf 516123)) (node (lf 761883) (lf 9150404810258172526636) (lf 761883) (lf 761883)) (node (lf 134706483601589) (lf 138005219033168) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31338833174565) (lf 3441021) (lf 7305793459875714990136) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 98967589650476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 9371909869724328706120) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554777) (lf 118757188075528) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 891803990382395404) (lf 1543577607)) (node (lf 105564794618024) (lf 918820090991370268) (lf 140753327816812) (lf 105564794618024)) (node (lf 44535388921925) (lf 9371657643955939688476) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032777) (lf 1130533258775068692) (lf 8121032777) (lf 8121032777))) (node (node (lf 117110136348821) (lf 3391789) (lf 140753461166094) (lf 117110136348821)) (node (lf 101717107859607) (lf 963869287243235380) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 9298167906335885885470) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773485231) (lf 1130531062167699512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1400995) (lf 3539291) (lf 1044953871812460580) (lf 1400995)) (node (lf 2056371) (lf 1144037459110920259) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 9371765740242601426990) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 1062977065811017832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 128105521160359) (lf 10940039198) (lf 140749837041720) (lf 128105521160359)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 942147) (lf 16844423176) (lf 942147) (lf 942147)) (node (lf 141303956054201) (lf 828753594659684360) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 9740205152082650513412) (lf 3211529) (lf 1108015258624950284) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 878307491057238046) (lf 64324987412501) (lf 64324987412501)) (node (lf 1062970472097464516) (lf 8265042150715703230492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 140754333909014) (lf 7315742763) (lf 7315742763))) (node (node (lf 10256777044238822162438) (lf 3277113) (lf 972886381095862292) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 963877535526600768) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 7084369471799921393704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 202317388120144) (lf 138003206406212) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 125906229436549) (lf 3309929) (lf 8781478932684030279718) (lf 125906229436549)) (node (lf 12953559221) (lf 123155772080156) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 9150404814656219037748) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 140754334613612) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745452171) (lf 12080144436) (lf 891820483728162884) (lf 11745452171)) (node (lf 125907840311429) (lf 112162400469046) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 16844980232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 891820483057057800) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 127557845188616) (lf 1335429)) (node (lf 1062952877763674276) (lf 14228676692) (lf 1071965570347958342) (lf 1062952877763674276)) (node (lf 44535120453701) (lf 139651399532616) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 129752774836236) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497671) (lf 3375389) (lf 1044926379994693646) (lf 2080497671)) (node (lf 134702591025317) (lf 1144006675268616232) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 7379472335485979164702) (lf 794705) (lf 794705)) (node (lf 139104127639757) (lf 140754334023716) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 33537050976269) (lf 3260743) (lf 747687703466000420) (lf 33537050976269)) (node (lf 864792845495992488) (lf 954875284275494988) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136904298930389) (lf 9298077839840896450600) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867061) (lf 1130538759688732742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127005875314855) (lf 3342711) (lf 1044953871946678310) (lf 127005875314855)) (node (lf 12953575583) (lf 98967321215016) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 8265042170506912530496) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 107756703039496) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409392645) (lf 141304358969537) (lf 5368823820) (lf 1409392645)) (node (lf 16040583343) (lf 17046683715) (lf 17181638736) (lf 16040583343)) (node (lf 128107668906181) (lf 136354475212896) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 138004682096654) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509587) (lf 3309861) (lf 129749620490254) (lf 46731190509587)) (node (lf 30239992635415) (lf 1144008871808360492) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 9150449838557864919070) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449960495) (lf 1130538757541249062) (lf 7449960495) (lf 7449960495))) (node (node (lf 1843359) (lf 3424597) (lf 972886382169604132) (lf 1843359)) (node (lf 94905178124558540946620442) (lf 1008923970718318659) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 7527172396562072010796) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 127557845606504) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57728185999399) (lf 3359103) (lf 972886383511781432) (lf 57728185999399)) (node (lf 1581247) (lf 112161729380396) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 9372062992111659581512) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303956299961) (lf 1098960780235292680) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 118760409694220) (lf 2617368583)) (node (lf 12282405043) (lf 1134992876326379548) (lf 140753998905462) (lf 12282405043)) (node (lf 44535388872717) (lf 9297915703657241051164) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 140754333892628) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087519248530) (lf 3457327) (lf 972867689397911572) (lf 954862087519248530)) (node (lf 135801968418967) (lf 1135006073083625524) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 7379472340983537303592) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131407344877742) (lf 1071957874639224888) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88253503491431971867082756) (lf 3440993) (lf 140751985213476) (lf 88253503491431971867082756)) (node (lf 9224227824150015983770) (lf 1144052856904466556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 9371810776238875213870) (lf 6510321749) (lf 6510321749)) (node (lf 66528440377399) (lf 1130537662458789992) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15637881001) (lf 11275624488) (lf 1098997068683182136) (lf 15637881001)) (node (lf 1728707) (lf 138550143057966) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 137998775795720) (lf 1990885) (lf 1990885)) (node (lf 9445854497302812229816) (lf 1044926379994693640) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2885787659) (lf 3326217) (lf 1044916484389896206) (lf 2885787659)) (node (lf 33538661720085) (lf 963857187447791646) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436399631) (lf 9298077833243826683932) (lf 5436399631) (lf 5436399631)) (node (lf 16040943819) (lf 1130504672546062372) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488007) (lf 3506491) (lf 9076861015148939018260) (lf 100615985488007)) (node (lf 35737953542185) (lf 1116999922857476160) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 8264961092519480180776) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896979) (lf 1130534361507938372) (lf 7986896979) (lf 7986896979))) (node (node (lf 8412526040113556504708) (lf 3375473) (lf 7305793449980110340134) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 92369580261406) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 9150485879449511854132) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672215) (lf 140754334629998) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1417261) (lf 12214362166) (lf 1153030369411907652) (lf 1417261)) (node (lf 8412670170696942895236) (lf 136351656640566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 138004279394312) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 1071964470836232200) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 90117) (lf 141304224719037) (lf 1044943972181000200) (lf 90117)) (node (lf 11068532865973856059428) (lf 13087801408) (lf 140750642348100) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 116561118134336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 138005084798984) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 3162383) (lf 882795691481792526) (lf 42333143932933)) (node (lf 93091568025198314593222676) (lf 1144001175226966046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6375923727) (lf 9150593952646429409308) (lf 6375923727) (lf 6375923727)) (node (lf 7315742797) (lf 118758262923300) (lf 7315742797) (lf 7315742797))) (node (node (lf 963857191810515078) (lf 3440961) (lf 1153012774138593302) (lf 963857191810515078)) (node (lf 11511308765289750364200) (lf 1144019866924638272) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002144061571222) (lf 7527172394363048755240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 140754334285892) (lf 16577880275) (lf 16577880275))) (node (node (lf 30239321546759) (lf 3359091) (lf 8707755006783841157158) (lf 30239321546759)) (node (lf 4362592311) (lf 105563719991326) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7379562420672666271798) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 939622408) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597575) (lf 141304358887647) (lf 1062977062656868360) (lf 1597575)) (node (lf 61027123585063) (lf 15033720928) (lf 8707908146763358076998) (lf 61027123585063)) (node (lf 57729259986953) (lf 138552156323916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 82471626653710) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3522845) (lf 1044936275599491086) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 878307491996762156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 9297942726354516951070) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 891803996086911014) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3391821) (lf 1153012775078117412) (lf 1302559)) (node (lf 1116998273120764072) (lf 1135019269370642508) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1117012018962530504) (lf 9298167911833444024360) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582389300) (lf 16846094416) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 127005875298439) (lf 3506553) (lf 140751985229862) (lf 127005875298439)) (node (lf 12819226783) (lf 116559507521576) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 9298113881832055013440) (lf 17114587295) (lf 17114587295)) (node (lf 1693419988264583272) (lf 130849265795080) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630814725) (lf 141303956119745) (lf 747687700647411724) (lf 4630814725)) (node (lf 1433773) (lf 774708756574732316) (lf 1108015258624950352) (lf 1433773)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1130504671472320532) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645083369476) (lf 3260711) (lf 130856380121102) (lf 10182981059645083369476)) (node (lf 93694038668630720082395158) (lf 900815587817930787) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 9298077834343338311710) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523735087) (lf 891813889544077368) (lf 8523735087) (lf 8523735087))) (node (node (lf 1335331) (lf 3424599) (lf 118758262308900) (lf 1335331)) (node (lf 2056381) (lf 1135024766928781398) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 8265105209906579554348) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 138004682965102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57728185999369) (lf 3506559) (lf 1153030368606601272) (lf 57728185999369)) (node (lf 17248559289) (lf 138550008840236) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 9372062994310682837068) (lf 843877) (lf 843877)) (node (lf 141303956283609) (lf 891802890870751240) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 140750776483852) (lf 11208417415)) (node (lf 16308920467) (lf 774708756708950046) (lf 1153052362329145452) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 9297933718055750565916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425576) (lf 138003206029334) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 30238650327059) (lf 3522869) (lf 972868788909555732) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 1135007172595253302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 8264925063722461151272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7449976913) (lf 140749837656120) (lf 7449976913) (lf 7449976913))) (node (node (lf 99517413531813) (lf 3162467) (lf 1153051257985663012) (lf 99517413531813)) (node (lf 8389140541) (lf 98966515908636) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 8265096203806836424750) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260759) (lf 1099008061853302892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7181017131) (lf 11543273516) (lf 1153049060304551992) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 101165472088072) (lf 1892547) (lf 1892547)) (node (lf 1024123) (lf 101160438923272) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548871) (lf 9445872513900345131196) (lf 1107994367903711240) (lf 548871)) (node (lf 11611234469) (lf 13423370312) (lf 9003074065242245660740) (lf 11611234469)) (node (lf 127008023044231) (lf 138551351017536) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 137998641561612) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3195157) (lf 1044925280483049486) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 864783498371137576) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 6715371534432717832222) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8389501029) (lf 1062939682415673380) (lf 8389501029) (lf 8389501029))) (node (node (lf 237595) (lf 3547567) (lf 1098960780235767830) (lf 237595)) (node (lf 101717107974313) (lf 963880277192015939) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 9150485872852442087464) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 138003206422598) (lf 2007157) (lf 2007157))) (node (node (lf 88858040197222780681601030) (lf 3277173) (lf 1153030367398641702) (lf 88858040197222780681601030)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 9371846809433940754486) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 108856348868616) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1108015258624950280) (lf 1597587)) (node (lf 11142328842320922066958) (lf 16643981379) (lf 9076861042636729712710) (lf 11142328842320922066958)) (node (lf 57729796874249) (lf 136353669906516) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 101165472088078) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3473695) (lf 1071964470836232206) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 963864884029186092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 8264961087021922041886) (lf 16309199059) (lf 16309199059)) (node (lf 1067481769849749676) (lf 138003206160422) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86441664369572064459407374) (lf 3408207) (lf 8560118002699601379364) (lf 86441664369572064459407374)) (node (lf 1007677) (lf 963886874261880899) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 8264925065921484406828) (lf 761939) (lf 761939)) (node (lf 136905641320629) (lf 138004547862608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486322021408760414342) (lf 3375485) (lf 9076861025044543668262) (lf 8486322021408760414342)) (node (lf 1581121) (lf 138549740404776) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 9298167925027583557696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 882786895388639240) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 107763146588293) (lf 1157564759124213952) (lf 1044925280483049484) (lf 107763146588293)) (node (lf 1417385) (lf 864780749122306076) (lf 1108013066178445416) (lf 1417385)) (node (lf 15772262603) (lf 8264852999531353325596) (lf 15772262603) (lf 15772262603)) (node (lf 7047274537) (lf 138003206012948) (lf 7047274537) (lf 7047274537))) (node (node (lf 117110136283283) (lf 3162411) (lf 140753058463758) (lf 117110136283283)) (node (lf 101717107957927) (lf 878307492533633076) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 9298122870339612098590) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960495) (lf 118759605100600) (lf 7449960495) (lf 7449960495))) (node (node (lf 417827) (lf 3391835) (lf 1098968476817162276) (lf 417827)) (node (lf 2056383) (lf 1135030262339436640) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 7379517380278345973806) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 17181638811) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 128104447402149) (lf 10940022812) (lf 1071957873766563896) (lf 128104447402149)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 942183) (lf 138004682096667) (lf 942183) (lf 942183)) (node (lf 136905641107641) (lf 1062939679260966920) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 17180524556) (lf 1188972292462395396)) (node (lf 64325255864371) (lf 819744752982736926) (lf 1153055660998295662) (lf 64325255864371)) (node (lf 120960038027460) (lf 7822284264148849655836) (lf 120960038027460) (lf 120960038027460)) (node (lf 1117020815994978472) (lf 1130534358420930582) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 47832447049751) (lf 3522871) (lf 7305793440084505690132) (lf 47832447049751)) (node (lf 1515577) (lf 918841539252813888) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 7527082322370501181480) (lf 65426780905495) (lf 65426780905495)) (node (lf 202317522370664) (lf 107762542051396) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 125905424130181) (lf 3342691) (lf 972878685722312742) (lf 125905424130181)) (node (lf 4094009373) (lf 112160655638556) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 9371954891426951331886) (lf 8389369885) (lf 8389369885)) (node (lf 113039213253971786519593046) (lf 1108015258960576620) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11745468587) (lf 11677491246) (lf 9076870042139403075640) (lf 11745468587)) (node (lf 112713432342661) (lf 139650057355316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 108862053597192) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 1071957873766367240) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 130849266335752) (lf 1106053)) (node (lf 15906218149) (lf 13691805772) (lf 118760544010310) (lf 15906218149)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 138001997414412) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3277079) (lf 882796790993436686) (lf 2080497675)) (node (lf 103916265447573) (lf 918826693899681832) (lf 103916265447573) (lf 103916265447573)) (node (lf 663629) (lf 8264898036627138740254) (lf 663629) (lf 663629)) (node (lf 7315497005) (lf 1130537657895387172) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 3342661) (lf 1153052356557783062) (lf 1269907)) (node (lf 136902151184565) (lf 1144024264971190339) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930391) (lf 7896125290236420390952) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329415221) (lf 1130533262130511942) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100617059377319) (lf 3252619) (lf 1071947978161913894) (lf 100617059377319)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 9371954895824997842998) (lf 1040479) (lf 1040479)) (node (lf 9150697582724241866934) (lf 90162369511432) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1409359877) (lf 141304359002337) (lf 90162369511436) (lf 1409359877)) (node (lf 16040452267) (lf 16913031292) (lf 130856380121168) (lf 16040452267)) (node (lf 119310502125765) (lf 136353804124246) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 127553751547918) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 140750776483854) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1135001675037114412) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 7822284265248361283614) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 1130533259983028262) (lf 1957999) (lf 1957999))) (node (node (lf 12953313437) (lf 3342675) (lf 882795692287361060) (lf 12953313437)) (node (lf 1007679) (lf 1135023665269669972) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 7379562415175108132908) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 17181139024) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 22542605918217) (lf 3473789) (lf 972885284000137272) (lf 22542605918217)) (node (lf 175926223028284) (lf 100067101294636) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556802128) (lf 9150593976835685220424) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554745) (lf 747680004065902600) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 118758396182540) (lf 2617319431)) (node (lf 1466419) (lf 918841536836894748) (lf 140753462034542) (lf 1466419)) (node (lf 44535388921869) (lf 6346436651858344083484) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032745) (lf 1130534358286712852) (lf 8121032745) (lf 8121032745))) (node (node (lf 117110136283269) (lf 3457325) (lf 7231862348601457147924) (lf 117110136283269)) (node (lf 135802102669479) (lf 963869282075697204) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 9371954882630858309662) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 1062950677531951160) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1466531) (lf 3318163) (lf 1071975469576732708) (lf 1466531)) (node (lf 1400987) (lf 1135043456478969976) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 7379562416274619760686) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 12416524453) (lf 10603749406) (lf 1044953873154637880) (lf 12416524453)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 10401988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136904835801273) (lf 891803990382395400) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1188989886728839174) (lf 3227913) (lf 140753461166092) (lf 1188989886728839174)) (node (lf 31339638464533) (lf 900806791725080606) (lf 31339638464533) (lf 31339638464533)) (node (lf 129757137707204) (lf 9298059818845317169180) (lf 129757137707204) (lf 129757137707204)) (node (lf 109412288176133265261412394) (lf 747687708499165220) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985488019) (lf 3309881) (lf 118757188567060) (lf 100615985488019)) (node (lf 35737953558569) (lf 1008911876090232867) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748119) (lf 7379517376979811090472) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 1130531062973005892) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113757855906) (lf 3342697) (lf 9002839861568947552294) (lf 8412526040113757855906)) (node (lf 16980123837) (lf 136349911810076) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 7379562419573154644020) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538391) (lf 1130537662861443182) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15772016811) (lf 13087703092) (lf 972886384317087812) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 116560447045686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 14496784392) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 107757508788232) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 130856380121096) (lf 1597573)) (node (lf 1433647) (lf 14362632278) (lf 140750776565830) (lf 1433647)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 138004547862540) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239495) (lf 3391773) (lf 1071947978161569806) (lf 3154239495)) (node (lf 134702591025301) (lf 810742501865848876) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 7895981169550786134046) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639725) (lf 828753601303609382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478020865789331144716) (lf 3293511) (lf 972868789983297572) (lf 10478020865789331144716)) (node (lf 9150449853405433594024) (lf 963882476215304259) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 136903762026697) (lf 9371864816135868874792) (lf 136903762026697) (lf 136903762026697)) (node (lf 66528306044981) (lf 140750777180230) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 127004935774343) (lf 3375481) (lf 1062968270456193062) (lf 127004935774343)) (node (lf 17114341567) (lf 100066832859176) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 9298059838636526469184) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 108856348885000) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 127550328258572) (lf 2483134469)) (node (lf 131403384971431) (lf 17047249022) (lf 1062977062656868432) (lf 131403384971431)) (node (lf 118760746303684) (lf 138553498501216) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 17181138958) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 3326245) (lf 130849266335758) (lf 29139004465157)) (node (lf 65424633258023) (lf 1144021519279570988) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 8265042151815214858270) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735143) (lf 140748629696550) (lf 8523735143) (lf 8523735143))) (node (node (lf 1581213) (lf 3473749) (lf 8560181053094384680996) (lf 1581213)) (node (lf 1564861) (lf 1117010366271782998) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9298059827641410191404) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 138004280311912) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 57727112241161) (lf 3383707) (lf 8560181064089500958776) (lf 57727112241161)) (node (lf 17248559295) (lf 116559775957036) (lf 17248559295) (lf 17248559295)) (node (lf 15101305049) (lf 9372081006510169096264) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456473) (lf 140747554865160) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4764852231) (lf 3260675) (lf 108857020432396) (lf 4764852231)) (node (lf 12148170899) (lf 1135014318951071772) (lf 9076861061328427384936) (lf 12148170899)) (node (lf 51132727140365) (lf 7379472334386467536924) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915945) (lf 1130494776001740822) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954862087049461892) (lf 3506479) (lf 1153011674492731412) (lf 954862087049461892)) (node (lf 105015642742935) (lf 1144013269854871604) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 8264916056523206393896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654017663150) (lf 1130534360702631992) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 88255274414894044227608610) (lf 3473761) (lf 8707908128071660404772) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 86871887822876) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 8265042160611307880494) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 1130538761970434152) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1044936279962468516) (lf 11274838056) (lf 1108004267937939512) (lf 1044936279962468516)) (node (lf 1613893) (lf 139649654702126) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 90170355646472) (lf 1876163) (lf 1876163)) (node (lf 9187586568371679461560) (lf 1062940778772611080) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 111062084173963) (lf 3178765) (lf 82468740972558) (lf 111062084173963)) (node (lf 64324987297813) (lf 1008895937332641822) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376005647) (lf 7896161312436369653788) (lf 6376005647) (lf 6376005647)) (node (lf 16040943787) (lf 891802896575283236) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532423) (lf 3522875) (lf 1153055654958497812) (lf 118208171532423)) (node (lf 66524816023605) (lf 1135012670153392192) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068487) (lf 9150404808059149271080) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896947) (lf 1130538759554515012) (lf 7986896947) (lf 7986896947))) (node (node (lf 1368103) (lf 3408241) (lf 972885282792177702) (lf 1368103)) (node (lf 12684992669) (lf 94568603549726) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9298059832039456702516) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672183) (lf 1130538762775740532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 24741897609229) (lf 13087719478) (lf 118760409792580) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 138550679928886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 129752774836232) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050138345532) (lf 1098986069003108360) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 1062958370958917640) (lf 155653)) (node (lf 11068532857727317475340) (lf 13422362659) (lf 1044953873959944260) (lf 11068532857727317475340)) (node (lf 127008023060679) (lf 117660629778496) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 138005219033096) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3211535) (lf 891802890870751246) (lf 42334217805837)) (node (lf 101716973740197) (lf 1144021518340046878) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449665551) (lf 9298167905236374257692) (lf 7449665551) (lf 7449665551)) (node (lf 7315742765) (lf 138003206144036) (lf 7315742765) (lf 7315742765))) (node (node (lf 963870386419851410) (lf 3473729) (lf 8781478923887937257494) (lf 963870386419851410)) (node (lf 11511308769138242404392) (lf 1144021520621748288) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 9076770979996205891734) (lf 7822320299542938452008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 108859906195526) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724199943) (lf 3391859) (lf 8781541983078813581350) (lf 30239724199943)) (node (lf 4362592303) (lf 109961766567966) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8265006136212335362102) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 81365202731016) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 141304358887615) (lf 1071984262045827080) (lf 1204363)) (node (lf 61026049777679) (lf 15033172035) (lf 8781695123058330501190) (lf 61026049777679)) (node (lf 57729796874309) (lf 139651667968076) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 137998775795726) (lf 7047274535) (lf 7047274535))) (node (node (lf 3422724115) (lf 3359007) (lf 1071957873766367246) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 900827139401121836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718215763) (lf 9371729702649489375262) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 1130512369261789222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10551816850382935736334) (lf 3457357) (lf 7305739405685070168100) (lf 10551816850382935736334)) (node (lf 516157) (lf 1144026466477916236) (lf 516157) (lf 516157)) (node (lf 1117015867454570696) (lf 9371954888128416448552) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434528969722038816768052) (lf 127553751547984) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6715398561535624495238) (lf 3539321) (lf 8707908129171172032550) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 117659019165736) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621446814) (lf 9298122889031309770816) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 13872496543863466164280) (lf 134148203331592) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074183301) (lf 1157564759124410592) (lf 882795691481792524) (lf 11074183301)) (node (lf 1433769) (lf 878296495806578716) (lf 140753326932048) (lf 1433769)) (node (lf 630859) (lf 6420178592157042720796) (lf 630859) (lf 630859)) (node (lf 9076870068535266164902) (lf 1130512368053829652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981059645553156100) (lf 3309863) (lf 17181638670) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 1135002771931029550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 9371864810638310735902) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 909359) (lf 1130512370469748792) (lf 909359) (lf 909359))) (node (node (lf 303139) (lf 3490135) (lf 1044925280483409956) (lf 303139)) (node (lf 1564851) (lf 1144031964036055126) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 9150593961442522431532) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 134154915373172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10920940896786378440740) (lf 3539327) (lf 118759604486200) (lf 10920940896786378440740)) (node (lf 17248559289) (lf 139649520484396) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 9298167936022699835476) (lf 942181) (lf 942181)) (node (lf 141303956283577) (lf 90165322481672) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 14496169996) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 878296495940796446) (lf 9076897092324469669996) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 9371720694350722990108) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 1130531059885998102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830836371475) (lf 3359031) (lf 7305739396888977145876) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 1144014371850010678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 9150368779262130241576) (lf 1761367) (lf 1761367)) (node (lf 7449944145) (lf 140749837393976) (lf 7449944145) (lf 7449944145))) (node (node (lf 125905692598437) (lf 3195235) (lf 1153052357497307172) (lf 125905692598437)) (node (lf 4094074925) (lf 100066027552796) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 9298113871936450363438) (lf 6241820701) (lf 6241820701)) (node (lf 69826975260727) (lf 1130537662727225452) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3154468875) (lf 13087637548) (lf 8781713129760258621496) (lf 3154468875)) (node (lf 97926681115943859833552900) (lf 123157382692916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 101163324604424) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 118759604289544) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 286739) (lf 9445872513900345000124) (lf 140750776483848) (lf 286739)) (node (lf 15906218155) (lf 13690830883) (lf 9076861041537218084932) (lf 15906218155)) (node (lf 1035945575462789314) (lf 139650862661696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 90170355646476) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121271134789642) (lf 3277077) (lf 1071946878649925646) (lf 9887797121271134789642)) (node (lf 134702322573477) (lf 900812295390167080) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407022094) (lf 7084306415907579953182) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315693613) (lf 1130533259848810532) (lf 7315693613) (lf 7315693613))) (node (node (lf 253979) (lf 3178821) (lf 140747555340310) (lf 253979)) (node (lf 136901614297269) (lf 963880284506996808) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441764553) (lf 9298059825442386935848) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727597867123) (lf 1044943975603830854) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811084653856798556166) (lf 3309941) (lf 118758396526630) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 8265060179407863906358) (lf 778327) (lf 778327)) (node (lf 9372063017957968363734) (lf 5368807432) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099197104318) (lf 140753326931976) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 16644595832) (lf 1153052359779008582) (lf 11142328850567594852366)) (node (lf 12101532530700077023300) (lf 138552693194836) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986798631) (lf 138001863180302) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 3490079) (lf 108857020432398) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1008900880973791267) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 9150404802561591132190) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930401964) (lf 1044926383417786406) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14966579351) (lf 3457359) (lf 8707691955289546227748) (lf 14966579351)) (node (lf 516147) (lf 1008922871206674499) (lf 516147) (lf 516147)) (node (lf 761931) (lf 7379508371979579588652) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 138004682096720) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8486322024707295297670) (lf 3391869) (lf 1153051258119880742) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 139649252048936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 8265105225299742343240) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303956300021) (lf 891794094777597960) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1105927) (lf 1157564758855778496) (lf 1062939679260966924) (lf 1105927)) (node (lf 1581229) (lf 878307490923020316) (lf 140753059381352) (lf 1581229)) (node (lf 13758980235) (lf 9150296715071022415900) (lf 13758980235) (lf 13758980235)) (node (lf 8121032805) (lf 1130531059751780372) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516339626117) (lf 3244331) (lf 1108015258624950286) (lf 99516339626117)) (node (lf 101717107957911) (lf 918841538447507508) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 9371909846634584522782) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735143) (lf 138003206307896) (lf 8523735143) (lf 8523735143))) (node (node (lf 1351843) (lf 3440987) (lf 1107975676206120996) (lf 1351843)) (node (lf 1466539) (lf 1135030259721961539) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 7527091332868290822190) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 17181638779) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416524455) (lf 10469531676) (lf 1098979471933440056) (lf 12416524455)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 843843) (lf 138005084799003) (lf 843843) (lf 843843)) (node (lf 141303956185305) (lf 1071946878649925640) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1188989884648439812) (lf 3547567) (lf 17181638668) (lf 1188989884648439812)) (node (lf 29140480991253) (lf 864780749256523806) (lf 29140480991253) (lf 29140480991253)) (node (lf 129756131049668) (lf 8265006121918684200988) (lf 129756131049668) (lf 129756131049668)) (node (lf 1925227) (lf 1130537656955863062) (lf 1925227) (lf 1925227))) (node (node (lf 10256632915856606773254) (lf 3178809) (lf 882786896194338836) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 954868679756505152) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 8264952085320225423400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 202317522370640) (lf 138001863278660) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 99517413499013) (lf 3178857) (lf 8560118003799113007142) (lf 99517413499013)) (node (lf 8389107757) (lf 116558702215196) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 7379517383576880857140) (lf 15101305045) (lf 15101305045)) (node (lf 113039213253971786519593014) (lf 1130538762238869612) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 11611234443) (lf 13087653934) (lf 1153052358839484472) (lf 11611234443)) (node (lf 125908377247941) (lf 105565330604086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 138001997414408) (lf 1990851) (lf 1990851)) (node (lf 2089211) (lf 1107986671322202120) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 134148203872264) (lf 1138821)) (node (lf 15906349229) (lf 14228414548) (lf 1044943972181082182) (lf 15906349229)) (node (lf 1035945575395639430) (lf 136352864600136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 16844980236) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154239499) (lf 3293463) (lf 891803990382395406) (lf 3154239499)) (node (lf 134702859493557) (lf 918841537642201128) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 9150341752166807830558) (lf 6510223433) (lf 6510223433)) (node (lf 68726792429645) (lf 1130538757407031332) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1269899) (lf 3162439) (lf 6789149506826970382372) (lf 1269899)) (node (lf 136901614280873) (lf 954875282128011340) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 8265060171711282511912) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867109) (lf 1130534361642156102) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 96218610196615) (lf 3277175) (lf 1098969576328790054) (lf 96218610196615)) (node (lf 8523341855) (lf 94569274638376) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 9298276005921082507318) (lf 778271) (lf 778271)) (node (lf 9372063017957162926262) (lf 91262015356936) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483101701) (lf 141304359002305) (lf 91262015356940) (lf 2483101701)) (node (lf 12819226791) (lf 17046683683) (lf 134154915053648) (lf 12819226791)) (node (lf 128106595147973) (lf 138552827412566) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 138004279394318) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3227941) (lf 14496169998) (lf 1220629)) (node (lf 65424767508519) (lf 1135014320024813612) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 7896071241543333707806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735147) (lf 1130534359494672422) (lf 8523735147) (lf 8523735147))) (node (node (lf 15100797085) (lf 3375445) (lf 9002893903664964468772) (lf 15100797085)) (node (lf 417835) (lf 1135023667417153620) (lf 417835) (lf 417835)) (node (lf 778267) (lf 8265006130714777223212) (lf 778267) (lf 778267)) (node (lf 139104933028053) (lf 17180876880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57727112241189) (lf 3506557) (lf 1153029269094957112) (lf 57727112241189)) (node (lf 175926223028280) (lf 105564659515436) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101321433) (lf 9298167929425630068808) (lf 15101321433) (lf 15101321433)) (node (lf 141303956300009) (lf 828744798566531080) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 1044926379994693644) (lf 4764803079)) (node (lf 3691421747) (lf 954870333855924252) (lf 1108019663248212084) (lf 3691421747)) (node (lf 59928551710733) (lf 7379454319987958022172) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047028777) (lf 1130537656821645332) (lf 7047028777) (lf 7047028777))) (node (node (lf 810733704834072708) (lf 3359023) (lf 7305649324896429572116) (lf 810733704834072708)) (node (lf 135802102669463) (lf 1008905283517022260) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 9298275992726942973982) (lf 121510330671253) (lf 121510330671253)) (node (lf 139654017663206) (lf 1130533261190987832) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1351717) (lf 3375457) (lf 1098997067341004836) (lf 1351717)) (node (lf 2056363) (lf 1144050655733727352) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 7896071250339426730030) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511283) (lf 1071984265065775208) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15637749925) (lf 13087522846) (lf 1062968271664152632) (lf 15637749925)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 16844439560) (lf 1892581) (lf 1892581)) (node (lf 9445854497302812360920) (lf 91264834125832) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1188989886728839172) (lf 3260681) (lf 738671705165299726) (lf 1188989886728839172)) (node (lf 64325255864357) (lf 918821190502998046) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747531) (lf 9371846795140289593372) (lf 7449747531) (lf 7449747531)) (node (lf 16040960235) (lf 1130494776941264932) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 3359035) (lf 140747421122580) (lf 118208171532435)) (node (lf 66524816023607) (lf 1008911880586788928) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 7527091329569755938856) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 1062957274601717828) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 3359083) (lf 9076626837863919976486) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 138548935098396) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 7527172400960118521908) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538359) (lf 1130538762373087342) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15771984011) (lf 12214255651) (lf 8560181070686570725444) (lf 15771984011)) (node (lf 7822338331541218279556) (lf 117659958689846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 16846094344) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 118760409694216) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 134154915053576) (lf 1138823)) (node (lf 25841409253391) (lf 14362001475) (lf 1044953874094161990) (lf 25841409253391)) (node (lf 40136939708425) (lf 117661435084876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 138004682096652) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3440925) (lf 1098969576328445966) (lf 3154370575)) (node (lf 103915996881045) (lf 878300894926897196) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 8264916051025648255006) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 828753599156125734) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164998020038606868) (lf 3342663) (lf 8560036937906308562980) (lf 10478164998020038606868)) (node (lf 1116998273120780468) (lf 1008918473160097859) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136904298930377) (lf 9298113868637915480104) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305913909) (lf 140750776918086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100617059360903) (lf 3424633) (lf 1071975469710950438) (lf 100617059360903)) (node (lf 12819292335) (lf 105564391079976) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 9371846814931498893376) (lf 15101321375) (lf 15101321375)) (node (lf 66528440393785) (lf 5368823816) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630618117) (lf 141304224751841) (lf 17179983884) (lf 4630618117)) (node (lf 1071961176664260774) (lf 711654507528044572) (lf 1071984262045827152) (lf 1071961176664260774)) (node (lf 127556839325892) (lf 139653010145376) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911015) (lf 17181925390) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509573) (lf 3162407) (lf 135247849717774) (lf 46731190509573)) (node (lf 65424633258007) (lf 819750800632234030) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995510293) (lf 9150485867354883948574) (lf 51132995510293) (lf 51132995510293)) (node (lf 909415) (lf 140754334040102) (lf 909415) (lf 909415))) (node (node (lf 1843357) (lf 3539285) (lf 8781541981979301953572) (lf 1843357)) (node (lf 1548467) (lf 1117010363385823299) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9371846803936382615596) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 129756868862060) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31338833158153) (lf 3408255) (lf 8707755016679445807160) (lf 31338833158153)) (node (lf 12953559225) (lf 117659287601196) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 8265096220299510841420) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 747687700647411720) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 1044943972181000204) (lf 2617434119)) (node (lf 16308936883) (lf 1144000075715338268) (lf 1153051262549065832) (lf 16308936883)) (node (lf 59928820162573) (lf 7895981168451274506268) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 1130504671606538262) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957683957892) (lf 3522863) (lf 6789149498030877360148) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 878307492667850806) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 7084333443002902364200) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654017630382) (lf 1130537659237564472) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 88255274378863047984037892) (lf 3490145) (lf 8781695104366632828964) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 92369446043676) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 9298059828740921819182) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 140754334580840) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1400875) (lf 13087604776) (lf 140751985377336) (lf 1400875)) (node (lf 55531042086981) (lf 100067638165556) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 137999715434504) (lf 1876131) (lf 1876131)) (node (lf 9445854497302006923448) (lf 1071947978161569800) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 24740957888523) (lf 3195149) (lf 1071939182068416526) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 1134993975838007326) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 8265096193911231774748) (lf 7449747471) (lf 7449747471)) (node (lf 9224444023324234301610) (lf 1130512369127571492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 3350935) (lf 738672807629848598) (lf 118209782210711)) (node (lf 66524279119913) (lf 1135012667535679552) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 7379562412976084877352) (lf 135804116066455) (lf 135804116066455)) (node (lf 111830139851395719213236274) (lf 140750642249755) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30239724216359) (lf 3457393) (lf 9002893904764476096550) (lf 30239724216359)) (node (lf 16980091053) (lf 95668115193886) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9371846808334429126708) (lf 14832738461) (lf 14832738461)) (node (lf 136905775440087) (lf 140754334679156) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 59926403964941) (lf 12885426211) (lf 1044942872669454404) (lf 59926403964941)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 138004547862536) (lf 7852630117) (lf 7852630117)) (node (lf 114852565098911132447113276) (lf 140750642249736) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 548869) (lf 141304224522429) (lf 1071965570347876360) (lf 548869)) (node (lf 11068532865973856059404) (lf 13423108168) (lf 140751985475652) (lf 11068532865973856059404)) (node (lf 118210990497927) (lf 123158187999296) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 17181138952) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 3244303) (lf 90165322481678) (lf 9887652997285959254020)) (node (lf 101716973740181) (lf 774711505823563816) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054918) (lf 9371954881531346681884) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792478797) (lf 1044925283906158628) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963870385950048390) (lf 3506497) (lf 1153022669743390742) (lf 963870385950048390)) (node (lf 11511308769138242388008) (lf 918844288233209928) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9076798002144061472918) (lf 7896107275837910876200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 138001997496390) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628540203047) (lf 3178869) (lf 9002902911963730853926) (lf 56628540203047)) (node (lf 4362592287) (lf 112160789856286) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 7896107283534492270646) (lf 794719) (lf 794719)) (node (lf 140204310323415) (lf 90162369495048) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 9445881521099734106334) (lf 1099005860212703240) (lf 1597579)) (node (lf 11142112669538808283150) (lf 15033983072) (lf 9003056051943247773766) (lf 11142112669538808283150)) (node (lf 44535120437257) (lf 117661971955796) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 90170355646478) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570207763) (lf 3408159) (lf 140749836845070) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 918841537910636588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102158438002440724053245970) (lf 7084369466302363254814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135037413930598604) (lf 91269867634726) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10551960982613777399830) (lf 3490125) (lf 828752496758816804) (lf 10551960982613777399830)) (node (lf 499755) (lf 1144026463994478659) (lf 499755) (lf 499755)) (node (lf 1117015867454554312) (lf 9372080988917983051816) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028083) (lf 138004279394384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8486322024707362447522) (lf 3187075) (lf 8781695105466144456742) (lf 8486322024707362447522)) (node (lf 17114325151) (lf 123156577386536) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9371909865326282195008) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583224) (lf 17179983880) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 13221666949) (lf 1157564759124410560) (lf 891802890870751244) (lf 13221666949)) (node (lf 1581231) (lf 878297595318222876) (lf 140753461166160) (lf 1581231)) (node (lf 7181279307) (lf 7822131141761518780444) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 137998642053140) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3326247) (lf 1062977062656868366) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1135014320159031342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 8265096195010743402526) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523735147) (lf 101165472284728) (lf 8523735147) (lf 8523735147))) (node (node (lf 319523) (lf 3539287) (lf 1062939679261327396) (lf 319523)) (node (lf 1564843) (lf 1144031961552699459) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 9298167914032467279916) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 138005085618292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10920940896786378424328) (lf 1335363) (lf 1044936275599687736) (lf 10920940896786378424328)) (node (lf 2105537) (lf 98967723868206) (lf 2105537) (lf 2105537)) (node (lf 827459) (lf 9371954912317672259668) (lf 827459) (lf 827459)) (node (lf 136905641238745) (lf 118758261948424) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 127550328799244) (lf 13356032135)) (node (lf 1482805) (lf 783715955963707422) (lf 1153055660864077932) (lf 1482805)) (node (lf 130306960629957) (lf 8264925057125391384604) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 1062934734277804054) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 30238650327047) (lf 3424567) (lf 828743700665794580) (lf 30238650327047)) (node (lf 9076653869361651826838) (lf 900825483422728227) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 9371729708147047514152) (lf 65426781003847) (lf 65426781003847)) (node (lf 7315726417) (lf 140754334187576) (lf 7315726417) (lf 7315726417))) (node (node (lf 99517145063557) (lf 3260771) (lf 7305739406784581795878) (lf 99517145063557)) (node (lf 4094074909) (lf 105563585773596) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 9371909855430677545006) (lf 8389369933) (lf 8389369933)) (node (lf 65428660084791) (lf 1108015258624950299) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7181033515) (lf 11677319203) (lf 9076861034940148318264) (lf 7181033515)) (node (lf 117111747322053) (lf 136351522422836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 138001057775624) (lf 1990891) (lf 1990891)) (node (lf 1007731) (lf 1044936275599491080) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 548883) (lf 9445872513899808129212) (lf 14496169992) (lf 548883)) (node (lf 130303739125925) (lf 13691543628) (lf 1153051260133146692) (lf 130303739125925)) (node (lf 963880284776317062) (lf 112163608428616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 137999849668620) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121271134789636) (lf 3326229) (lf 1098968476816801806) (lf 9887797121271134789636)) (node (lf 134702322573461) (lf 900827139132686376) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879004368910) (lf 7379454321087469649950) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8389501005) (lf 1071946881670430756) (lf 8389501005) (lf 8389501005))) (node (node (lf 1286299) (lf 3195205) (lf 140751985098774) (lf 1286299)) (node (lf 136902151184567) (lf 1135017065582231619) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 9371846801737359360040) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306159701) (lf 1130531063107223622) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 3342709) (lf 1044926379995037734) (lf 88859811120682653817520134)) (node (lf 8523341879) (lf 136350046027806) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 9371864823832450269238) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363702) (lf 127550328242184) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 140753461166088) (lf 1089541)) (node (lf 11142328850567594819598) (lf 16912769148) (lf 1153056757825585222) (lf 11142328850567594819598)) (node (lf 12101424440460528091144) (lf 139652204838996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912794663) (lf 16844980238) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3522847) (lf 118760543928334) (lf 12013723795)) (node (lf 1499191) (lf 1008900885470511148) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9297978755151535980574) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130531060959739942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 999903581552459926) (lf 3539279) (lf 8781478931584518651940) (lf 999903581552459926)) (node (lf 516139) (lf 1008922877850550356) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 9297969755648862617644) (lf 1007709) (lf 1007709)) (node (lf 139104664576181) (lf 138005084799056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1384489) (lf 3416479) (lf 1153052357631524902) (lf 1384489)) (node (lf 1441187619047702584) (lf 95669054717996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 9298122893429356281928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 81369229328392) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 1157563659344150720) (lf 1071946878649925644) (lf 1006706695)) (node (lf 1581225) (lf 900827138327379996) (lf 1108015265201700972) (lf 1581225)) (node (lf 1679437) (lf 9297870667660967264284) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 1062934734143586324) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670533) (lf 3375405) (lf 1108016358136594446) (lf 117108525670533)) (node (lf 105015777091751) (lf 954862087988478004) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 9150593953745941037086) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735087) (lf 1044936279022436408) (lf 8523735087) (lf 8523735087))) (node (node (lf 1368227) (lf 3490139) (lf 140748494864420) (lf 1368227)) (node (lf 1466523) (lf 1144037461594194016) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 8264961095818015064110) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 17181925592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15637749927) (lf 13087506460) (lf 1107986671322398776) (lf 15637749927)) (node (lf 614467) (lf 112161863598126) (lf 614467) (lf 614467)) (node (lf 843811) (lf 17181925403) (lf 843811) (lf 843811)) (node (lf 141303956185273) (lf 140748494503944) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740205152082650513412) (lf 3178761) (lf 1071984262045827084) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 864777994370547742) (lf 64324987412517) (lf 64324987412517)) (node (lf 129757137707210) (lf 9298023790048298139676) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449976939) (lf 1130538756467507222) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777031044682629126) (lf 3211577) (lf 891794095449096212) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 963875879145463872) (lf 31339772813353) (lf 31339772813353)) (node (lf 12617996332616565440534) (lf 9150395800859894513704) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 202317522337872) (lf 118760410406980) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 125906229502117) (lf 3211625) (lf 8707691956389057855526) (lf 125906229502117)) (node (lf 8389107741) (lf 117658213859356) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 7896026217641687826484) (lf 15101305037) (lf 15101305037)) (node (lf 113038991888536552793096246) (lf 140753327317100) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15772000427) (lf 12080930868) (lf 1153055657374416952) (lf 15772000427)) (node (lf 117111747289221) (lf 109963377180726) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 10402529288) (lf 1990819) (lf 1990819)) (node (lf 2056435) (lf 140749836845064) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 14093884496544902529086) (lf 17180524552) (lf 1204357)) (node (lf 130304812884133) (lf 14227767363) (lf 1062958370958999622) (lf 130304812884133)) (node (lf 1646665) (lf 138551887888456) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 138004279394316) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3326231) (lf 91264834125838) (lf 25840603750407)) (node (lf 101716973625493) (lf 1008898686447255592) (lf 101716973625493) (lf 101716973625493)) (node (lf 663625) (lf 9371702681051725103134) (lf 663625) (lf 663625)) (node (lf 68726792233005) (lf 140748495478820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1286173) (lf 3211591) (lf 7305658340891777351716) (lf 1286173)) (node (lf 136902151184553) (lf 954875276826345539) (lf 136902151184553) (lf 136902151184553)) (node (lf 123709622493385) (lf 9150503887250951602216) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727597867093) (lf 1130537660177088582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100616656707719) (lf 3309943) (lf 140748629082150) (lf 100616656707719)) (node (lf 12953575607) (lf 95668786282536) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 7527172407557188288576) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 101158827966472) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 141304358969569) (lf 108856348885004) (lf 4630585349)) (node (lf 16040452263) (lf 17046986878) (lf 135254426697808) (lf 16040452263)) (node (lf 128107668906183) (lf 139652339056726) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 129752774836238) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 3260709) (lf 127550328799246) (lf 29139004465171)) (node (lf 65424767508503) (lf 1144008874291871788) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 8265006123018195828766) (lf 1744981) (lf 1744981)) (node (lf 909419) (lf 1130537658029604902) (lf 909419) (lf 909419))) (node (node (lf 1581215) (lf 3391829) (lf 891802891542118436) (lf 1581215)) (node (lf 1007667) (lf 1144030862041055299) (lf 1007667) (lf 1007667)) (node (lf 104576584825608356753915930) (lf 9298023798844391161900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 17181925456) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31338833174537) (lf 3539325) (lf 891813886658396216) (lf 31338833174537)) (node (lf 175926223011896) (lf 109962706092076) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821471) (lf 9371954905720602493000) (lf 17248821471) (lf 17248821471)) (node (lf 141303956299993) (lf 891795194289242120) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 101160438923276) (lf 1543626759)) (node (lf 7717969971) (lf 1008892084880695324) (lf 140753864687732) (lf 7717969971)) (node (lf 59928820162629) (lf 8264898035527627112476) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 1130538756333289492) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 954848892909928580) (lf 3408175) (lf 738671708118220820) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1116991674574110772) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 9372080983420424912926) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144045712696983726) (lf 1071957876786708536) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29140078370853) (lf 3408225) (lf 1108004266595762212) (lf 29140078370853)) (node (lf 2056347) (lf 1144052854756982908) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 8265006131814288850990) (lf 1810525) (lf 1810525)) (node (lf 66528440377431) (lf 1130534363923857512) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 128105521160357) (lf 11274616867) (lf 1071975470918910008) (lf 128105521160357)) (node (lf 1663171) (lf 136351119769646) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 137998641561608) (lf 1925349) (lf 1925349)) (node (lf 9445854497302812360888) (lf 118758396182536) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1006739467) (lf 3293449) (lf 747678904554258446) (lf 1006739467)) (node (lf 64325255864341) (lf 918841536971112478) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 7822338307344378200092) (lf 7449747527) (lf 7449747527)) (node (lf 15906726091) (lf 828752501791981604) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 3391803) (lf 140751985082388) (lf 118209782145171)) (node (lf 66524279136297) (lf 1008911876090257472) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441649815) (lf 7896026211044618059816) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679251) (lf 1130533261996294212) (lf 7852679251) (lf 7852679251))) (node (node (lf 8412526037914533249156) (lf 3285391) (lf 1153022670817132582) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 139648446742556) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7896107282434980642868) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 140753461534830) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8633859947400709554314) (lf 12215148598) (lf 9076689904751377694788) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 123157516910646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 127553751547912) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 1044942872669356040) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 141304358953199) (lf 135254426697736) (lf 1204359)) (node (lf 61026049810471) (lf 14362894422) (lf 1071975471858434118) (lf 61026049810471)) (node (lf 57729796874311) (lf 123158993305676) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 138005084798988) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 3473693) (lf 140748628738062) (lf 9961448981879698046982)) (node (lf 134702859460773) (lf 819749701120606252) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 7379481342685233922078) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590605) (lf 1130504672680280102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606860) (lf 3457353) (lf 8707610890496253411364) (lf 10478164998020038606860)) (node (lf 1116994424628740264) (lf 1008918479804039244) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1008925627905638600) (lf 8265105207707556298792) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329300533) (lf 140754334302278) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 127005875364007) (lf 3449251) (lf 1098997067475222566) (lf 127005875364007)) (node (lf 12819292319) (lf 109962437656616) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 8265060184905422045248) (lf 17114587351) (lf 17114587351)) (node (lf 66528440295481) (lf 14495629320) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483200005) (lf 141304224751809) (lf 738671705165299724) (lf 2483200005)) (node (lf 11745468585) (lf 878288799225069596) (lf 1099005860212703312) (lf 11745468585)) (node (lf 127557845983430) (lf 138555109113976) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781959) (lf 1130485979774369812) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3211559) (lf 17180524558) (lf 46732801187861)) (node (lf 65425170161703) (lf 864786796906020910) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 9298059819944828796958) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449927727) (lf 1130511270958104632) (lf 7449927727) (lf 7449927727))) (node (node (lf 1843393) (lf 3359063) (lf 9002902910864219226148) (lf 1843393)) (node (lf 1548459) (lf 1135024764781297750) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 8265060173910305767468) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 138004548747372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57728185999397) (lf 3441023) (lf 8781541992974418231352) (lf 57728185999397)) (node (lf 1581245) (lf 123156845821996) (lf 1581245) (lf 1581245)) (node (lf 17248821465) (lf 9150539935839179931724) (lf 17248821465) (lf 17248821465)) (node (lf 136905775325369) (lf 828752495148040200) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1071965570347876364) (lf 4764917767)) (node (lf 12282388627) (lf 1144021518205829148) (lf 1153052362060709992) (lf 12282388627)) (node (lf 59928551661581) (lf 8264916049926136627228) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 1130511268676403222) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087519248516) (lf 3391797) (lf 7231871355800711905300) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 963870386754863158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 7379481348182792060968) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144045712696983726) (lf 1107986671658254392) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88255274414891845003001860) (lf 3514795) (lf 1153049058962374692) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 94568469331996) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 9371846805035894243374) (lf 6510321693) (lf 6510321693)) (node (lf 66528440279095) (lf 1071986464089030764) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 3154485291) (lf 11543085091) (lf 8707908139066776682552) (lf 3154485291)) (node (lf 46734412128261) (lf 105565196386356) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 91269867290632) (lf 1925351) (lf 1925351)) (node (lf 9445854496202495295672) (lf 140748628738056) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 42333143932939) (lf 3244301) (lf 747687700647411726) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 1135014319085289502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5033746447) (lf 9150539909450900865052) (lf 5033746447) (lf 5033746447)) (node (lf 1941613) (lf 90170356006948) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145159) (lf 3375425) (lf 972867689532129302) (lf 118209782145159)) (node (lf 66524816023593) (lf 1135014321366990912) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002144061571270) (lf 8265006128515753967656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 140750642962500) (lf 16577896691) (lf 16577896691))) (node (node (lf 25841275035655) (lf 3482023) (lf 891803991053746214) (lf 25841275035655)) (node (lf 16980091037) (lf 98966650126366) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 9150593965840568942644) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440055) (lf 140753998405750) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 59926403915789) (lf 12886237248) (lf 1062957271447371844) (lf 59926403915789)) (node (lf 5839069255) (lf 109964048269376) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 130852286480392) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719085) (lf 108857020432392) (lf 141304224719085) (lf 141304224719085)))))))
set_option maxRecDepth 524288 in
private def p38896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa6156833d05514fde08687e50b120e5440c9279024d4bae03392eaa7eb13d42064d2f86c60d741af8d2e821314fc29c83a110550416084801f02094fce3bd934a8ea30be43a853f1870e162c9b8475197ce0bfc5ef474b81560352358c7510bb21d2a356c6b10bae1ab29f7c343067620cc41653ed8ade11ca9f5c9b311a725fc46953e98c46195a9f3c1df04594f9630d8178a7c713342aa53e18dfe1d229efc6170e914f761ce82dea7b702ac08153d3a38e472c37091c891a34f4c46853d98c264b429ebc0ab01b54f5606882a68f2b1fb43f588488f231e442f08794a7430ce49d089aaa7a726bc4de53d18c8206b247dc339121623ea473c99f11cd4f3e31c881f0f1d4f363c7878d05ba14029e5c4ab0e1126264d48988a79305440f6802ca78f0ad40c753c5804217c211cc239104a1b5a92ad2550f42476a9e1c3cd00c2100a45bc8b7131725dc4c553c184b20d628e9c79d23a54efe02380d6a77b053c31e85f0a7774a3c43753b9816213cc25a53b780de22ce45993b5935221c29d9d28f12d94ec648a89a710dd4ebe215841f1bd94eb626089b11273267c49c52838fc64a0a381c5f10fde1c0c2aa53ab879a051c45e8915031e1d8420153a9828a00ec2fd8160a74f10e433053a58c62198a9d1c33911fe4e864dd88f4a73f051496e8160a73b145c427539b89322e9a4d6c385075d21964d6886512ae16b24cec9b10f4e219e433899ca7330d8c3fb539787960f829cac8b12727269c48a53918a82154c235538f856a33ca0aec14502b91fde3f187f6a71b1f8c1b487f6a7170f2c2fc842507c122d643f88b4a71308341ac538784e617ec01f815ea70b0c0c45e89a711d94e0e3a1880ca70302ac06b537f8b460e9c4165371a6e216b29bec57507ce11aa9bdc7ed0b3e1e2c4155379821a0e4404e8128a6730e1499c53778e7e1cb42f8537586da1a5c3fd53738b5e4dc61d9936f92ba257c483536d8fd615dc39a8810a6d7159c3479282a6d30e6c416536789e24d9696f88a8901f15ec407536389321b0492340df8fd6203440786ff0c2217c206cc0d9002e037a9b0c04707e94d7e43888578022215c42a535780ca4d5a9aec7ed0ee220ac2a18708a6b716bc40d9359a4ee25529abc3d509fa18fc20a5355874a20ba9a9c60d07e54d460a782d103a206aa9a7c5fb02b94d360a781cd05a206aa9a5c3a110514d2627a8412a68f053c31b81cf03514d163b785c50cad4d0e3058662a68315d4237533f8e7a1f6a99ec25905c14cee02380daa6730d8c1d95337a38a48c43cf9236a66b4c8447753338156041a998c35f24e920be3f6882e91e325dc478532f87a60534024802ca65b12a42aa532b8c26119c1f95329886a4c724c6c9a91115217e42f898ca64f4c844b753258c3601241fb532392a62442990c9a911654c7e133831ca63b18d498848bb808a0a8406d486390c622ea98dc863111d4c660e781aa80f7045403d5317846a08c41ac531587aa103a988c3d508214c261ea9310914b4c24452448989124a2643488aa8feb1f8c3fa492da51224b2989c7ed035a18f4320882ea623190c208530f8c8206aa986c0af02014c2e0558100925324a4984c9bb12a94c1e06780c900594c162f38748a60715d426d424184822f12980c3d508294bfe97185aea5fb0f543218414a5f7053c32181aca5f31acc37652f78cfe1bb297ac4a909c121fe4c9887ea5e726ec494488d92ee2232471c56f08d521b643688e2a5e315c41bc92ef8fd6203a976c9a9121d4bae32181aaa5d3255449fc9bb127d4b9e44d895690d321a449652e5935e2342971d28112ad4b8649f89bb135525164af8944a5bf219c4a148e9928a257c47452dd9222254c45c52db8af611c296cc8e1133e2272414c7ed10514b5e48789a912dd4b561c483931aa54b4e38c83690ff14b4633a86a8a59f25e437652cd91c2267c4d8466b8baa1e3a334c6690baa19aa965c5e10bce1b52964c5d50bae1b52963c86b136926e631c878e92f326e44dd8978a58b4a9434889b325871bb44bec86912f94a961b592a4a58349dc4d552b586ce4ad295fc2e9069a08f295ec15102a60d6295dc7e50b260e2436092bb076149d63f29274a577228440d52758d8249d295cc7eb06fa1a9440852b78ca61bba94ac7e325294ad63f1856b0e321fe2959c383252d4ac6480889b935e226a465d29b075d214e42988cb03d134ee1b1835f1a754abe48088df935e237a956c3d707b21552955c4a309894aa625184f092f725ec37852a7816a1c2c26e52a58ad61a443fd52a384b24a82639c36306c231ca950c1eb06ea0d6294fc10b0ad6047294ec7e305f61c641d787f725374a04480529985f62f8294bc255058d4a562b587f8a527185c1fc529191624a3e4d388bc8dbb228419246db8db6177c36e528d938a4a2e1d7890990da242246ec86d11b9258e42989630ba54a264bf89c0a50f08b44e088d992fe236246ac9bb11a94a1625484dca5071bb43fd897b92f64a064d789aca4f71f9493d527f91fe49f64dd88a4a4f7165408686c1072a206c0949279938622b64af88aca4ef26ec4dc52758712164c40d9273876622864dc89bb11fd21ae43588a0876f12641dac5870b5d0c961db8325076949c6085855f06c20472937c10d0b160e1c093526d8d8a1bba2d9c44b08d116c62d985290b61) (ReplayFast.packedGroup 6 0x515636291488d97015436585f30b8e170ca2c806f10e221e443b886f135223f44a989a710aa2474462889108061394a2f911928aa1bfca30545fa8b217cca2f9461a296180c9d39132a8bf17cc2e485c70dfe1e4c15782dd21fa518405190d709a6517a365d1470bfe44cc1e986cb0c6a5192365d137228e17fc89985fd2296171c2e1914300aa516421c84cf00de21e447e891d080613942914005a28a00143655435886a1992002d47b000a18240d794350c6a198aa42c8fd133150d60029485226e521c2ef8637223250d48a15489844a421aa1ac1af036e449ca1a8669087244cca2c8147229a18ac02a83cd0c123a0473f82af2912086c1ce8191117e231c4d488fd121e24741f09411089e43f435582cd042a4e22a44d489229d52364d489650ba5522e4a98996a9133a0473f83c304a20c8c10a820d04b20d641d085bf10994e763ff939d0e8d521e30481af0cc5521630481af28d718cc3314911829e06aa42fc85f122100160029142a85721c40365351a76a01b2002d42b226e0014a359484800b44dc8a381af290e449c002911926a218c431991490cde450c8a691490c5e051c02a83cd28b201b4438887910ee26a447e895312ca247446285d308061d9c3628190a6a306bc8a1914728b2001488c862f00aa0f34036887110f221dc43789a911fa254c4d38965121e215448e88c51122100ca1a8147055e064410d935121fa0b548a686630bae182c36c914b22921bd433785d2a6a31394a3080a321ae519c2918439289e44ca002c055079a053c31b9351035643f415782d3229a504427589151232269c4bb886f112601b400280f0a90f44dca35c1b728d64462365d14529021b2aa42d46f224d520e33a9148a78f051c02980758c5a4f1a039c6750d550006039800100e95206a159142a8ff10d4330547385a606aaa2fd473229d4c661e5803707c51b2e8a2913726324464365945f228551d633a86d8a8bf0154a2c87bb0fa601bc8a6912710ee0ad44a988c527551b2e89b94130c5e051c02a83cd00de21c443c8877135223f44a98965123a231420193ab031a086ca3a914d0ece174c33686cb28bd51d63178147031a086c1e69474a6334514a3d9318a8fb13ac5d2547ba8d2450a98cd145263251e631b860928a1515e1e99456a8ef076433154758c6651542f386f30ba61b2c36c9148a8e71bfca2dc7ff0e8d4c668a2945b2631512e316944b229951c60a3818f031618a410d9149103e1b6aa37c7cf229d516ea2d9146a8db07cc1ac545b8c6a0f54a2d913328cb10d4208545b806e516c03a93b5a76a243aa2dc3cb006e513e1f0845f209150ae31a83d5086e104298cd147228a44dc1e6805522865164037887910ee23f44a9891d118a4c6415793ab223250ac89382d305a24534a0890fca857451402a945900de21dc4a988c526320abc9d591190c6e516c3cc887911fa24741e6944f21fa50448a6942b0c4e45248a7881f0db6064c9648662a85701548a2945900de21e447e891d079a516c3cc88711352243c20184e52856148429284b708725192a35d3472847508c8a45457808e515aa27c05528b201bc43b8953118a4c6415793ab2232516c3cc944f229a1e748a5860b0c6e51460e78662a757051c317818ea633516c3cc805528b201bc43c88fd123a0f349d590fd2822453498c9450a75721c44d4896510de269c9d554638c6e4d42a28d45122314eaea31914d0c564eac98c9118a8c71e641e68633289e13e488c87910f26051c31786f30ba619bca0f9148a8b7516c88c946328d31f348a75467896e1344a32c3e32265518e0e78ba8a8c303b40088093210d4c6631b814f2631513e31b814f289d516e02a945900de516ca305459805e00dc0199458a8c345343178147079a21c443c8877135223f44a98965123a2314201818f031a1d9c10d85d30cda19bca2fd14928bb18c436c545b8c5e051c02a87bb00e621dca288953055e23140c75459a1ae44cc26883d30c1a515e21c83f8a8a7051c159818f28a622f2a28c63328a151561e681470c5e063c20182af09ca1e4aa28c62f028e0f34438887910ee26a447e895312ca24744628403031a139410d94510f25514e4d3886f00e551462f386f30db2174c3379148a89f0b7498c5347846e4d1aa26c2370351512e3da914ea893099c1815447814603b2a22c5bf0a49510e15987a104ee4e1446054418026008ca1fc617287b133c1fc543b83b62e7aa1cd42b0a4150de009801f09a60a6c06d543587820c82a19c953118950c63e8914ea85716fc8a753cf8c72207ca1593cea85f17d432b542d8c721e5ca15c5e70dbd50a632b9427a72625b2a12c7ff0d52179c3a35423890a421aa10c2770185507e40f914e8a0f18840e1876f06061bcc133874c8a0b14142a18506a613019c984541d8952140aa0dc6ff0c2e17c2949c3d32525506602880f1000a01c2a0bc2c11181505620b84330cae17e48995413806a00c482454118c5613ac201540fa7d20154a06c97100e20b9e4a9887685cb0b941a282e6a817182c3e38666a7ff182c3e48666a70f05149c348c1828e4ffa443c09f1182264c443540989ee104aa03c01700260402a02c0130205500e0a381b7031a50069dd8070a7ff189402e818ea7fb1bfc3d98792a7f70f5420653f9828e028c159818f01e2230c156c9771125)) (q (ReplayFast.packedGroup 6 0x5354a3e914ca9ab449c7e294d511fa21e400054d58c8200143118973298e421c242914929a650bca3a9146a9a700143cc87a12296453c37f94d1903e1e320d6cfc500aa001431183cd035a13942018915134e21bca6554cf800a188c1e68fc500aa4ec69d88402a893269c4378000835b001432381db224e3f14a2481ad299b23f443c94cb80aa504c038545ba98e4f420d6c063029e001431189731332531c9e8914d0f3e520c9f4942f229617142f985f9228e44cc26794cb035a17848a787c328b5532e15781990eda51d4a64c6c122914f46031814f05ba4f42a24cfc528920002a63c2372845531600287990f421e4c37f914aa8933f1489390fd000a191c0ed8055079a21e443b88fd12a624744b988f32822453432094c527d217cc2fb85f9229644cc3d886ff099e1e4c3a682af28915316002864703b63f1402a83cd21fa21e447e891d2822453432091270f321e848a5914f0dfe1e3440f9422a98718940a3818f118e23f49a2c97313324d12a60c8fd10f2225ca0c548f829e523aa5fc03300e1105631f83d5082952f60328412a9770f540028b9f085244cc268804707f2175420654b980ca103aa5bc00500ce510488c9443229552a602994a9029e446220ac067082952d627685371287250c4cf894ca96300143cd914b229e0a6c1e28322a95f10cc98854a980a6014488c90fd291f0b44975548589a616fc2905439899e50e2a41c5f70f364fa2a37d46f21ad51ce3209472a8df1344a1c544b8cea207c36a52fd80ce4bf28a2c7ff0d4d0016a25914528de0012a38d3bb00d500168a28005082e51c4334547b80ca523aa38d14503b2512a208c3d50821519e1ea806509fa104a9fcc05d27f151662ba84dca8974514a3d944a8823105c208544ba8b24464893944b228a519c03290fd056651c4305914b29064534172879d17f1520e00291452286512c31a83d5082e4fd2a38d44b228a18d400284170cc151a60db80530c5a1e74a425467a896001420b931d228951668a2944b0c6a0f54002841700ce10429adc58926b5515e13b879d2709512e8a1944b28d24512a27c603097e1c929c2c1b7056a4e1403a4883934e220aa25cfc5226e001420b9145083a44cc30690870cc218c42e75421899e148a47ac60d11e9502e463872511fa263a47ac4d128ad223e4dd88f50671065615b84cf032a452c44786f50f3a23f44cc876e832b12dc26884cf21ae452c0519420800b45140028195281651bca059143086e5242a05c06722323f1403290fd009a008c893940b28960acc0db81470c6a063c45e88c3134e25dc437889300e2506401b84e5226610d4206540ba232449c0db90fd05662244316914d269244cc01b807110ee254c4629471229d4d2631a9348912306dca294195a28a00140ca946f228a224400254018bbe198a824c375055522468438fc5032a01344489142940b504c0364891a26e51640369459079a21c44d4890f090a452431881d90cc617cc30686092266513c8a348558dfe1e32077c033014603bc0364195a26e3f140ca91428b9f12148a44195a24e0134a2c819500c6446484381b70b9e1eec8a6940100e9173ea2c862f036e0f34a0180710436089443c8877229223f44a98631123a23142018075275613948a682af0db2179c3c94195a8b2449c1e6804d21fa52bc88c81950f321eec3e3914d229618ac27582b728221bd4a454195a10e43f40268013003e0654a2c83cd00da21c44d4890f10fa12148a485cf01ae045c8248077010e02240fc844f10aa10e4899845f228e18240394855827a149a2e7d45f28cd0656a2c804d00da435c05190870c6e449c1e6804d0042008c438887910de26a447e89a7121e2154445891d112250448a68195087244cc07784e5296212dc1f180c304ee17cc2ff914b228e1bfc24294830be103be43789a7112221e447e891d10e226a442a83cd080603bc2e780930021065686b80a3210e18dc0268a0529520044a0586ff032e06543c98bcd09ca024407754b38bce1b62a58d0d72962452c30184bf07c552c630586ff0e9a1d1c3c9825906f20a8aa57c1b700e24eeca56c2b3275500160028fc4a957053c975548580ea1bd43b79485118d138e3c082e489bf137c29d84e2a953435c893914b055209dc5f054a78f021412a52c3d307f1528e2eb86d8a943152c2a284fea93f269c44845c98b92170ca4ec2b3031d522e48d948b0edd517e26884d328be44caa4dc29b09a61d32a4cc2d50641525e149828706b101d60a38074a92b13943c8549384ce0a4c14a90d7229612fc05180c2a9230764334548f8c6a0f5421b9408a90f178c2f2802ca9030f341609411275650cea19891aa8ff01540385477921e26a44388070a6931834a3f46cb87aa18cc21b9348800b4514002947b0d9651dc88c81af2902521c2f09143035e06dc89394810cd217cc21c91330c06452c8a7939d87864e72a40d1470bfe44cc8a184390cd151de36581af0be6519631b8662a8bf180c8a546cb8d96450a9d8d3b100011b2ea3486caa8a31dc42f846cba90217242e1913700aa1b2c31b8631223245248a1945900de21dc4a988c50d8a0632365d1370d96450c8a680550be65164037887712a62314a28911927560ad4a2f54518be65142a30c7ff0e924e74180c26707560c02365d1370d96450aa2fd477224d) (q (ReplayFast.packedGroup 6 0x70c89381af210e03bc8a682d30c82069c11b85ce81df00147e29087084613ac077440d800a3f140ca81bb2232053c0e19127035e3a0473f87bf27610fe648a89a710de01b20d6c14f28e506567e28005035a105c2148423226644dc8a183d3032a01340298051223243f43219408832b3f1400281ad085244cc1e99143084644dc20b8195081e134402383f90bba17543098617228e452c20684e509ea13dc8a690fd0c4225943cd86f50ede26544bb88c31182446437081cd00ce51348a4440f832a3f1400281ad2286108c89b8417081e13dc8a787d12889103e7e290d70066065400281ad2286108c89b841721fa028c20784e509ea45344b280f1112625dc46188c126124462207c0051f8a06b48a18423226e10a4899841711e645342078067223251c4a0b440f800a3f140d68423226e105c214913307a6103a479c3d30a0f18fc9fa41959f8a00140d6842922660f4c8a18423226e105c0ca84d1008e0fe42ea850721fa13dca5e45079f8a00140d6842922660f4c8a1819509a2105c02383f90c2e452c2ea8423226e449c28384e509ea453415b94692232225e03393108a0f3f1400281ad085244cc1e99143032a134420b804707f2175421191370c8e104c03381db297506560d684171f8a00142149133084644dc8a183d3032a13dca5c4195a24e3f1486b8033035a105c00284292266108c89b914312e643f405192eb09ca13d48a68621056e06540788897112a23f44a9899911e61dbc37a914b0c2e453c3e18506a5d706b420b80051f8a108c89b912721ae10a4899914321fa52dc1e98647082618fc321914d05ca076c15b8b9aa28b255c49bc9af126d25ce1e980050f421e7c8a5914d288213d431f8412917b00dc03841ad835a450a43bc1cd291d187e95883ac8b8b512445e441592e2254c43b800085ab13549f141ad9f8a00140d682d509ca13d427b914d21fa1714893861f082a259615782c122320734a55461f800a3f1416a84e5035a13d48a684f721fa17148938e811cfe1e643cd914f2296187c88c9417058222f446189a712ee21bc44994188c3f0f0c0a780670c86073497581a905964c5c14a83228b8b1e7c15b8415a98218849a242d5835a3f1420a82d500a652a40e6911885ab10540d68fc5000a187c87e8965228a0b548a686210b8a01940029333055e0b4488c8147031e231c47e89730cae50542fb945f22961f2c291514592ca3f14002879905aa45343cd914f229652142e242d592ca06b430f90fd00ca10547e282d5266617124b2c1ad0c3e43f4032841507aa3f14002887110f221dc9e889a911fa254c88c8965121e25cc46281470c4a063c1579333020e435c00b8033284a45348a28657282a17cc2fb85f9229650f4899514587aa00143ac879b229e452c8a29133086650fa8a2c005079617e41f085d3089e19b434191470c224512a12c0652666435c002863f28ce4ff4219914b226617dc25f942387960f8aa10c7cb2841187e30f8415000a21dc4a988c527a244640a38625282e0634460914d055e1efca3e53d190f223f44b988711352243c20a81ad07aa3f140028e811cfe053c0338643039a104c97581a908660b4c1658237262e44cc8a69149079617e401b83e30c4212dca0a86e10f321e6c8a3914f2296184410a9424882b449c20a861f80023f1220acfc5082a013c8434415835a0f54002887910ee23f44a98973118a1054032861f229a18843cf8075282a446432184128c3f001431f94672846505430f862522924f4488c5423800a5314a6982af05ba452488c861f273b051c0c7441590ee254c462887911fa25cc0d683d5000a43f49ce941f2232019c3218415082645343109414a83f051c312949c882b10540d6539d90ee254c47988c507aa00143cc87a10f3e452c8a6914f0c7e1bfca6294d3055e4524460911900ce104c37091470c2251822e2d4bf21ad06b689b81ad09ca533a0d6d137035a516a2cec37906b106b62e29119028e514c89b81ad284643f4a0f914d1f8a015400286230c8e3a0443c887711fa254c4b988c529064fa4a17818f031a452c2f985f9228e0abc10d86c50f9650e489981052292167426786db28ea148c1d385e1273a20aa2e2d453226e06b4a1190fd283e45347e281cd00c61712a29d41f229a001432387990f36453c8a585bf2873149429084cf0879508ea0f914d226e06b47e28055079a00143239481282213ac88c891b039a254c6838971087a520c8a587cb2871507e89b81ad0f7e514c16a8791283e508a9e8c23727a1514e89b81ad28a6446487e9489035a1efc7e2805500e200dc019946f226552260a381ad0f7e3f1402a80050c4621dc4a988c511820634157947d8f22507ca449148a8a71efc7408e7f029e07349d8c2d30c821e4c0d38705262e0ef419041ad9f8a01540029127035a44649d890fd28a613e4272914d0f3e0ad4a615453835a44648938fc500aa516c43b945312a645344628074a8b7532c7e25453828e0014311887910ee23f44a98973118a063c0c682af0436514ca1791470d8a4524a2ac63928e9514ea62863928a94ec67e28055000a188ca2941ad800a188c1e68fc500aa06b427293b0835b06b48938fc5000a51f487e806328b645343cf85c5a99a053c002862312e62664a6393e9035206942e2863d055e53243b6547d835a) (ReplayFast.packedGroup 6 0x521622c924287ef10d41fb54838f9e49a2a40c643035151f60bb8175052251ce1058358a8df2144a34c87b0115519e1598b9aa8c711645d0546180ba0acc9ce545f8c3205daa2dc0430836057c99393e8a8af09641ce82e2a8a714e4281544d8baa4c42a24c60f02e9511699a8306a88718c4330543f8c0e057496e9422a87b24440d48177112605d2a1cc61b02ed50de30d8174a64b057c8b044738c4a06ec0c6446d88da14f42395157903e4c9287fd15721fd50ce13380d8a8631c9c2f8542582460502a0fc5ad11ee255aa0dc2590545505626b82a4a82309848a4540f83e617c2a04c4d707f54f2e22793caa807048c9fac5a702814fbe96493a4a7cb18c49f1c6090cc54f4622b938aa79b0e841ac52cba5961e5a9e5c4b707f54ee631d93008b9f01742e753b18dfe1eb425e40b3819602ca9d5c5f70f42195a9a2c03d26894e9e3019422a70f1344a5253858f9a19a28abc4eb22ad215631987af10a94e0e2ba84db26ff152c235537b89ae4a4a9bcc5a3025d4dd6226807aa6d739ec73e8554a57f0e7495f536988b24e5a9b0c7c709c14d4e93e8126a69f18ec209534da86645329a2c45927154cae32f87bb0f8e1c242f85325a59612f2989c479261f11dc84652fba272107c8a852eb846e18f40d4488d911a0042969c7b50e114b163218412a57318d420952b38122215a952c55f0b594a8e32093cc835707340d551d380a6500a4ddc423281d26be3f1936a93531f8c96242878c4a0a1a4d3c0532709267e0a79312932b0ad4a34499380a6515a2e4c05d0b9126161e9941a93071f2ca4d497f80c252024bbc3cd282125d603094ac8ea30eac3a8496b8f36474a4b4c145269d259e3f1937492bf1fac9c1495d8c1a4e9a08ec10b0239049608681248253043409447fd8fc61ff20adc14502b505860a2816082b305140ac415f828a057a08fc10b023d046e085811a87cb0f2c1f2495385da4aca095c10d0255049e08681268323051c0c8418b828e062a201c3cd080506360a3818c902f1f9440b481d8fca207240cc7e5103120563f2881492a31f8c952490b8fc64b4a3fcc7e30ff11fee3f187fa90371f9440d48eb921623aa457c90b115d228e48588a291f3257c47c492792be257247ec95f124d218647e886090f323f443c48cd92a6233242ec95310b9246e4a9891a912b254c44a488192a62202492c97f1249247e4bf891e919325fc46448e1933e23824a6c9af129923de4d788f690b726bc42d4923935e248a37ec9bb0df919ce4dd8672926326ec49848e5937623924a7c977132907a64c981e890fb26a443e4851934e214237ec9830df925364c286fc8ce725d433945d392d6174a4a5c9690ba525264b385d28a6f254429b4933929a14da498c9490a6d23e64a7853691ef252c29b44a79266129a466c931094d0ce647c833890b723dc19c41e9919a07a2008c85b0021216642c801090a32144008485d90ba0042430c86100214a562f386a8a29f18ec9fd514d80c24eaa8a5c14d27c945263f793caa28f0f649dc51438b364fba407c7eb101d44de2ca9378a26706fc9c3512787a64d8288cc7ed26d143f61e9932aa1af0f4c9a9508780c64d32059c11301651c263f7870883ef05440fb48278fda209a415c7ed105520b63f6882c8353053c0d441a7829e069a090c10f024105e60a6817882ef05340bb4173829a05ca0bac14d02e906960a781a487eb0f4c1fa43fb87a60fea33ec7f10cf920363f5880c90171fac40548098fd62022209c3d5082509960a98264896b0f6425a412f822204ba408c7eb10213f161b7929487ef0f4c1fb43f387a60fca050c06301413a0631f94669cff018ca314a0587424dea4b9c7ed26fd259603392fa92870f4c99249198af64ae248ac34d068e0b82487c02d0bc606a2479c84d0e6a212a0c7c625028e06540c748c78c764c42449c39d2545222e47e88c68b9f06e4a0f44bd8c725342208c59f26a9103631c86750be10f8e0dc944287c301041e688bf118e26a447e890f123a0f841f18403097a12e42c684450a6e250c278428783721e7c03a8195a766195a050c14f05ba4c3a002c0051f8a06540d781c3224e028402a94a9226d02868a180051f8a06540dd9119035e028403386430386449c73f8e8103560ef4143829328620c8a143c0051f8a06540dd91190142019c32190d708223f1400281950376446405080670c8610344d48287295e44ca206c03328550a1e00285f907963f1401981950386449c73f8e81035e06ec88c80670c8606ac1de948f21fa243c44583e3292612fc19187cb229503be3e883208143001489b8623079a3f1421180a109ca100c48a89a710de2812050c0051f8a44dc0ca81bb2232053c0e19127035e02841688063298e0692050d143000a43f407790d71f8a06540e19127014250dc8a5801f226e06ec88c81af1d0239fc20684d126760a1c1499317081e4534275879b286230ca207c14f05a619040d3440d9f8a001487e91370846191c21e8c11081a13ac8a640a1a1fa02848a141ab829e06ac0d482cb262d02867e28005032a070c89380ef21ae44dc1e68423035e06ec88c81ad229a504448c8977112613ac0a78647182210f42688047081e069415780f10142036c18694b11865103e89b80051f8a06540dd94c7223103be0028fc5226e06540dd9119029e)))) (q (q (ReplayFast.packedGroup 6 0x133630781728907019498a445b88b6120c030805f1f65120e22d8fd300ba3eda22dc05100a6015488044538c1a50d2228d4b904ea4cd21fac60b0c1a482a1f0c62f03190c7e3a6874704b21672183cf6d06b10886312805308e64e7412a838b10b6235c11641198b3620aa062c4bf274d029615783e12739021e81583bd2356021c05281b3044201148b040a5818a0c1c81590cd009e0294906803700de0b9c4b8886f251e0ef48d58119273a0abc18f925b0bf2195c3cc83f507820c721fac0c5060e40ac866804f014a483401b806f10e24c840438267052e4c9218fc3bd235640ac866804f060e0294906803700de21bc9478119273a0abc06288712642021ca3e948303b2458418f860704ce057a08cc0c5060e40ac866804f014a483401b806f10e24c8404383bd2356170c312925b28fa45840af82670232520c0ec831e8233170c81580a5241a00dc18390cd009e01bc4389321018a021c1de91ab0c4a496ca3e916102ba07e430e886f251e0abc0c5821b03b20944a4e830f0cc50316183902b219a013c052920d006e01bc437928f077a46ac08c82af05ca4e748a680c482330fd404380ab023248ac032810709ee493a1fad1e7060e40ac866804f014a483401b806f10de4a3c43892ed077a46ac88885c9272e5214838431b8bce1d32183d02b291e029605290708573223c46782068443021c1de91ab205606cc0db81bb22c2479ca62925a814b493c052925b010e011c110937b24ca17dc1de91ab205606ec86680770062013c26894a507ea186c2279161057221c4a64806e857340ac018887d264202240af811728650886866924f0866536210ec5e129650296052922b0233535c86640a58c1a021c47a92610c62011c21a94a5099a02942a2931d27f6019428140a5810e18340238435294a135423783f6810f0ef48d5902b219a013c87c8033014a479c0db806b08a24444043862f018b189491580c524b5021e866902b009e0ef48d590f9006602948f381b700d61144888808724b6490c23c922b018b51ec9274087877a46ac05291e72056433402790f9006606dc035886f251e4e74158818d04420874173897110ea23c4438932122664584229920d0092186c921842b08f248ac062831b060e195c13385c7010e05e2062d0cd21f202948f383bd235640ac0db804f006601ac437928f273a21c4990913322c2114c90682ed0c360124158818d044208744c6887d1ece3dac8388077018a046444782b8818b02249e580c488a7490c05291e7205643e401983bd235606dc866804f00d621c4976934520e11146437949f251e21c40a394610566028c2e6818b2566511a18dc7a124ca493c26784332949021e81590f900660ef48d580a523ce06dc866804f00d621c443e81471ece3dac0fc907100ee022c043885708a6116c08c80a711f611ec29b42b991fe0eca052d0f9014a493a13cd31f02bd0296a6e925b077a46ac312902b03760bac0198147219a013c93086b31ed6532c037887110de0b9c976898d26424a3c4b88473273a087411082af014a48ac921848301460ae4228920d086609e42f985fb0bee4584a68926484f30bac32b879924d20f0c13c84f104ce09ec18d81d322c113c6815803302be030c8b084b70973186ca664279a05600cc7b38f6b24ca1e9c30b84cf13365294447804922c209e40af4451879617e4a1193970cae12fc25c84510f4e266c33986fd12c5120e86694dd24b640ac019804f077a46ac0dd94cb00de21bc9478473028e0bac312939d0442029491592610c76444403284f726010296019804f00de21bc9c98871079a100c241809510ae028c05380a5058e23a427854dd83b24334a6c924f0fa610dc334547d808a53129c3c0450c320a840bb534788664e1a44bc61b00920fea1dec89707793db633d81f6912f498411b863d2946498411b863d035e06a400981a720563db47b4889724b6070c0e091e722c20b3c165947c912f06bc81592611eda3da49d2948323ce06f48b0817502ee0844105825906b20e8436d43bda4c208dc31e90cd077a496c9a381cf0026019c03181a72456225ca6e887511e252749d287990db21b6c33d83a129be520c8f354df855e0bac1718305067a09641d5817704320942a4ed4a324c1225e8158417083a527433243bda4c218f4866902b077a537420b8423112e48aaa6ed02b29a641c2a6dc03500e10ef693082370c7a43341de9161039206a403394d9a456535e23c9242877b498411b902b0c7a17ec01a88712642057c13383bd23ce52e4932913321f2535c915806724c24c0498886d90bce175c92784d30a2a1d32a6bc2e712e24984815842327d21e6492786d909a653562f385d70e990ef64389321205600d44b481f924c208dc31e8f6d1ed207340d382cf05961b64128867b077a0d62a69c031009e01baa68c049299f074c14c8176a99b0124a5254cba05653262159242a98f011c9bd54c583ae183ca61c29702ed4ca60339328a97309d4a5c54c18c161f0433054bd80ca4c72a5dc607272d524e3148031292552e6302815ea96f181c9b454b18d8a063233ec44b0cf952be31a8664a95b09641715335a66a0c0aa54c2b319e55276306920ca93718a40299493844a01bca44d3bb0319199e31a87d3086e199a930d48924c1523e906842724855226866847d2485) (q (ReplayFast.packedGroup 6 0x52dca5c913304ce3bd47b18e4f008e135c06e43bd846e520423c8f10835b0fd401881cd077a0fd47af86e51ea210d473f86370a92153c03381ad26224c0421b8502886b121478843f980c60b440d243bd839a013c1fb863d046e421ca40840f1cce3c441fc83bc87eb00c402780770aa615042378eb1028e10d473383f5035e06dcac981b31da63a2ca3e860f1c9e028c2e1885710e2565c460c47d1ebd170e1e683cb1e223da477a43f588fa3d7c1fb94d327760fd21fbc5530a8211bc20b84210856109c7888f511dea3cf430683f721ae004c9a7850f26910fd603b804f1d6211f47af84351cce051c01885530a8211bc1a4834f29a621c443782e725da4c840c5897108f23c4431d8f6f273a23042e6862d1ea2215c04380a30b86393c76982df07ea3a2c0ea845319ea116477a43f58aa6150423794b729723bd41fa804707ed3dbe10d80310aa6150423782af0566061c1608ed3010e170c7a893451dea3da474585fb0cae3dbc3cc93ce9ed315042a781d31286012430d88970866220ea678177052e13722e1c63b03b21ef422986631dea17cc9b444359d6200c402788832b36534c438886f25da11e47888435251e4e741579598886b170c312862d1ea23da4740843526d23bd2acdc42108563c447a8947b1e795666089811108f23c44032810091073ac40d781b72b2606cc7698e8b0c1e220aacbc6310cca105c036488388fa3d7c9d287cf1edd062e0a38883251e06340c5809f0b9a038c42855958b2e04a2ac9ceb103763d42ac8c1b50009563e2b5836f0ff5563693f83b0ab1710a4777548180ce5202ac4c2032b0f234c48254c58ad65312ac2c5490a9e019c321887726024c4421981ad0a053a3e74781c11ea9223644680c2ab0718eca3a55798cea18f41a4834f0c1255e49f293bd0eea0b8aac0c6090cc955fe3bc84fea8bb19d4a2e557d90622032abdc8b302b155e60a781d12ae555de0878111028155d61398be0aae718241a7854f0cea4f942f887c90f7a1c22aabd36f076d4c1698286a89c93031472448b5916a022a0e5c341069e18dc0e58663099a555c4888737008a55c618682a6aa8f0114aa3556f8f9a381aab6c87100d5512e31c944aaad720ac36a474b808e1d2aab4c0550805559e089810f008a035aab2c67527790fe61fc8976aac716fc1e28140aac306f4038555f836e01c2a43c113022a521a9cfd39f272d557622f8429272d556e1689406aab3162ca9a5557822604540ba814d0bb600b2aaac3870761257e2bb837912bd554e14c8172aa87021408f48d78922156c042811f11ae550aaa8c5a10f0203f4281554f8762239e4738902aa9b1fc433c8554aa9703d407d802caa9312a428684daaa8f0a84a95554587a60f5c23455438ab6118aaa0c72f0e8217c2a9fc5891ece54f69ac85acaa7717842ea874caa73110421d863526013d9e1c78f66aa6f152c2a28502aa6b04a4104c8a50b590816104832704090e661cc83a7109954ce8fe9011083a4852a98c427084a40a2a97d2031ffa10ac90455218fc65482a96c37f101953c62bf94f0a2b73f2c8ad81bb223d54ae30c8178aa530e94a93c7792a4b167c41549678ab64bfc4b3552383260b92a90d4cb0ff5547e24989a4a5670bec95949b18b3620dc470c3a5105909fe38c836d0d221fdc4d889b311c2234c13f551d91422062943c6cf250e2072a8dc1550405546632081a6aa2f1574485551586e64bbaa89c1df013a08b2a74d4e913615446361950f872a165c40d550d8ca61eaa436c86d0f550a0e1b2815705fa0a0a915c49d2455542e30a8174aa1315ac34894f90ff523a611688e9091549a605a92688637184418d86aaaa0f159c3fd42b983be0ae2a82c88f119e080aa81c73705495406a7d822ca9ff18540b954fd8ef620aaa7dc8ad11b509fe0ab8203066a09faa7cc1df135626cc46a88d312fa08a410181b50dd553de2ac85a8a9eb186430a88109ecf16247b354f383be081aa78c37f25dd53be2b3896688c7111423154ed907a53ae39b880c80e7184403949a587121b042c9922a90db21b44d254e992721312a73c19d27b9539642e894aa59f163c96754e38712206298fc593263d53861b487210ff1268e2d4892713454e9e2b8837d0b3620cc1d092ef105620b434d93a6a9bf16541ca931ea9bb0be41d754d984b20a9aa6bc735290953462a2846ea99b184ca5254cb91f226d2a64c8cb0ff153161d794b3a5361feaa4fc6c12455527626e948f8a9611baa42c37d107a15c440646fd8dfa1182a41c44508c1511e4bc86e8a1f30da487c87f8a86b239c45454338c7a069a9e5c49324d94e9e31c80dea6f749dc40d5335914624f2992c90913494c7e360881aa59f1d6c40c52cd8ca61bc2965c16305494ace38e87a6a4d31c2c15342c582fa0b12932c4450915498605a82a8a4b71b0c915524f924e16a2921c065261548ae967881aa41b4a24245520b8c724b2a8f3c69112a246ae9f58202a2c349e409451118c7e4fea496c92d090d4406367881aa1f34b3414050cd8ac61c5c3fc50718b263daa815c7171f893ede47c89c29f6724e42604f6d8ed220627b5c38f1ecf1d7440c499ba5922516318866491fb18dc0d348e991ba24ba46bc925113d21d64a289c28dfb23f44da46b18c3205ca2cec9b110ce1eaa278c4d30d611356070875305c5) (ReplayFast.packedGroup 6 0x496a8f3c36f23cd4d6e3f2935a91af0dac46b536780a6557a303c60728b54d6602c94929123014c4484f3d8e7a3cf29a8c39322014d1e2c292a89c6317dc7184e2b8c0a38aa13fc2fd04fd4b2e1ba92ca929b00eca5b47e9808650fa339c7e90ce523361e888cc894f0f4425347e78fce2532429c14910a507a60a481e8a68b0dac7a84f398b2e3ce2788c38f1e213aee1bc8eba9d5b0dbc75652c5808652ea745c1cf1d150f8603083e0a53b158ca7044538c6a114a062c04101894a4602393468a0f0f54283497780be25da934c36325394956465938ca29749543cd879f23b139ce30b8e72a1af0124a1b50878afe54b27b7c06725893db6024914a9ed31fac087837f10221a7c34c8555095e17c2206c39b223210344154f63a9be4d641db4f5f8ab63d5624e85ae9ea315a4aa14f458ad20ec495895429e83162424c949e819f033c0904f3d84b20344ab84f39872a2062794c36f0ad6226c940811d24d23f12792c19327b93c462c78f6c9e13166c1d0882a9deb15bc2e04eef86be0eb2771c5890b593b5e2c292a49da74d9c0934ecf85e60c92446c07700722232765c5ad26b22062763c38924b53b062d183a710553aee39b880a9d630d8c8664ead8ad6047a753c04705aa5332751c6a5101d3a5e3bb94509d1f1e5479b4339874e4de2158c38303be0eb419c82b1044d3a0e23284670aa939ee30895649cef00d42fd89ba88e7014c2394e73808e5022724c6751c6718ec36a4e318c421e6c32b4e2b84f6057a713c3e70881381e1e3884e832b06540c64dff8566063a6fdc735101937ce7848eef08323c826f5c607008637aa6f7c023278937ae9cb92dd02b9376e2a48349106620b2333c1d10ccd374e459896899eb4c9c4b44983a5fe1fea1fbc87d2855045606e81151ba5072e3ff81738786211a08ac3f7130618d46f581cb02e6045467a8ddb036611dc7514ddb8aa615242a0854f08ee4daa4c1cdeb039605cc1fa8609035e198c3e7898282e70d241fb81150d66072c30481af06a621fc10980451bbe05cc6f78ddb1be6198c189823d04a137ce3048df29bdf18241098ddf1bde37ce2ef93910d5537be304821302e6377c331873727221ab21fbc1cb0c1206bc3198e670cc60fd43d7887f008a376a08ac1cb035e15241a481150cea18c49f283f707ea1f3cab543f78c6219d43048341069e053443f8213008a006c0b986a92ae6550415341cb839606bc1fb8115822a3d021fbc63725d608dc01180632af2069a0e5c1af07ee21fc6ef80132722072a1fbc609035e18dc3318deb07ee399c6f7806729561e049804def8aa615242a0854f1be50fde08a8e830a9218dc6f581150a9e04440de8def07aa019c98083f70a06556c7654def835e37ac0de86090c6e198c6f787cf1e3618240d786370cc637ac0de8def0f9e121471d4df39bde06f4713848526d537be71584851d8137ae08a8df29bc7011443f4ddf809221fa6edc1af06820d3c1fa82a7042613326e9c0dd1ba618540d782131bb6554c08a887f009201140178df31c62013c79c8eef1e8a562c9a88e489ba706bc7438ddf1ba6378c9758dff08fa37ba6f1ce871bbe019c6f58dd308f237ba6efc1151e7204540e08e829bb7376c6ef8ead1d61377e6f18ed31bed376e0d7887f1bbe06bc00992eb1bf504560d78553068215041a781151bb6185443f8213008a01240b9846b054e38cc7038dde9c67393c3e394009bbf39dc6fb8ddf0372378a703c5530a82376c0d7887f009211ac009811525d6072c6fdcdfb1c66381c76381c31e4938ce76b81c31ea9381e23e8e33038638aa6fdcdef1ba611f46ff41cb842618540e586ac9bb704540d783f51bb6378c7698df70c1218dcab786629bb706bc08a83f51bb63ac430486370cc61f347714ddb835e04541fa81bd1d5a182431b86630f9a3a5a1face731bb6377c0d88de2822b06bc08a801310fe37ec30487d30cc618dc1fa89831c0d37ee0d78115002621fc74380671d360fd473d4cf5800a06cc75349839d2e06cc75d4115835e044c1a08541022a37ec4c18213265e554c9c886ad07ea20324c1cdfb035e0d042a08cf50fa619a433184390bc2177ca4393910d4e012c1fa8983101933d60d78e8725d633d41fa8e87035e520473d4cf587ea3a1c0d792eb19ea561473dce071d1e39ec2428ece99eb090c6fd85530a823bd467a846b0d553bd61218dfb068215049c886ab0d5a179c4068983009537ee0d785d50bae184c304861527223a1c0d483f5048637ea743ce871e2237da42fc85f289d3b3e71981c11c4d3a6e31e823728e939ee78681c11cf539de77a8f289ce739dc0de81b71ce539de74d81b31ced3ac676781c11ced3ab60e18eb09d0f3cf475681b31d0d3cf60dd81c11ce53ca676781bb1d353c466ef81b51bb53bd60e181b71d593b4e0df81c31bb53ac66fb81bd1d0d3a2e31b95809ccf1ef4a354e4f8c121aaa71bc609295d386606b82aa9bf70d042a086ad0d5618444064cf5822604542f485eb0059230631c86d890ff084ca8540dd81ba3ca2439c619299d170e044843790fe21ca21ad29102b9037606e8e1887ef044c08a814f00ce00b21fac10f0222558a1ded3b702b9037606e8e36835b06cc03740dd9bf623040d68ed307ea00c4089810f07ee0ef40d781c9039e534c7458f5110e217ec976932102be))) (q (ReplayFast.packedGroup 6 0x5ace31a85f0ad631cd440456179062577a7a8c39f2c2d09b6a7995a31ea108061368200ad5f0e843bd883910555ab63859620ad570bec61c56a985da364ab46c36f2d195a9e170817b04515a9605b80bb10c123ee47d89b70fed4c163089304ad4709843949148845f08c448a422b845e0cbc11556a1837a422aaa7d54f12a55a7e13d8fc4ad3b0d9c2b280bf02395a6e1c183b0a8030e34a00561b87621c2cb0d5699aa3250cc41756978eee1992b4ac38f263d5a4e44d811cad2309ec86e568f8382478aa1cc04928715a3644d9281253e09dc7e2543581d616441639435024d5a2e0ab9130ad13182c3a4568786c65a16b0d83aca5b34b6414047398e7217c2b41c54508d55a061c4931eacff0d7c101549f8da2527ab3ec63d0da959ee2fd815e840f0d7c10356798026035ab3bc3792c562042b3ad3812c9d59ce1bc801b2a8259c61538045054959be2cb8395024d59b61bc87430aee2042acac3952b294c0e1f780d3260559ae2ba84710a961382aced59d180d572eae58c06acd3150c0974fdf83723f7ab33c405087d59960f89374a4c31c2c930566392fa22aa7b5c3b111423daab30c36324e9597e05a8120acbb179c2ef8792acb7143425483e72605596607c94e6acaf18443545655819a05c4154528da51a206ab29c97d0dd54fae9f587f6aca3167c4175161aa1e0e542cb9160ac9f0a8cb1b8174ac9b1854354481d8ed22072b25c2590e761cac9bc546d8fe251b2b24c4a90a1a15d41f384d8ac8f182433185df0d51591607c80f30059590e2ba9620aa0f1fbca83557d86f21cdcabe532d8aea4cb2b20c57f021e53c4adb867512e558fe39b8831210d56a62bd880f0d3256da37fc57d06ee56a2335c6ff0cd61d1ab1ec87509d958ee1af83b2a7ab1d0c9ea539182f64e42aebc39f2bad58b639e85792c5958e694090cc89ab165c1ca927d24ee1352a7ec3a129f958de1518619054d58d61cf82e0ac670194083542b84b250aab18c1df2c2558be152835902aa0774101562d81a258823fec5670d1e1ff2b15c2a50c2a55ca943c593250d58a61b690ccac4f568c10356258c2a4b42b11c389076553960c3818529c944061c99100ac43143c942561f8b4204bab0ec77b05c5586e94d8fc4abab0964aea561988ae4b12116c3930d8608b2b0bc5a101fa04bab0ac63f0f1d584e3629500a6bf4d7c0384cd387220e4c6694fd19fa23ef40df8fd889b7153429f84daac23168c95655f78c6257dab07c7612c1b128c769c5911da5582e029939cabe30554af855b78fd63b044b985a30c7256daac9d593180d58262f185e90da9581e00d802b01ad57a6af48bf6ac0b0dd43a086a11015580e1b7929e90b312bc3b9872b2af107a60f48858ac0302844c555ff92e6262c3dc884eab6b0e542cb95b52a1d57f620d8ffeabf7096416f55cd86de5732ad9c36f0ad656caafcd3a50cc657de319882eab9f573c7ef53dd8af24f72afacf931f2e06fc7d055f39dce3d740e18e08abe302d415155ef8c661e3aadcc6b32b7157b625a8554abd716441ca8f1101d656d2145c28b06b157a617b8c38abcf45dc7ef81bd2245579612c95e38ef60b82af0d4332a3220a2aafc3a52abd577e3bd8ec0abbb50dc4db55db8b1e4d42aecc3a32541575e3c095d581fa0b8aae9d27722014f3e2bc93ceaba3159c22e87fa834b54644b281a500c61412ae7cfcf036a40a2ae1c2592b5e224c3f795c2ab9b4a7c7e29553816a554aa4ec5752939572e5fb82f3174d22de45b8724933f168c1d3899eab930d8c3fc55c78f1620baac9d593187157161b0835f18bd570e12c8893073a1fc49bc55c1a1ae0aa29b5c37526d60a8aadfc6d326a9557e36986d12abd0426418877b02122032adec73b02d20aa2addc6510f5556e63a9882eab6f4ab406f51018b264402adad279024d135679c84d5024d558e0a99562ab671fec9638eaca9a314e4a6855b18fe207bc1ac55af86ea05bc39d82a4ab5b1a440ef8202ab4b15ac1b795a5023956ae32e873b0fb556a60668120ab4f094c0aa82a2ab4b4b1c7e255a391a6227a0d4c0630351568606380cd0059567e3a382a8ab3b30e417a8bf6ab374ac41d95599a4fe0eca9eac37727a9565e93f8128ab270bfc5d35591870a0e1c65054a38baa528a4cfc99f00c604baa07c34d067e0d4ca07558b986203ac5c65585869a0cfc152557984ba1c2242fc85f018955ce15282a72ae301140ba556f87060eca69fc6911a7d55ae12e872b26b910463bc8410aac7096c016555f86ea4a8495e825d0be1540689b83912a01556e2be8120aaa71c2c15554878f12521aaa1c013260210faa96c44b089a07daa07d2bd281e0d62655c387070632aa6a7c3850706353aa83c25d06b104960758124a9c34dac15554cf86b24af40f785f0a32356448c8547386ea0a14a3954bb804a041aa1fd43f0dd952de359882ea95f3b0446089729317168c1d3882e92931c944c58948a93f1b4c2f85493850a0862a43c7850be151f60f7867ca71b146c9c6546b8706232aa2dcfc5016a1c2c26f5451870e04a2a27c6d10cf950fe3598972a86f24241d9542b873e0d62a04c3a30479500607593e58b22049a9eec375279f034409053c58d1e541a9c8c6b304514e361f384dea6f317c43bf819f05c14dae1a68218a6d30a2c10c477f8eea1dfc2f8525b8726) (q (ReplayFast.packedGroup 6 0x4b741f2520f97421a3c1d5879924ce47a48b1920f04ea010ca2294b8af371a3c9335799a5ce16aabcbc65f0f5e18243da8bab2f2b0dcc405525586ba1a4492a52858ada142c942549386ea0d34a49579386c63b8c765895712c24a044849791ab921e741d8499d933a5722bc7c3630d2252ccb1d578d8e6e5d6abc5c4990d820edcbc4c6ed2f0f25f44ad578585f65df2b5cc8312d623b0434c96b8af0752ec48356f9907e5be2bc0c3a5105119f634c867caeff0bd4bbed7550b611cfe34f873f10215dee1ca92cead7b0d74b5e520d813a4832bbcc835140957d604e9612a9d34a7439094e8abcb0d9c08e50a3abea428aa27c90906493cf618695e49cef070473b41cb8f8a072a69bc3611a6d1cce1be8732824b0e340924e2b83e6513a46dc3771e7912ce01f8e2a84c7098c259422183760882158c8db05613da62bf8f688317015c0c5552186c65482995c65b2655260e2ae8982aeef0ddcad0956305555dbe1b0976eadaf044cb6b537b8b124dec2d6576389ee5d8abbacff5084a4062bb9c36b023d5dc62c4858b192d34de1b58d36921f053c487576f8c3e047abb6c5890b161614666576b899e0a9abb4d2c729dd5d9e03193daaecb0ea41ac576380ca104ab8ed71d0b5d5d8632185f0ae8b07040d9918ea333070c0db9198ae875d0cba2575f86c24dcaba2cff52e8a4062baec54b0a7a1372badc3791021493e92789c2a6f74dec4aa52e98b5a4ba42775759868a0cec15257578b120e249b95755a6de0c92ba9c25d229102b605680d6aea315fc408574f8a3610faba6c43d07a60fa42f8574b87124d6a69bc36f1a6d4f3e00b825b0196593a256c377279d02ce25680b28e6309743985749885247eaa15c11128555386a70846cae8f0d8408f5743ae86481420e921cae8b106c8005743884610a48f94b358aba156459a562386c6588aba0c4b908d95cfe0708504ae7b182c30782a49b4715742ac8da2ae7749fcb1d573986c20d7c630573787124dc2b9ac3892bb931de2af855b0ab231daa70c04929c15cce2ad855916313d161b58f44ae630de4aa088109d971624765572f856a1e7c67d572d84b60d4412e95ec88d315f4234572b81c20822b94c25907420b7a059c25b01655c9e1c383b2995b103c656832098f315742af855b18f11cc63989148a99f0dd4a674c818aba157c2ac8c80ae4b0cec417572391364d12b90d2132462108c8074cad874220ba653cca7195a325417a8c8aae3f0e843c296da9a73117c69c4c6386c20d7c1b18c62ae3b229409342098b1608240935597870e565a9e6d487105d45b63f6825927993f9e2c285ac9fa32e6c5d482f517393efe7f3916d1f7e06d40e08fd0a2db3f9c0e181b91fa13efe7df81bb22293f9eb8e8fe7036206f47e84fe7a2da06cc7f3571da25644740db8fc8a2a34544b8e81b503823f5ab8ecfc70376446a8a8d151203206cc8cc54e186ea011ca704cc38aba156c661571b86be0d8c5595719a5360c92b8bc5e10baa1d1aaeec3632bba5722b8acecf1b29232e758836311955c4e2c583872e2316bc4528128995b0bfc1798cac997356340944ca7991a32e417b8ca6858b0e2c16255358b160e1ca9a54bb924e16c239cc58509d9007600e94ba8e531ca439c570fa68a4ac4b1d4265874e0992b58c5772d615c3619d882a84db0214349826c815f0444057812eaca7594c4e04073a10e01cca78570b8c221aaab84c1df04515426361836b2a115c1e86b94ff08d954562a0951502295c162bb937710194b0696087faab17562c5fb43078c124b4212fc6190e9102be0578358804b009412f8306ab7b0c54ade5641874e043c3f6837f257a5902b81c3a72bbe549c08340af85b202baaa7c3832a9d5a862cf882c9b530be417e8da8abeb57d40e196a0a147420485181c12be956a60a980290042040c17447338d421ccc40546b18d6253fc404426582221fb495e95a8815f02bc3828264a86b09541c69434ae03042c0868c4aadff15dc26c56fd8af20dec067530d80c64c3240ec1b520210e3e1c7881c91f70d940fd827504d223eab7dc6b129fe202a96cc25525b15be61b98dfaadd31a44b7456f787565aaeb558be4adeb0d7414056f38d2249a2b78c6250c521baab77c3630ff55bb63b984af09fd1c0e31f8702add7077c1b2885aadd31c643fb426fa5ca216c13782029b831a441b692811b825b9e29887fa9b83077c1b687e325ca216c13495ac9a7f34fc6e086931a8d34fe3478d3e9d470df475156e586fa1c9c40656e3a4fe5a6ab4fc37d06b14a7eb4f929eaa9f0bb4aa756e18c2a1a9a96cc36725b25a72324c6bf0c921bbab6fc7610f4d56de1d387ed02224af4adb92eead831de4b6056dd8ef620baadbc69b2b6d5b6e13082e0a51b0e2494644b389661c22b6cc36124e95b5e3f7826306b15b562f285eb0da95b4e1ae96beada30d841d9481d8b1e2072b67c73512315ab694f8fc5016a5ab2b66d69d258e4a72b65c3b325625a72b64c36f137a2714b63d68d251537ee2bb8dfaad4f0cd412996a6ad8b1c2c40556c38d821b146b552d9817e4b62b60c50f2839574e1c995d2ad7f0e24b5ec2fb07615aee47f9277259d07f60fe888ead733a5cb5bc57b2d6d5aaeb558c06aa2b19fca8a56b78d3e1ccc40455c78742571aa18c57b101e203434c869f28615ad6388871b0ba5) (ReplayFast.packedGroup 6 0x13943cc8403284e49422e2c2b30b8a25d42e78f0e8b8b1fbc3f688c3118a0ab4173941900e2139401b87971df50c0e3f787ed1d5e3a9475c8ea10f1e17e401b87991375088e22d81d506a20d2c16f81af0fda18741118eaf1bc23a9475c8423060621bc173939312e2100c9d584e51d563adc3d887908607108c000422383aa06bc11186391eb638147378f19084617142e7422388b607541a8834b05be191411182b31cc239ac2428e24844718740ea81af0a8e15349ce88c3118a0ab4173891b0446139428088911e1e39846f693f91c8a506420b842906063ba2448c1af0806105c18284231cca49ac9fc84b909a23932182c417035e37e46ec841b27f237a46eb830389a212e2111c1af0c3a4e74947896d118623c42ea81d50fe21fac3f687910f320c14111821b047e1aa41818d4b1bf238043708dfc860718740d783031bf250bc6fe43038baa18748e9889106050c169ad8f0a84471fb43c881af0c3a4e74947896d118a0b9c46188f1055a075411183049a9706bc211830324d6099c7b6489184ce00bc0bc43059bb2399421193ab1ce21eb473642238fda1e4411183051aa21b047a187b71ef10c1620b87ed17fa1b3c4488e0084471fb43c887990fd6352c1118e011eae108ca0c83051b1254746c542238fda1e44112821f04464a1cbc98d8a9a971fb43c88d4b2f275e4c3db97979e76108c6fa57939eba108c70456799e3e58c6781841d1c11579e7028f19083a3beaaafcde11d4a107475054ed8fd61fb42df88449c7f3a7c72e8ec512fe3b826c8cdf51e1610747784d6f89a61d1a4a7ce5707c63dea3b7d2a10ede396c7528e411d6e0adc27582771add1dbe3cf82b50ede39b471f8e610bee09dc37a940b22991dbe3cf85cf1186253c3b784eb1e2e0f8c722476f856a1fac9fc8d911ade1dbc3898e54a79b186c94853c39dce1e7c7c0539f89ee120a9bfd37f083e1094774537f9e0e106c776535b8f6e3c7a994c63f09fa1e5a962c79f1d991b7e31c86dea54b1fc43f7814d07a6186c2f852a18c461894752526b9e1e3bcc20e8df8a4cf12743478982a4a317e420d93e8a3df189432b51e984ee217a8dac57526fe138287bc3890aba5e4a7a5c6c326b5365e1c3858b26e5360e04e96309afb0db434889829aef1fb4aaf4d758b161574b884d2d873a4f32177c66905de18cc3324cd986f215c4a7648ef924e4a92476c2f52d35205e01b85ff2845172601f860502c113ee1ba92a12b621b6216ac7b50f7634b43dd87b505aa468c9948c6885ab1eec3da8c690f761ed47a587b50f761ebc6ba925711de105c740910f19b206bcb3c87bd0c661e648ac814d0972250c25b85c904ee43dc9fd83d30ee613ec16a85f08b930acc18188ed102e4a3c2e448efacf21ed43dd84171d02443c1598cd9035e1ef43cc82750c0a35dca5284b70606205e47788ed13124a3c40b42d588960b526bbc02f08a135d63dd87b51e9d31a68108c69244135ceaf381b703623f3a585cb0b244134b68109207084e48e266cc6330f7a105c3324c69884248e2585d207083248e20d6c03503592c2631793c2902f1c942e594608f7b18343dd87b5240e1ed43dd90210f6a1eec3de865d05de4774933865f0c1e1ebc01b841d0f32456492b8451055e5e5a1f2c62712c50bbe1f2865f0c12183c32e87b505de205c6cd8cfd29e23aec39996b718d235cc6998d9702ae0214349904c902f0bbc32f86090cba1eec3da88171a1a1cccb5b8cd91616340a40bc7b50f761ef432e860905de2c2440b8d7b0e665adc6968d7516171a4c92848179d76305a177c3e50cbe1834304860f0cba17cc3de87af0c661eec3da979d05de205c5858ce9273e0bcc6b64b0b902e1ed43dd86330f5e1ef432e860f0c12183432f83e52f3a0bbc5858cf305da46d48f491310d1e1a446f54b0b902e1ed43dd86330f5e1ef432e860f0c12183432f83e52f3a0bbc17c913116162b9c8bb4b0ba956546485391c3046e12148f64ae783663fba40bc7b50f7618cc3d787bd0cba183c304860d0cbe0f94bce82ef0ea61e043bd8ae7102e343c584c2f923b9205e3a987b50f5e1ef42f9865d0c1e1824306865f0f7618cc1f2979d05de1e043bd8ae706c60e246bb8d0716122c2c17c94dd236a47bc8f4913111fe1c4c347868124ee4b1440b890d0d76258a6bbc7b50f7618cc3d787bd0cba183c304860d0cbe0f94bce82ef0ea65472573cd7d2a3a35da177cd7305de1dec2eb85f315ce367496486c122ca09d49354ae79b3a2ba457391b523de47a489887130d1e1a04962890d12c61aec36a91ec85df33f46b98d8305de4772bcecbff04ce17cc3a9939f2f3a2fbc3c0877b04b2304460c95af054a0e242c78bb706ee20643488b69137a4a04ac7579d85e62e7a9cfd1b523d244c4347869100864e7aacdd59b24e154761c4858f2a3a588abcbd2211d0252ac88782b3234559e63de87b50f764772a22c89b2c0545be2c4924f29c544b60d88fd48a7b152c29e84d8a23f15b426c8fe98a8617027e5d11f1f963fa40d88fdaa23f44b40de81b7223d44b689681b322dd4b762ba84d887cb0f94933c60f0f7a1eec3da91dd22b206f4810520f803e59e21f2c7b50f761ebc3de860f0c12183432f9797241e17cc3cc844f240e495c1f292070e4247748ac83ab008651140af43e5a2b2495c8ee80432972))))) (q (q (q (ReplayFast.packedGroup 6 0x3902182c1af014a105421483051bae3adc0628e40860b17e401b8429272e113c98c84b7035e00044dc80a5082a116c3f887eb029a011405584d700a6063c15780db02d2058c3578dff1e260c147094dff8fe215441ab85470a7e0f54b19870309ee3d2226bc0ab008a1fc42a883570a8e14fc0a68ea51d720f54381816901b5116e21485f906960d443a9862105c2195c4b7896d25da4a3c9e38ea51d6e01940628eab1c8213dc9994415885217e40d7845b0c42105432b445b8c3210a42fc87f10aa21fbc1ab85470a7e053422d83d50be21c0c30e865712e20b9c6ff445b885217e43f787eb1d4a3c648f7896f25da4c6425b8e431e15029603889b9000206bc3f787eb0fda05343cc879f0f42116c30c874704be12dc15084db09ae02946e7842926322434489928f10f237fc27c87910f1a0abc30e863f2c163a926ffceb91baf014c2e24dcf8fe215441ab85470a7e3bec77483d50e05135e2fc85f5097b0f8c77b40a5884601540d7800100e21e644dc879f0f42116c3f787eb04be0a8430c8747096e02947208ea1006651dc98c40a58846015426d879f035e12f4311879901c21f843f693c31e0639646e784f9014a1e4225ec4db0f3253b222dc7ef0fda3d1c7bd8f7d09f212f43c68f730c7e3c5c23b8f2e80e326e422d8dd71bfe01c426b87a11e8d135e4dc845b1bae37fc03881af1c1e135c2fa85f707c63d9226bc031137501c603884d71c89383e70785f71c3d383e0d789b908b6375c6ff80711c1e108c20a91ee9c1f38e40188e0e9c7338e44dd82130bee551c75b40719d56108c02a92a50c3a06bc3f68e3f0f321e7c7258f49006601c4437928f2726453420182af292938fe21192a50c3a06bc3f68e3f1376474c2fa821b0d8a1b6c1f18f609c8b0ff4323843f097138e675985f5137537fe22d8dff1d5211e47144dff88b64a946ff86391c71390e3d887469c7f00c40198e0a9c7338cc717cf2d090a38ba719c47908ee38e26ffc45b1bae108c02a83fd254a187432389b9035e1fb43228dff1c663dec9d5896d251e063410d86da9c67186c3f787eb099e1d1c3e18f809bff1fb43cf86db047e173a6ebc45b0c3626e43f787eb1bc237d46eb84cf0e8e1f0c7044dd780c24a940d78e030bee1e8471984b9096e13446eb82771bfe381403a86f5281537fe31c8dfe9c67018420b82871c0a18e4712ce01090a375222dd2a508b637b431d8dff9122380222dc9b9254a0f6c1f18dd91d4a3c4c02985f50dc23c5431c8f19050e105c25c845b09a2133c72289931e2d3766952861b07a61fc42a883570a8e14fc0a687030c7637647ba86e1010d3766952863b07b637647b08eb50bea014c14384170972116c9e684cf1ca6264c7b94dd98dc21b947954d519d9a53b47734d4b806201ba4dcc1d51da20f8c76a86e71d91253e3608d5e92371fb4b044001835e0d2c1a882df03aa00046f38e9f1da2014c312891b1dc2352c6a88ebf1bb217e43f787ed0cae1e641f189b9129e3b526ecc97105ce17126a8d2a50c723b6c2a3814d07a614fc3f8855106ae186c3818ec508ee3b226a5c42908463afc762863f2549246e0008de71d3e014c72e81d51da206bc1a18351282e231494782e712da246c6a584170852108c7668ebf1d8a4f347b6976b0971352e7188edd2a8e52fc721491b83aa000476881af1bce084c76a8d4b0846246c7624d4b8ea638fc48dc91b129f1b8476d4305806217d4aae422388be4e5a000c1d5035e088c18280011d5e014c9e388c505ce253c779803700e225d62138f26929f075475787ef0fd6186c1258f6d04ce269c3cc879d1eb23cec3b7c4cf0e8d0006111800107c61dbc3708eb28edf0f8c3cf8305035e014c9e388c505ce1b844d382670ede171477b476f84963db22e7c5cf1ed90006111830506a20d2c16f81af0001173e13389a680031e7c31083e300023acc72d8eb50bea1dbc32b896d272625dc2e7476f8846173e48d8ea480030f8c3cf862100a601d4947896d000239ac734942f0846246c73043e38fe21fac2e7400180a601d446282e700021e7c4d3826700a601d446282e70b8a105c211845b0ede246c77c84b9279a133c72983e31ee5246e3f887ed1c651dbe3a985470a9a142477484b9096e1344267876e88b73c2c7788f430c764a92182c1d5035e37e46f08dd90c4a1e7c22d88911c0218ec6f6897f09d60c146fa48918fe21fac3708dfd0b9f084cb26445b835e505c947896d0fe21fbc3f6814d254a37a49288ded07aa17c430a8dfd0dc21b54700422383aa0d441a582df035e1fbc3f6822308b6381431f879709ea37d222dc7ef0fda116c75c863f0f2e13d4755445b80a6116c31f8f5b1cde173c46282e70b8a3bec000841709723d2426884cf129d171621488bc88b7014c1ea87f10fde1fb40a692a50be217cc30c845b0b8a246c3cb84f51121246e7378f7b0f4237fa448c0530fde151c3f6854d0a061e3c3cc8dff1cc517163f787ed0b89116e3f787ed08b617167ad879709ea3cea22dc7ef0fda10a477d8ef1060713d43cb422383aa0d441a582df035e1fbc3f68223254a0c0caf3955f24d636443cb92a109ca116c21184291dd1116e1828dec8607116c3f787ed11220c0c6fc8de11c0a37a4159878f0bf21e640c743039122171418148918fde1fb47328e6f1cc2397c95087970f1e) (ReplayFast.packedGroup 6 0x3cbc2a6853f02ee136446185c50c4635347958e150c06117c1118d0325da146c28b896f1d1e3cdc9d583c31d91097e182825e82ef00040b2804511860ff42e281771c2a373c21e8d0308be21fc7954dcf80024e1c79785c50fe21fbc3f5814d0c1e3654795845f1aa234126cac60f1b1f1fc43f586a69aa3346454a8d110be21c5c32c8d169a0b1fac6828d0d0e2e3c8c68587cd1e6d088e01e82229a9b00046f1417782ca05dc22b8459008a34c6000887f1c3533ae1fe843c89b726ec30a8e1a82ef00044618ba082cb230c1fe85c50002391c6a68d0309b605dc688843b00021fac68c81651caa1c5c68b87d11cb1136e7238d4d11861714000853f0a9a138426d86191a6233ac7264d4d88b2382a698c7c70fda340c68b8d1b0a1a344c42a875b1cad33ae3f887eb0dce1a9c72841779186391c6758e4b0fde1fac0bb87470f8639620bbce4707fa171400087f10fde0d0c3f58351029a39541538d3102ee006c2f8843d08ee18c47294ceb80020d0c29f87eb06a2153430a86192c6e394472a84e108ae344468c872119d501c63e8807085a71fbc3f6864105a61e3a698cd0d1a0a1c846744cfb8fe21fb4b3e49bb808a530a4dcc3c71095269e7ae879b1ef91c0e0db93c68b8b105c38189430b8a269c210841d1dd9269e6f884191bd1171620b8703128617146f68ee9084e3c1a381c4170e0612e4461c5510a7e11aa381c5c5118636443818001082e19a43e696789187230c38185c511ea23c64788f0a91871c0c20b8001118619a2478cdf508423c8a461c7030b8a000429f854d118650e49b08d9091870d0c29f83510a9a1cf426e87d3054d1c0e38185c5117b37e478784211e4d1c0e2e285cfa75e37c42118f068b8b173c2e280a5082e1c0c77988919286205e00085510a7e377c23747038b8a10ac77692a50c763cb437080011bbe3caa322c2b519f5173e2e28de9254a18ec70080a51bf21b946f845c58b8a10942148df08b97051c37a82c10ba6222c0c845c5814a25d46fc40a5829a183c05243038fde1fb431f8302897b01442e243e38dea47a21abc7f10fde0f54bb0430189f20c02000c1c900010c1696b816686031fbc3f6864105ba1e5a0e9c7ef0fda074a12fc5f70c464fa49d587991aa1074e320878c8003074c000416b8fde1fb43df816a84931fbc3f6961482d718fc27a878c82cf17e4214931882cb1fbc3f582990f96097a038c3c50f2900061a58351000226e4038830503aa3abc124879906020b847ad83571e1e05940248167097a0f8c7264167835e3d6c9e388c505ce154429f82131c2e00c40b3846f1285059e20b936682cb0f541808f5b056a1fc42a887ef0a7e1fb40a68ef302ce0594109823f0be23d4c2388e170c76117c6a68f570d86363a0b3c0651eb61e643f787eb097a39344c983e31eb2005c0b3816b0e9e3cec2878106897b02acaa387db09ee58ca1f1c993134e3d64133952a86af06bc4dc807103aa3abc182800104920c047ad93c7118a0b9c02983fd06ae3bcc93588bc86af07540388305000226e4757824906020ff43f692a50c8a0d5c11f86da86af3d6c3cc85ce86030f8c77992a50c723d5c2a384bd029a14fc3f8855106ae0f4c38183011e1d0f8e1f187b11e750f8e1ed88170b960f8c7a94817882e3a0493545cb9eb2180c01b8e1708be4e5c489887926cd12f602981af0fde1fb42ea86150c3205ac30d81691ea63d6477985cb1e1e49ac31784bd273a0abc3cb84f91e75172e7798f590f32014c0d787ef0fda3a0427e84170f2e0abc25e939d0b9647a472680ab0882146c06d44bd917e4bb406288171c9a12dc9eb424983aa0c1403889b9000206bc3f887ef0fda053425e92a51de60f2c12483d50be217cc30a861902ca3d4c7ac889109fa1e32448ceaf028e0d2c3f5835105c23d6c31682b5278e1e7437a888b1b2a34c434485d28493075403884bd254a3abc0d78f0f24d6092426bc7ef0fda1e343c784e5055e105225ec07103aa092431f86391e1e3d5c180c4851c69092603881d51d5e0c144dc81af06960d441708f5b056a4f1c46188f1035e1fbc3f587ed07c63d4c124879d1eba3d64423830104bd09263f587ed1b2a1a446988f5d0492211a22dc75b1f0110569a68b08860b01c40ea8df8850f13e43c640a58fe21fbc1ea96b280e326e40008071014a37846f4828700b23752143c3051bda18940d787ef0fda0a1c4b6928f00ea4e7470282af26510a1e1828ded00ca17e431281af1bea13dc20a8e05050e105c448934f1c0110563f787ed0c7e3a043c684170f32195a182c5f90c4a06bc030841b050e381418293ab1bea22447018e0909f24ec470043058bf2106c03082871c0a18943f6896d251e4e4c0c6939d0806086c15784e5285a3892052c071137206bc0528305082a00dc2fc89ba882b108c3118ea1082a3bec22d842300aa188c3f6896d251e4e4c0c6939d0806086c15784e5285a3be42428e2c882b4f1c9d984bc860b029403889b9000206bc0a683051d42014c20a93c7251e25b425e842b1dd912f6312845ba85e12f220acee90fde1fb477d8dcf09fa18fc74085f30f2e105c157818e860b02944dc8001035e17e4214841508b60c14976896f0cae47bc95093571d710c160d780011372029420a845b085217e498c84b7060a0b9c4b8865723de172c75b84d723d2)) (q (ReplayFast.packedGroup 6 0x34c64ab8d1b1a3b15ac1db8a269a37344c5094d1987aa0f4c21d4d1787120ec2689c56f112134462498a129a0b16dc2de92ac9a07563c675c67f08da284a64ac36f11364a04ae88eac952b226c940945b2c05115e22c84572b652616963958e9237226c9409603097e3f12489c70b016a5692461c7ed0b364ab2448c3d707a611aa2fcc3d707a615d42354037885617e401b9397276a21e2441c5d50bbe1aaa43cc04f085601ba40bc051102d21ce02a83bd806a0ef240bc0352ac11d5673981208c330db4348855d0ff517fe32a8651192917163d0845089b7136c69086551b65136e32986511a11136697794f10ae2050225ec0432845021e31f89848003021c0008f2280831df427f4001810e01040008f2e8083021c020861b0fde1fac26784da80031364020800128720d0c1a8870b054e134425e44d980e2021c79b4301a58a3d220b2c36f29890296186933e810f0004020808702ca02946ef8f12814b02940208891102e10cc26c889684bf045c0a040a5810e0594020861b000205346ef8f131bfa3b5405283571bb23d4a043c16500824a9400083fd1122205c6ef88971bfa097c04384771ec1021e76a8dfd06960d44318863d0c723d4cba78eb305c2021c0e1972e84bf059402080011bbe205c44b8891254a012443984d91eca10e47a984771ec218f431c8eb3010e06ec3cd849904bd01c62df807082cb059402092a511221b8c2e2843f0c760c022e2c6311e851366020861b0092000429f854d1105059602087eb0fda059421c8433102e225cba78517108a1b9c7ae44bd902e225a180c6e70dc63d5a111cf7908ee3c7a0b2c891008301040528165029a088c18083d50fe21fbc3f6863b259217c2180ce3508fa3d5a111c2230dce0592111c16504461d5477b84591c35088e461891b0082029446185ff097a00dc02080a502ca2a5422088c300021fb49c5890d12264bb4947887912de136468d87550bf2136402084bd0b8a088c759862500a647bc9ce82af0eba0c0c043422389b2010425e85c5029a0d5c30c8f651c62021c180822289b3010425e8165118600040dd84d91d66019c97586e51ec12a5602080a5097a230c2e280011a0613647a981bb26123aca020c8c300822a5426c8f12952b01047748a951e1e059425e843d1186171400087f10fda115c68181bb1d4a59f43708f14952b010477481651186171400087f10fde053430787551e26115c3718f150c6217c458393a51e3e1f3421d44bd897a01040528dec897b230c25e84d91bf9246e26c8ef68bff13647a944bd82ca1b9c6fc43058f9e198a111c4bd1cd10596461816509b23caa0b2c0411e0e0294793800102ca3aa403386e125d63cb20b2c0411e0e029479383051e5e059477680a51e4e17e42e2822312de4bb46894223844647ba182c0411e0e029479383d50fe21fbc0a686190be218ec2ff41658f361e847988ec902d63c8a020c8c309b20c140b28f271e5601042ffc6e11e59010618281651e4e01043f887ed2cfa3aa4111c1bb1be10596461860f1b1e183c1828165118617143f887ef029a3cac48d8f2d0c4e19bc54a85f10c6618dc7988ea91c2a051c2ff83cd0fda117c111890d2726258c58486f50eae1d8c7918f2f0f8e370a54ac3051e56246c796816511861fb470a845f0d822ca248dc7f10c621fb436a43058fe21fb4182891b0c621b5248dc91b08f238d2548c7d1108d246e1828cfb1186136402086e71d6606ec6fe475591861362182c47702ca230c26c8f610bfe171470e803d0446244c43c8e0100aa01b20b2ceed08f238b2020c04111861fc43f581652dc23bda0b2c0411dda230c2e28001060a0594681430599d6183c0208eed0fe21fbc0a686e31df218c448d85f082cb1174708404191860f342e280010fe21fbc3f587ed029a059402083050bfe34443078d0508ae340c68c8a951522346c9cb85f1121a187432c86310c66345c37186811eea1d544b14d059a22183c18285ff02ca010446185c5000205346828d1d096e508c489887928fe37c268ec7ef0fd61d1c3e38f229a0b02d43f887ef0a7e1fac2a684e11e5e341425f8d510d1e3472688c30502ca02d446180010a7e1fac2a68d310c3213846a686e71e5e12fc68e868f1a2135367938f5908ae12fc6884d31860a17fc0b2804111860f342e280010fe21fbc3f587ed029a34c479384571a322a545488d1b272e1a042f8890d0dc618749478f5712c64ef431c8eaf1eb61d948a64d31860a1b9c31183050bfe230c1e685c500021fc43f787eb0fda053470a86e108be088c7968d19152a2a4468d890d25da1a042f8896f12c618e492887551e61344e1118e14860b230c3f887eb060a5b8479544db8e8e1f0c79b430591860c1470d84d98fe21facb7043058002518a12fc51b0a2e34820bbc3c7108d059646185c5000214fc2a68165270e05dc26c830504be116468185170932345212fc305000205949c3854d0a7e05dc26c88c307fa1714689825f08ae10f4681425f8002136c00093871c3e344c25b85c51ba2097c70b4d13808a34c430785c500021fc43f787eb0fda053422b8d03152a346c28d850d0a2e17c468b8d130c661d6c4228f80860b00040b293870a9a14fc0bb84d9118617141828f271b2a3cac6a6845f1c2935363f587ed1a06146c28b88451e6d0c160008165270e) (q (ReplayFast.packedGroup 6 0x1fb42cd85bb0bd2176c35483d707a64ab423880dd1647346c55a869316453bee5198d1b24893be62f485e30db13bde2c585aa9ddb15c44614eeb906a3a8a774c5e90bc6090c36c4edbaf1216c276ac39526f53afea98952e949317a42ed86ab2cda292272ac37929d5384e9bf926a94b7370c52d426d86d609b25accb59076a297a542c5890b162a1250fca270202208c6fe884e91af1a4c46b49dd8af61aa2080c101026204041d385a30056008c6e788312e0604ba454c36327890f261b193708203008c01589dd02023b6c1e488a913aa280c4fd89f3143e2b2e176835d2dc650024eec3c9115217a42f1802b00460e843bd8e132a4e20a408186b30db239544ea89dd159627cc501838706ba5374482897d09323b1437689cf0cfe53c272ac3112a45384e1e488a910622b2e5198dcf1c260d8c1b48aca9c27161c6c8ce2d24ce284a1e4c8a90b4e0f241bb8140879300ac0118e13106239543f685e90bc6176c01580230036009c1d0877b061a383c99e825902060f2428787c3054e0a94ab3943d1b2245b272ac1011db63952709ce13061a008c01581011db63afa709c02b00463b541a283a102023b6c72a963f12be581c7094edb87aa0f642cf87790a113b5601580232a4e040c7078ebf9152169c72a963f0281395624c8587146615742d7895524fa275450f940113f522a6123839b107200ac011952702063afc2f185e90db220a43a989d5143e27eca0080eb11524b7c9a38a192df228cc1da8e549d9314ac7694ec58abe0d846cb4e638aba398a75fc8390bd2178c3bd93f3061e0b9411b86d89d670e34752c0eb2c193a862ae836327e12b1e52383b5158d29562af855914a91ede4b987b7131539ae1ea83d31cd654cc20d8e8f88463fca737c7cd0f763b02736c8311d4539ae1ea83d323e22a5490a4e6981b60482597c417165d398e1b18d969cc30e1c728d36f07612b36b918956953b04447284a7f874e549a524cacd153a4d145244a3f94fe28fa72fc86912b616aa72ec1b30009396e2ae855b1645395e087857d2559395609d89ce94ff0ed453f4e538e6e20fc8434e518fda5842723c71d2555391695783ac9c875a7499a84c4965f149c5974e4185f61c641b1890b21f226dc196928a9c7f077c71cc09d2a0138b61eb83d30afa11aa231c49308c538960ef91e69c3f4a6caaa4e0b8712382a70ec37f0241386e0ba82a89bd30dc46f44e158af655f2709c7371c230de41534e0f84b20e84b0e4dff8e2e37fa705c35d2d765afa703c2f702fa45d26ffc363299137f63f5810f0afe4ab26f9d2b1023937666ec89ce88bf480c22f906a9bd3096418482a69bb315dc6e14163862a058c1544dd7942602144f24dd187264dea6e7c9cf1b870ed45194b118b7a145c5884db387123b2a6cac95725024a726c8c163032607da6c7c3a11e79347668c8d1c9aa335442428477212d35468c98479213535362b8859b10661702698c10f0ae6230a68ecb2f14152c4658883b5149d346e3478691154d34162cc85009a072934675c3b515fd3256a5d89b496931cd41e983d92dfd0f262cf83c8965f0f541e98b2f1fea400420c900e965f0f541e98b2f0842109c8f94b2f87aa0f4c8fd841d242527262c5838d2e39261630c8a44876b0ed422a85bd8b7a0f541eb83d9130a139c2df85b50b76106478d8f1f0aa926161ea83d3139237cc4c249c987aa0f4c6c8498587aa0f4c6828b0a8b7b0f541eb83d307b2261458585bd0b6e36446f98554930b0f4c2df85b50b763c0c77f92ac88ab0ed420b85e30bb60f544c28455084e10642128b2f201a27248014b2f930a0ed422a8419084e0f548004455930a11545134a95885257f222ac3d30b62255c94084551a0526161e9898524060f548f891fb076a105c2f185db1fe6108c4e491fc930b0ed41ea83d3130a2a548fa8b1f88563fc254ac3d507a626148f991f9076a105c2f185db13931f343304985876a0f4c2108ffd076a107c21083d31fee0ed44c28421082e176c1e987cd288611dc7fc498588420f4c7fa46fd930a580a343d769268916064ab85b088af05240a5885a880315ac37e958e876b0ed451384570802139e2df85b50b763ccc79b92ac8803115c2738f231e42100491c44e788ae16f491c44018b6e4ab21e4c3d507b255fa1dac4570ad60ed459783c90802255c22ac89b25023ab422f958e8803115c2b583b487932d2422b8a0b07a60f2464a91fa8793115c1e98b490ad6100467583c88803115c505856b07a62a5468d43c987aa115c1e991f11dd63bb49018b49163e15ac08b810b0fe61f8c1e48581255a160c2d7895512ae226c94096031d5a3f14ac780390bfa284c03f868708aa24c405386f709ce12ec46684a71392252c200886089cf139c90087b723f52a5628d8a949a37255c1da4ceb88da161c33f85af25c6563a5a4c457163e0f4c90187f31c0d2c7e1e992031dda3bac6824b19816a580a48dc92508c117e62df920288af282c68c84571236325458f8d1b06de346448d8c95163e17e45a496391631325628e8a26963f325458c8a191a32246c28b8a2696331fcc2ed85ed096e1d1c51689571a320f4c38b92110b7e347248dc491163e34c222bca0b08ae246c58c85f90ad60edc597c957163f4a04ac783d319d52c6668c85171a262c622fccb2f0bf22c7a48dc4571236) (ReplayFast.packedGroup 6 0xad46b849d58fde1fb4af749cfa7c2134c15144f180023a643f5826704ea09cc7be8e590f6213c2461c6432ec522461a583510ea60b849c748498036000474c87f10fde38240e081b31eba3af40a786371d1617c43068f031e6e109c238cf031ee2000474c83550aa20d0c29f8e21043211c40ff8d38900f0e6cb284801869a0cfc15145ed8cd218cc3de86648bd31ab4309846a8bc71fac3f687cd108d176e3f587ed152108160ab82048b7b2e745d482fb1731115600b940488370be419243d9870e08221e9d10124f244da1dac2ff064904061ae94dc81bb0d84476402b8eb6538a013c84d1d45008e2af8ee326de35ba00dc0270036008c08881390262289c01585870202347428d850f0836090c2de855f08aa16b44aa895724ee226c06e8aff0e6a0ed206ec0230272289c098801b020200ac2c38d1d0a36106c12185bd0abe16b44ab889b01ba0f4c1ec9271016a138439a8dc28b7b009c5268a5f149e29141c485a5892a16c44b089092c75106e080801b1a3a146c0118139144e04c401585a50836293c4e185bb892a52ea2d2c0230272289c2c3855f2a7a008c09c8a270abe04c400d810101ba00ac08883d307b22b1c5a487350a1e13841eb80b512ae226c93883b48203008c09c8a27003600ac1eb895502022c1a1ebc4990b61040601180dd0202090c00d81390056009c098895712c2226c484884d12be344c448802714ee2aec524838906ba0ec2080caa300450376011801b02623762015ca27004e03744b98a9d020215dc42740238046009c0158d31144e12642d8895512c249f44848a0313aa44dc52d89ed04862792015c0230036009c0a08d1d14762c42011c01b004e008c68e850d0a16289c0a0802b16b216c2015ce2d147d008e4ea801b004e008c5788595070e34740158a27028216946fe8b4307ab15741e4402b8a2e16f458640239a3a006c0118a270a2e16f450540238b22347401580230206006c01385a70282169408785791bfa4ab41ea851b1c5a396c51f85ad12aa49dc1eb8243148d0f5601385e307aa17b4424878d1e3e39c42758f8089cf484c242923286931214923401b81ba139c00d8d1d0b7e16ec2da88c3069220b200dca1909ce009c06e85e90bb617b451381010036213c3a389730282200457c8aff1c5a1c5c353979b15d5200606e897314663a844ea401b944e139c0808027165e282c00d81411bfa167c2908d188037139c0808a2d004e280c3f680dd0056006c088813112e62a7406b89cf1002201c2bd849906c2284c2d889e512ae258444d890914ca23b44f989fb04b2224c15389ed05d626b251dc0dd1bb63bb2273ca551a3a04e42df8a3b1a3a03741ea89d50d82139c93d8a7188f248b252aca71004e289c52a814115ba2b0451d4add8afe2244b994ac19582289a52aca270262295451d8ac18b12346a542d277263d29c65138a85166a009c5828ceb149a04c47b18a70950b2a14551c1311b9d2a16513802702822a1451983631b210ed61da8117004e00ac00d83d307b22bc45828aff0fd615dc27080b501aa3c4408e95db15ba0dac56088931545375e2cd88269a3712642d78b5992aa49dc68d4ac7958e2d626b7c3611a2d346e0138a032d0228ea689c027140628b417d89f29a230e844164027849a009a563d101158d340e41f8ea29653157c2d74a8f872e2a3a591c30926792c7e1c98f4a960f49dc1eb4aa7906a4462509c8d714252a9641f8eba951f0c24a564a65ad3a2862523ca1313ca259c51949ddab9e06cc0e091a8921f070c0df8fce88bf0e6c414441b94be440452343d7947644044f64027804e0f5c1e9846b13ba11b2013c13f144e299451f8a650bc6176c013824f0cc9009e2f485db0d56117c532923b07aa485c1e991ff0836176c01580230036009c123824f121e05d48c88a8e88bf299422f8e6b1549117e33f8a650bc6176c59186650cc2075441f845f00092a965528693160d29961ea83d3087a0f541e98aa70875117e1e9924508be29948354aa7965217a42ed86ab154e3bec2f485db0d56178cbca87c7163d2ca62f185db0f9a2c7e12786629577297c594934515752ad680b81b3232d2a9e09f8499144d29960ff8aa694a7107c58f4a3f892212545834a1f8afe1cd473449859ade0a8a2dccffd1e2640321a0d2c12a1d03761a08a27093203721a0cd131a22037606e8f171dd2582468e85b91a3615c4776834125dd16e62dc8f171df23ba43598a27143e26145518a451d8a29924c2c5b112c224244ab9281130a28fc44d83d707a62ad496d8a52956b0f5c1e992db14ed28fe6818a3f156a296e1c3963a943f037478b8ee907ae0f4c23494f11df516e606e8f171df23ba4b0487ed0d66168c09c8a270b72395c6fe8efa8b7316c44ab9281153a16e42bd8a5b130b0ed44c245b9953a155c6eb40dd9e2e3be477496091a3a1acc41180dd0aae16e45138a1f0202213c2bd8dd78b62255c44d8a771bae3bfc9a28a129baf29141b08dd7023d294e2d8895711363bfc9a28a529dff3bfc76d4a77949a2a8c9a28aea81bb1fb454e92ad021e0374aa28b231066289c2d88961121229dc551869315d529de5298a770d26299253bc3871d8a58ec5224a5394a63b1453b4f179dd227742f485db11221aaa789c41b20513be61238ef893bb17a42ed89dd0d553bfe3498a529a37)))) (q (q (ReplayFast.packedGroup 6 0x74471986e51e2907467ab84771e1d07367178f0682d7173c45e4167a91206b202fc05f0099019e36286c11acd0186362894e80bf1f3ca48404d909201340338f1f1c12108479b404d82ce3d7402687ed00be13940b580611d7a07440e98d0f08b6342a030c04d02ce3d740ec806082d71f4c7a740618036059c7ae80611ef218c402f84e500ce3c7c02680011d321fc43f787eb0fda2a346868d0f27fe17c47be85f30c1a3c0c0e688bf229a0abc3b487971f01018603386b304463cda02fc1671eba019c78f804d02d60b747bc862700be247444582d31d7a01840c681d90fda1b3c68742d38a8e153473f85090a021efc169405f9612100c75e805f1cfe39c216ec01b02d6059c7ae80671e3e01340008e990fe21fbc2a387eb0a9a18c40ec8a8d1a1a4ffc2f88f7d0be6183478181cd122e2c2475e8e7f0a121ef416941cd80864bb499084bd0e42057a0b5c1671eba01340ec8d0682cf3d3c704804d02d61efc1698ebd02ce019c78f842309ae18e47bc84771e6d05ae0b380671e3e01342a3854d1f023824211816b1ce21424275897f1a0e073475e416b80ce3c7c704842300023a6401a8f8102ce188c2fd8647079a05143f587ed02d63af41f093e90f32269c18182af05ba453420a8f71117e222c3ad87572642174c6dd868912d10f86211805500023a6401a940c8607019c78f842300023a6401a86230bf61fb418184590ec20f84ab4939502b9116620a875b1b150f860fc8647134e1e6421180011d3200d431185fb079a05143f587610eb255a448b9321291a057c3448267260a3dc2181c7eb0fda36ec3ae8d8885bb000474c87f10fde1fac30896570e8e07e425b84cf0fd23c0a0b5c0011d3217ec0338f1f009a1fb416881cd0846188c6878cf30ed21d74a14956882cf000474c81c11c11019e424801b00ce3e0402687f10fde0d2c1a88f4f02ce05ac7ae863528f6183473886670be23af417482c113ed05ae0b58f37085638220b5c0011d3217ec0b38f4f00ce3e0402685510a7e05ac738830305ba396494884d10c2611bc893430391624c84947896f282e38c475e8f7d029e185c1ab42dd80023a6401f87ef0fd6057c25982671efa1f2c9ef416b9e9e059c0338f81009a000474c976309ee1754a1092911efa396471893270965059e0b38e211e6e3c0c0008e990fe2154429f87eb08b211c42358deb03f217a435741679e0638242138f3680cf01340b58f4e809b38240338167009a3d7416e8303000239dc74c42dd80023a640268f5d00ce059c70482dd261239dc78f42dd809a3e0416e87d71eba3b9c0008e991c1206f475e81db0e06224445f842926423c0c89994c71cb10b760268f5d00ce059c70480011d320b7473b8f1f07c2053c1ab89650c2208dc7b886e11ef10f860b38ee700023a6470481bd1d7a076c32242dd809a3d7403381671dce000474c8e09037a0d0c1a88f7d054a09d46bc8d7119de108c15b81db1e3e3d3c4618e70809b3d3c033804d1f021eec4ea404d8036019c0268ee700023a6470481bd006a1fc41a8854d05ba1f1c7be94b911624a3c3818ebd029e18dc995891085bb006c77389ed00ce059c00087f10fde0d0c1a88985054a35e46b88ad7056a0adc75e8e710c6e5d8c2f88f1f0c1a58c20b3cee70f32059c4ea8f810f3a3df44c28f4e82cf1e6477380010fde0d0c3f587ed06a23d743d093c31e9e3df43c7866b0baa273a033c06702ce3c7c7b782dd1eba0f8427893c287c3382416e8f5d00ce053c0b38f1f06ae000474c8ee7006a06f415785c51efa185c78184291ede190c1a5835107c20b8c278c4f51e9d0f8674097630fba305216ec06702ce3c7c321804d06960d447a786cb2ec60b8a0b3c01b00ce053c3f887ef02ce3d7431b85f1039e0f820b3c3fd00ce3b9c0008e991c1206f401a87ef0a8e0d2c3f683510a9a108c2fd81671ce20b8c40b8e7710e21e6499092a309e2057a0b3c0011d32382403382dd278639da033c2af1dce000474c8e09037a00d41a587ed06a23af417082df1d023c7c8a688bf264252e47be8f4f09e213e40af88550bf63d72026cee700023a6470481bd006a0d2c3f68351009a0abc0b380671d7a0b7c07f80651e3e453445f932129723df47a7885509e259ec7ae4067809a3b9c0008e991c1206f43f887ef0a8e0d2c3f6819700ce018c0d1819d025e3c7c6f783e11eba108c6878cdf07a6323a1f0cee700023a6470481bd06860d44305860d2e7a3df4b18819b84ea33a20b3c34b06a20b8403182e2809b3b9c0008e991c1206f43f887ef0a8e1534026806700c63c7c73881671f02142415b84eb19ee361c0cd9631084637bc3068f5c82cf019c78f8e0900023a643f887ef0fda19046f7878f0f7a1e6473b8f5c809b01347c0816706073c7c1818f4e82cf01347c08ebd1dce000474c8e09037a1fc43f68167118a0f8410d8e3d044a1b7c7bc41679d7a18bc0268f811dce000474c8e09037a00d43f787ed26463d3c0b38f7d297222c494783e128c239c427c8e3d0f2e089431c8f7882cf1fac3f687b10cd651044ea84b71e06059c7ae404d9dce000474c8e09037a00d475e804d28e201d2035c2e700d50a1e3f7834b0fda0d4417082df0c660a1a4c2c0010fde0d0c3f58351130927b60008e990fde1fac13382751efa1f1cb4449858c162614b4449e58f3a) (q (ReplayFast.packedGroup 6 0x170ca69421f8bbe0c3412c85e10baa087a278c37d2dca1ccc977869b02e5037e31c92ef0cea037a26bc77b1e1112f633a863b02e512ce2368f6d000911c61b1972688b715642d6445982521146b01888d1d5910368ee9259056a468a201c4a30b0a13ba1f2c97709d6522a1f0c79322da1e3200dc01b2d710f1600d8d2c8787006cbbb43578036533a1a8c01b2e610d2e00d95628687006cb82431780365682181c01b0e510c0600d964485bb006ca1842bf8036592a15dc01b293d0a1e00d8d7684f3006ca0742758036570a124c01b290d08fe00d8e968447006cab24221803639ea10fc01b26f1074e00d8f6883a3006c3bf41cf803610320e6c01b2a95072e00d9540835b006c983419b80364e9a0cac01b2791063e00d93bc82ef006c9bb40df8036037a0b9c01b0be100b600d802c82d70f341f240758b3e1de4413406b80d6430c23c921e80d711dc23e90ae80bf0c3499e404d878e1e52021c04d00861fac3f685bf13710146251856329d1010e021816b00ea014402f80011d0a3b342fd81bf02e63c2c0bb93e912de4c848998e4b298e3d1ca5c80351be9010e0b5807500a2017c778930900023a140218ecd037e17ec3f787eb1e1605dc30393e904ce01ac4b792ed097a12dc3a786111e7e4f4479141778fde151c3f6854d0f324a8c1804173a61201d20b5c05100ea4c2432397971e1501d602881d300be014403a8647000250ea03ac00102d601d473c416b800206fc0dc8e7480eb06fc0da8e9e80d73b3413a8f4680a30144026805f00ea37d40008ddd1bce0d0c1a887cd270a26140e782a51c063784143827500d62794702407580a2013403a83c70bc501d60008e8500a2013402f8075039e06bc01a816b02e6063c0ca819b035a3b840bb8eb8835b00d40c7819503360d441a582e100020d0c1528ecd1d5609d415a8d6c83373b7475b8f7b26ce4eec381419586960d4474082df00d5063e01a8ecd1e8e3c2ca5c8055276d05dea5c88b326cd05ce028804d0fd61fb43e0817682d723c4028804d00be1fac3f681770c6a530403a81cf0fe21fbc3da865f1bde4ae42728ecd1e8e3d244ca8eaa80eb4e1433487c100ea05ac0b988f1084e114c778417380020d441a182a51d9a3d1c0de819a82d700047424075a70a3c8a035c7b513a901460008e8900be3b440268df9037a00d40288eaf00a601ac0b581731eb601d445f932129723d6479384271e763bcc3e182dc82e73abc0008e89006a3b440de87ef06961fb41a88e810c7e399416f82b30f1e1e643d684511eb101ae02f80511d5e00040ed8ed11d1237e40de834b06a222447ad806b1d02399416f94a880d7017c0b98ed080a3006c0008e891bf200d476881bd0fe21fbc0a7818f1cca014440b887125da4c84a5c8f271eb201ac1ab93bd03a101ae0008e890c2e184477996191ea501466fc818f02d601444ba8ef280a3053c1ab8ed11cca01440008e89006a06f430b8f59297201ac45c418f831e3dbc27b8f3a831f3b440b5817382e600047448ed106860d440c794c7054a3d6413a8be0831f00047448ed106860d4415195751c9905ce6fc8f0f00aa3bcc7098e1700023a240de8f2702cf25349da8d4a80e3014c0d6405f809a00043f6822300be17ec2fa819503963a3202fc303009a073402f816700e2088c1f0818f0806014c1578001043e05cc4b7896d12e24c849c982e7078a0884a6d8e94844300043f687b904921e442728b091cfa00d413c41738fd61fb40b9421f844601340e6805f02ce01c418183e108061fac3f6821f12de05ce0b991ee843f08fc10f8223009a073402f8167080618940a393210442523211fc04d039a017c0b3807104460c0c1f0818f08060afc31282eb0fd61fb45898b0f0eba0f0c32b8ae912da0d8c1d7928f11fe574c239421f809a073402f816700e2088c18183e1031e100c15d82bf0c4a0bac3f087eb0fda1bd43ac87650cae36e46dd8d0f12da1f1418b928f1b9a3dcc6ce8473043e0d8c9d183ae844301340e6805f02ce01c4111830307c2063c20182bb057e0bac3f087eb0fda08846dd8d0f078636741b183af11fe240494084591a7a08fc6af81e70d72372c447445983c61a24b73888e8443189400087e10eba195c4b68971251e0b9c23986c903ce3cb47488dcb006a057c4b4887906ca0882201cea90dca3ad21f0c0010376070473a418f8606088c038804d00be07340b380010fd61fb41f08e911d6a0f0c2fd8053031e1e6442343e18606088c038804d07c2088c0e686e51d510f86000805307c21b9400243e18fd61fb42fd818f02e71e640b943038446013402f81cd02ce37c43728e0084931ee4124422380be37e402f804d00e2073475781671eae000474481b3006a526c71a4071809a017c038822285bb1fbc3f586170edd0b4eb75890082cf1fac3f683c3108e176c3cc87c50f72059a0cac0010bf617dc74941678fda065447886db0436059c1698ded1be211e46ea419580021fc43f6863b0dae086c111816705a638146ee8dd51bc218842fd8059036a0652169c2d30bf600d40e0830312da0b7494784731d510c0e8f786570c423ae216ec96d12e24a3c173847310f238a2169c0011cea3a4c74a81bb08e64ecc718416780023a247578f5b1c6a18b402c8df90366059a111cf3b03a737d42158f22839b33ec02f9309039a) (ReplayFast.packedGroup 6 0x16643d984a90a0613744b888f114ce284c1218a6289bb0e0c1c484dd01fa2b923d9c9cb0bba006401485ef02a6053406b87470f652246175836102a605341d8968512021c2c44d9603016a4a1444887b392e20aaa25fc70b12dd0a4e17580e913960a4c209830d0ef21ee43d984bf15c60e0c0748599139600640148ef512ee282c06b8a02897f15ac175859906c2177400c80291dea25dc1fd80d7140625341c486272d0a25fc25f920692ff2c543438aa8929b2c943438ab68e930bac2b589f7146e0e0c50f894c852728bc07489cb0bba006401485ef052603563a480d5250a2242149c2eb06c2054c0a682930f1625c4478897f07625a14480870b11362c64155497185d60dd450989e0852715ac17583ab108e28dc1c4894d06ea0a4c14a8971250a5e3c55449778ada25da4b8c56506c205341d8976f11960594480889b2c0602d4501915903fe2ac23aec89b12e11d2e2b583610766181caee4459906e549a16fc3750f1903a651782df139604e4014802102060d840a18a29138e286c4e883870b221d743a5955511961b2413388ff12020394074927d113611623aeca2905d60bd43ae89f68e9715ac1b08a27136e1d2c3fc4a2786c22424aaa89d0943f0dd450c4a13ae322542448c891111a5692501c153029a412216fca2f05be166c4e585e5003200a40a9814d082620dca7e81391406284c4158a2727fa28b406b8a1f055528b62b685c0944f272c16f88370b3653f409c8a2f08261dbc50fc3750ad625fc50cd78f13c1284e19d8413140620dc2cd94fd12fe1dbc1758361003200a40a9814d0b8215b406b961b0555280e41b859b14265c345014a13803200a40a6851901ae1ec2501c76f003200a40a9814d0a321f2c70c47b18f7e1ec415446d7894610d232bc30b0dad0b7e5178a370cae104c16f82eb139605342b597352c46181e38589010c0e0aa23c6c153029a0a9448982a285bf195c20985e5029e008401485ef02a61e343cb830d0ede0cec16f8139020521961c483610ad621924a6c38914051e3632b84130f1a272c1b08a1b0272137451b83b111fe49dc4a64a0b95663d145904a0386c2054c0a6856b2d0a554c3134865ad0a4984313478d829e0c3443246579396280c51485ef0bca1e340a7865705d6219643282e48caf28dc1c48a0b0cae2cfa505ca37071217bc2f2878d06c2053c0a9814d0ad6282cb4286270e161c6405a8ad105560cec09c95a894170e2432b4a07921235ba501c9cb14062d145728b5501ba23fc93e940102722a02501c389140e35bc47f927714064b3c8388ade940f28a417a8ae315be1d6ca8e4a0396763c4457049fb8ea6230a4f9c3ab284927b61ba821893cb0bb44eac36328d61fe24e7c55d13730d8c17d8e1f1215269e9718fe691e30444478499581d6583a4c2c139144525fe1c3838314d525b61bb896c92ef166428585c092eb15742d64971ac0625be05a928492db054c0a680d1055525961ae835f1535253e3df8ec0929b3c444fb491d8f4e245e992832491e31fb41d392bc911b223450a48c58afe3872461c3b1264a1ea245fc0190052287a45ec58b06da499a459c1df2741228640d86e30b5d22664488b5315b21c74599489191222b3c38b8ad691231c643908b30911b27bc05f89ca90cb053c010802902a6040cb1a810690ab0bb4192484987060e1455e477f906e29fa26ec38707122a02209c13d09ba00a409e8139027e104c010885513de28544e589ff13a20d9c28c8849070e040c50d859110ca135c4fb877f01d61b22432c9ff13a20e1c4e58a2f13de053c0a98a372d9257ac79c89f70ea60ba41ce83d313d1215609c813f027a104c41b89ef145e272c4ff89d1146e0e1cb6494de909315b42cc85c0907715b428c85c089bb104c4f78a2f2d9a272a209c5e50bba0064010802909ba1464289851d01b65294209883b140e27bc09e89cb017e212442a90ef084e43aa42ac41d084243b2424cfad1f5610647d7483b89ba146450a44dd827a27bc00c802901aa205c26e89cb142a02fc41e85710bca008409f969d13fe22641c3927d0b8243cc2c1859902524c0423c90f089bb20f42b887351fd2137240bc13913a11fa687f91388fc31cd4b1047a18abe15ac5a7883d16ad1e562cf96c08eff27bc17689fe8edf00640148153029a0a94151873d01ad1d9608787eb06fe4af23aec5e5029e17bc0a982df05ca0e843c6475791fe14a49a9474f909a4bba3a5ca2913de1c645174729ab2e0c92382c2ed28691c0e124934a8dc30bb496c46df8926499236bc19326791b2e07582f10ec20e3494b46c9ab1a049a33ec7e30ac623da246c3ff091907ce0f9867c8d5f4dbc22d4689a67249fc89b41a7834e3efa335c0df1055199e2c2845a8cbf1e1c3c181728caf4b3c4508d6e8c8b0d8ca5983b2819f0dfc2bf80ce8b5716242ac88652539131625185ab228a1312317c59b10760e6c415462786c237cc6b7462191364a04b564607816a51122fbc57f29e2421c278970a8beb226c9409603254e1fe22f8c83306f220322f4d27d226d178e2cd85711056037c41645dba41a44da21ac565017e390a0b3c42702cd085e01a81b300a610d49ce420f841e085c1ac45cf8ada447c2e085430e9613722e2c6330e0a05ca2e1c59b0db51546a7d822a8a9b203429c854110564af411f453f80ee))) (q (ReplayFast.packedGroup 6 0x164c0c189bd1382270c940897d124e0c1457a84990dda0efc5948a4a877f19fc3a58aa10d222bec1bf857f0ede29aa182c3bb08262bec182813d14950c160a8814d2b1e254433f89ed1541060e88094df157e060c5364239a25e3fac0d99170828728dc36081428307053c0a894088287050c4ff9681138a24241c496d5029e053411c91af22ca0c9418281b103050c16b6a89ff07125a044e28909028608e412286a72c764d8c09e8aae8473050c4ff884d047204f44484239a4ea27fa0c1d63b150d050eb6a85e50bba092c33183bf0fd608e41be8a610286060c18292bc94c308e4125814f029a46bc8b2925f036a2a4c2499246877f17942ee8663029e053442391af22ca497c0da89d8845b077c11643b987720efc95e4a4180ee226240bd52f1d7e490421490168e9705440a68a968d4f22443a583b28307060c0a8814d102d060e2f585dd02a2054c35386ab0fd609340a18243049622fc54f8a8915162904088838506c2060c530883307662a6447f92772a210fd60a781532bc50c160d7814f029a0fd41828e86958f35cc8bb8ae722612b060a7814d13b92af60a7814d235a458c0d9902c957706c48d44ab7a3c645dc0da91309567468c8ac81b320412ac62b38644954f053c0a691af22ca06cc817469786da53bc34b91aa93bb2774ae791230376457a338c691250500a6acd80bb016e02d41d988ff0abe042c3f186072bba09c43858277111e5dbc338802895471fb41d092bc953f043c1bd92bc953b0bfc6ff4a9b86ea45b23a4c3a50e912a5e1bd82188ebb1fac1e3875c952b0c0c2bc81ad2c412a4641f837305b92a362bd8810950350cca8c8826869705b41a542db85b60b5c1ac4a7b8146015c4284437886e022a53bc77504c20b8a16ac7d905aa1f7a535c37f2ea1041e14c945e802f005c009810694cf18c430781d50cc929961b697190ff51d5e1c3963b0eae5e3a531c36126e1297e2cf877910620e944154a5585f62532527c3632b3129361c99508857f0c3415f420f8002083a4cac38d132900ae2c4802a94930444aec4425884a2a52446c379111908e61be82388b8b054c2e247e18aee1f82523c397164529161868e0e8e7f15ec39f45c984f6172213cc34704f1135e41b84d694871a74a3e4a3f80023772137c36504dd23ee0ff88fa94770dbcb564a33828e5392158c9070561044e19696a6804b044c0124a2d86ce4a7a15fc39d057d28a61a7972c944f084cba04a1f86ca5ba250dc35d2a9d006600c967294330004a394a1586da56b213ac30d04e90d561be95b684f30d5413c4a0fa4ee537a505c59f26aa07cc32f4a038b3e27de1b9839b0cd5271e13087088cd720d43358aa692ff20c46fd49718aba2eaa4b7c39b1072549a245c3850a5214b424588e9125e0c9ca1b494d9ca216b2465c5e912a9178e41985e2917f1facb4f4899807622d40ae489186be0d84521488d82a60534a8143058bca177418247058ea61c1236ec6dd2a21219617682552de920b62c39372847305440a68238902f0df410c47b38abe0d84bab47a186c2566a3c6c2eb06491dbebc688be8ebb0ee4a8a92bc8e970e241c28ac88e93166c41644cb8996451a26ec39d05d10eee66c841284731a9410c4143867605440a681430431060e5458a6114822a5c0f48a928287090c12585eb0bca08e41dd8381029e05340c184dd027a050c55f8a8b14da02743628fa30adb426c0d9908c828717942ee814f029a008435287ff106620f44e581430cc60d847df83b306462404501889b016a0b7c50744dd829e053426e856d14ce298453d86c50932464c72e90128c0f1574322456d93d20e04285d137013a49f447f83b3064e584a26ecabf14da2bd404e86c5093242ea1ccc4991d890b867e981b52005050e0a18a8a85bf0d842b4811c85271b0cada41e9893a3b120c1c3bb074e19fc1c081310272272c1cc818306c20ecc47f890724ee249cb408b4f0f420eda0c1cb011e822bd20a1c67f15323d04a8f8a9715261a9401040e9aca6543a06bc71f0e26174a06ac36f05e60ec2014c079028603544fb89c713c200a412589d881ab053c0a691152d2245ca014c17d030607a2010c019005203a4010850b01ae035444685130a1622642ee85ef0e8e16fc87d40d5945e03a4010850b0a261ecc2b6402181d2272c0108293145e0b7c06a814f02a6053426e88650f1a181c19d82e10f1628da303c14d0c0e284c54f460786c20e0cb4d86072d09137626e862794520bd44fb44dd829e054c0a6878d067657ec170878b09ba1d2a2b6c5dd003200a42f7814d01ae567a06aca2f052603a44e585dd003200a42f780d485bf28bc14980e91396177400c80290bde0354517802105be272a149c41300421dbc1ba89cb145e15ac50c8387102d008607489cb05261d4c3138413061a28bc4fb838308260c341758361003200a4010968501ae1c2c2b64627939603a41758361027228bc4e88a29070e5554465968512022854385875c85270a4c07489cb145e2244209830d05d60d8400c80290042035c2b6870b052a1f14b428f7f1f020e0495e456d8826054c0a682ab06761164209830d0e910086209856b0b320d84010856d09521cf4b1086210a0602d498589010c4e1dfcb4d8ae4912328bc07489cb0bba006401485ef01aa272c0748a2f11220e141c3829305d6) (q (ReplayFast.packedGroup 6 0x50e439e84b8801b1c0c32c865b0c6618dc318861d0f321f343e787c10cbe0f34313888d001a45ac8ed90e923ae051c37a80c5236609dc33540c5828e180c062890d0d6e05aa13bd4391bbe12e413391d5096e17f43378948801b1f343e787c1111a196432d86330c6e18c43cc85ef233a468487186f507c609dc8bd88491bbe12e4829919b096e00e42fe866f0e4a261c4c7816b2636003406145ef8f9a1f3c33581b70f9a1f3c3e0888d0cb618cc3cc901f1f620f8c15a8ff50eba17ba446c637233e47640db901c8ebb50e486b821129b1189e3e787cd0e0618dc3ae862722d621267eb81bd2235189e31886370f9a1d74313919c8edf0bcc5ff475d8f9e1f3438186310eba06dc335901b0c4f196c2ea86272ae11d763e787cd0e06196c2ea866b2ae21f3c3e686310c4e475a335c66b1fca06cc894466b836206dc7e3465f8c6a18dc38187cf0cbe1d748b381bd222e196c3358631230a378c8c186e322fd197e3ae86350e061f3c335865b0c62197c0db81b3224a378c8de86e3236d1d7631a86370e061f3c335865b0c62401c7f08fd303623f0c6f190050dc63ffa335c7c10f9e1f3438186590cb618cc31b86350f3219ac8b38fd3230e462487081bd07c6445c8bc89430972377ca4e466b8f821f3c38186330c6218d43cc865f0eba06c40db900920163eb47e183e30cd63fc23aec6350f9a1f3c8dc466b8cb6189c86b465fa37e06dc8034627878e1964121862710620182313c6590c8e189c335865f0eb91d96483892711fe49dc1c485890aba2284303475da4ea5a046398363138204f46ae897d1b6a1264936465f8c4e19ac32c865e8cd7189c32c86310c8e19ac6cd86c10eba32c4a6f89c112fa090c37586911a651d7640981391b32212c9b1466b8cb2191c96a8d530d864c7c1e989c1196225f4377849902723662313c6590c6618c43b786271b3a366c3b2898b0aba32c42c58d7d0b5e34cc4aa927d048644dc6a946278ede196431986310cd6262c3ae85870c4e0d8c2ae8e631afa4dcc64c83850486327a313c75d0b0e18cc318898b0cb2191c65f86271aba49b4b3191368c4f19643198631131632fc1c387030c6e5e043e786270bde363c1728d7b01c20be41ae86c88cd71dbc32c8dbb06c619ac6db855d0b0e35f49b98d3d070a090c6af466b8cb219ac09c8cc08cd719643358dba8edf1964319863109321d943ae8dbb1b6e04e4660866b8d1219ac6af475d8cb218cc31b863113161d2c6da8cbb08e20e1c2ca868911fe356c93e9781024e1f3c31380e10eb91d966ce874b1b31117e41c845e8ebb0b942f7474b906e375a381c65b0cb22e7a353d6810d821264a23466b9832197e93a82431a75189e32c865b0c6618c431a86470f9a1f04313883d1062197c6db8d0f09323b3c482890712fa249c37883b70cfe157c5358c748cbf5a0436089c1138a25f448486ef1d9e126468446278c4e197c6868cbf1d9e262c47f8dbb24ee5a0232fc62707060d8c1d98907124e197c4c58837197615741db465f86c649d460c46278706189c6868363076649d447f8d0f24fa1044a008d068c4f0e0c1798ecf11fe49f4a0085950c4e049cb9f8dae8c4f0d8c93a85950d9203842828db1106e3a846d645f78d1e2ac22f7c65917dd17ae45b815e8043008454a45e580422a422f1c0210cd5177601089f689e3008450144bd8042282a245c0210e05104e01084bc87eb008432f40df8042037a1e2c02109e10f0e01085f6877f00842f1421f8042087a043c021010d006e010801a877700841e243b980420f0a1a8c02106a10d0e010974c862f00841a1430380420c5a180c02106050b760108300857f008416e42bb80420afa13ac021057509260108274847f0084124420f804208fa0e9c02103a5074601081d0839f00840e741cd804207320e5c021039506b601081ac833700840cd4177804205da0b9c02102e500b6010802c820f083c0ba40498092041a0c1c6cf1c7d054e2fd8a4082a315742c3849525fe242a0a7c779131505368ad814d234a06cc811414d838206d47ed40218bd617942ee814f029a0084123824d0db2054c0c18151154e1aa455e86e3156a00120c1c1530bd6179401082470db2093c54486c51eee3de41dc4153878e00820a8c02106e61d720a1c9092c45008601089fe80531a440c140218052050c51789d106c60e1c1df8a23027a00820a1c029028617ac2f281531446054436c8243074a1d9444889d1139612642af8d9682a3050c0148153144605444f489d106b71264362809d09165c4a0a8c14f02a20e9411e41538bd617942ee83bb1066054c36c82450cc62b044ec415390660eec6ed874922862a8c313832511fe49f44f4913713a100a60a18029130a23c41bc837f074e05440a98111117e0d6c2c3849907ea27a44e583850abe4dca1fac499029a091400289e113b2055c4f74029930a28bc0a1855d0052278430c8305860a26d21dfc55d2aae0eca014c5a711e20d6c1d381110fda17ac2f285dd0bde054c0fc824306f60d5c36c89cb13de25ccaff884f07ea21240144305924e0eda0c1c4990aba4a0a0a1c305030628dc0a1813d07125a0493a89c3138a0d7c1b1835d124e242419282eb077e3d041db867f0ab21d2c554971b12ca1cd44b643bf9696223456a4305830628dcb6c89ca830728dc0a196d50d82) (ReplayFast.packedGroup 6 0x121a076c58b01d918be76084f909fa48822b0c1430c5e2cb42b08b1c8c5f15642ad8b1681db04341e783d10fc6157447b895712e903460a18a25139a03b42ac855d142e28c41bf80d1145625fcb7c8a3906531c0c50040d18262050c51280ed0ab2285c2ad8a110aba28c41bf89d3065227c4068955a8653050c51280ed0aba28c419483cd0c5e28e441a8a010a6f0e1c17d835d0762122e483892707ad0ca60a18a2501da156450b855b14221574518837f0e7e0f2c1e694f1210e257c34c872d13e205cc19489d30c5e28e429b876113f2122c31d9221099e47e229bc143144a0f441e68739128e23ac36589f90f12122c31d922e8653050c51280ed0aba28c43cc84e52c8228e429b8133140103b60a18a25079a0f440768753065103b60a18a25079a0f4407683298e724b7c4ac8fe681db050c512858501da28c43378a39065220c4515876113f220c451588351402050c5128331111a0bac17d8a1713e209649ea466f828628942c287e51396100e09889d28653050c512858507a20f34b2089d306520e8442489f88653050c51288290d660b8e171814309322892171c3cd079e397c24340ed81da27e40a18a250b0a0f441e6866f09de03ac15b89d30266269c50040ed85c61f8c0a18a250b0a0f441e782af080627443f18143144a1744007800b07a217341e7812301da04cc44a85ad283e28044cb89570652269c3b692810f3a1fe2337c14312da2892201c143130a2892171c7e3028628942c283cb07a20f343378769145627e44ec8a17116e27c41bb830d05c603842018941126e130c26080b50e165362171c25902862894171839f1396274a4ecc143144a19bc515858511b627c41b489d92e6e28024e5c3d1079e272a4ecc143144a1f8c2c283d1079e04cc4e8c9d313970434a0f433187a20f3c2d6833112aa0cac1948930934f15741b183308e07126438149958aba269c485498f87960f441e78f011dfa507a198c3d1079e25341988333283d261e0988a7c8bbb15dc2ee4985879a0f442c292e892db4b7c4ac85ac92cb168c0b543fb918a011c73983fb0c2629aa4aec7cb0fa220324a4c01329991c961868724911b15641bf857f07960f4422d8957126e597c26142c18e160b02337c66f06622232490c13314f119be3f283d1079a0f3c2c7875b2969050e09f8143140112fe225817288034a0444d9603097e3f120a1c143141204e44e9866f08020d841c38949286e24824a4c3cb079a194424b842c928718c44ae4401880228aa450c743123110062008a110ade0f441e6813913a6228451c84d7112227e42898a1d12671644424492da6ca13ba486c83d1d451c0e2c983cd079e1c0a45bc3cb07a24a7439093ac90870e141c38a688a6f22dc5154401827a050c504849b121a16544868123089e10042df89cd121a0d842b48387021a0f441e78f350a6d122604e848888031004508892d14b2210c6a68a5c925b28c46a689330b2a24b2499c7e5147124b62b48361070e04341e883cf0a6d13261d283be8803050c20084c90fc60d8c1c3810d07a20f3c2ca853688030f2c1e78a7314ea28f424d8400921b04e44e941438272050a29bd4370a6d23c695a82fb2e3122de1c4888d143910d638e8434911b0f441e6858f10831d6cb1e92ce898f0964aeb414393a6050c2638d4d108112261e683cf0b2a122409448419472050c446884111422802451c90914b52286b6c866e911b04fc0a1884314223a8c3378a0113c60dac93a47038e065a02421c597079a0f3c24994df0e071b0449645998d1e19122b9c9bd29bd13262b5856714a1123e347958e88031a3c2004143899228745188143145604fc5008573091e285a2b9c3cb07a21c5c2b193ad1d61123e5008a310fc604341e883cf027a27342b5859511f254844da868f1f8a28443859648828715cc4218a01091e28e42cb810d0e061f8c1e883cf028614da2b9c48f1472166426385c10b2e1f8c263810d07a20f3c2ab856f0ae614dc47c8a11139a228c4da813f14025bbcba3845d2471123e26388372a4e0e9424789ea899313245188703111922462cd88370b8122363f18591021a0f441e7853711f222bc4e1940113f2135ca6f8a3889931324515487587a20f34424c0eb09de251c45794008f7f1d841c680eb1da5132651884c90e0715ac337c13d139918be33788752ef5132608685910fc60f441e683cf11ee23e44808941136a13b43a9875b147218bc5008363070e5e42263c10d0a3a144428b8a1d1456285c2c8899513f2131c51885630991131e2c8810d07a20f3438184ed12824b7c26389bf0aca27341bf867d2ef628e2381c7530eb628e44198f088cfb0e841df44c987960f441e787e30e2e3ecc49944c7879e0f4433e8a310ae224dc1e5870309821f94385871d147217c44f8448f879e0434263859507a21f8c47b85670aae19f404e83cd0b8215142cd9137115621a424786cf164e4df459b44c7914e44da160c4c70a561322084c3790e6e042210bc2c1042d1d768f19029036e46a2214c4292412107491444298852108c8fc47518ea216f2392c2591c211c0e1e783d111ed19be29585290eb613b232fc36f1305196e34c81728c4f1bbc4bc950e8bdf0bd41788bde8bc720cc2b887cb0f7e203419d811887c72f9c1768c0884ef0d7cbab416b87360dcc2bd85e2818b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5baa252c8310e6625cc4f68ec0855b02e443085d30e1e12943ac87e681e30dfc41890872d6e0afc39382750eee5e02008c0f1055a00424f6c77104e927ae36293e68f672dbc3d98c3693d31a8434d817293c70d8cb46955493c3255c4b0968d140d276e34986ec93b30d9c08f42ef8bb24a5216ac7d905aa0bbc3ef49d390ba252a4e8c65305fa1eaa4e6c1c31fbd272e105821106b1269e3e082a881af264406b493b870e24ea003c00714f5035e00380d688a3001c22845cb800e172a4ccc00726bd265e00396b49323001cb52498f800e28ca008c00700212186003886090a3001c428494b800e252a2e9c0070ba5258e003896290bb001c42e4857800e215a4c6c6510f5126262b789878a3a22424c2c3db098114c694087e32dde14c49cc497586c60e141d689010fc65e3c34881df24aa14c6298826e92db255c4b0968d289d00a61b6802892830f9c292975c87c3541c1f0493d86d2499a49dc383195121b6329828305fa21b249cca8f2ece291a49ac95125363bba48dc595123524861be83be92371b1404e913725121b7a103d70f0d2602149a2832f2b46081a479c38924e64d42475cea311e6246245bc32305c9228e1c4835f24e644023b2c765267121d686692e308b5206e1c293728edb18e43f59475118213ec75d82592cb91ce624887238d9e5d2a2e8c4990b9b1b04ba545c7893235f20b7c16f0549160602b8091079f226c94083ce88c30e4424c809d1ae90f461c3973b226d0f3e003836f0ad6580c08f93c5014600e4a3743cd8b2e0e541ae83b311fe49dc40d927d2b2a11f473143cb8eca588a199cacd1ebd0cae45389bd1e7259bc3a980e1151d050e1b189ae81a3194424b926c80170faca9c4007800e2804068800b06c216042af810b07a20f3ca0f833326e103462c38580800f001c09b89d2800f002c2c0855f000e11843f18a30801f2424b934007800e0eac091800b022e050c0a04007800e003c2bb80d109e22802068c8a31471003e00781231146002c08b814311d5003e00385810b16048c451800b0abe045c0a183cd08c2263c7a68f1d08660504293896f1471001e00388b7024628ac005811702865be40a04007801616042af84610656162c2d689571136047449b8955127e22dc3f988a30ba20f442e683cd01a221d439c876d132226344c480072d3a285a003c00b0b02157c2e883cb001e001c1e885c701861c8c26040d19146002c2c0855f079a2d1c0688b3d106255f475d898f1e3a3d3421990fc916f002c2c0855f0f3222dc23081231146045c0a185211e9a23ae0a08835147122de09188a3001616042af8117028611840a08a390aee0f2c41a88291e02133c7a648a3801616042af83d1079e1f940858589283d227639e9648901315dc0bb8808912b1cf46f4488da6ae0ce2068cb2b15a61604005969d017e227449c80d091171df43b981729093220ca3a484384c209d2414c373106a20323c2c3a10f0a20ba257c4af2af11dae2ca809d0e511d5636283912a251c0e1bd8120856b168415a46cb906201d4a78863b06fe20c403a82bf0cea0f0a337c63b0db1011e02388c481bf207c06f45618c161824535448987ce14f423544038ab60eda194c69114c908ee1b193728017273409d800b06521602068c3cb07a215642614047808e531ca668a6a8017050c512800b145603442ac8403142d074e2cf95c707421e2c1bf810f22da0964a5682e9053618f411d89192a5a074a201c9cd0276100c50084ad091227c424c835d1cc216c2198c59f074e0ad60e6812e81a3273409d8a0101a2158451c833105d60bd417f89db13f21e2c1d082b50cae52b44e988432e55158624483318b0e0cc2244c2fb13e103460688a1c85c70e0c4a642b5874e1e2caea40ed8aba0becb8c890a801727340688143001628e40768489056a2ce44b78af6856b1f8c2ae82b515de118449042b592de15743f183d1079e0b8c15a8a6e85c71de42ae898b0d660b8a244cb4112de2bf2076c0ed1682261c1c38143169a12642d8848912aa2b1497984110d661582076c0ed0b03050c51240ed81da100a171c58705c515861e683cf0b0e121a230c3d1079e0ad6086858b283d002e00588311471002e15a837f0afe050c72a8dfb00162d445938adb166e15647518ab906ca118409d8b0288c3050c5a893f102622a0a005d0870e160dfc6fd82b502860f2c1e8964108c2002c59c8b2b163629e42ac84c11d4624f44518aaa8017421ca78837f1bf615fc72a87eb021e002c2cf83fb1d062314258933a88c30dfc6fd82b502861b2c23085590ac22ce42c08af688c30dfc6fd86cb210e1c2c0a183cb07a2130449a92f308c201d44b786b315ee161c3374461a10e1c2c1e883cb06fe37ec36584c1126e255cb2081431672126423046cb962e2cac57685818b3e05aa230cef714f10ad61bf814307960f3c15a883116a2156c24e86cb166e4db433f858108c11b2e2ad83cb07a20f3c2c084610cfe29ac38584c1228a16c22c0c9230b010ad6227837f0afe050ca7890871bf619fc38587550ac20ad4b20800b14f22ce42c5898e856b113c2b0814307960f441e78b51166e130424e891b1275002e39386110f3217441e5800b0b9a0f343bc952700ea0e94209822128ba47dc8f9917923ea1dac4ae89992362222c15a81b9273919be1e683cf0932) (ReplayFast.packedGroup 6 0x43d431181bf049e4fe45409196939b2e3c89b8bd6919b04dc05345cb8926233229fc2eb139912262ba8488820f185408344c5806214fa168c5850989017602e85ca853b0b440d2428b853a0a2a3f3c8310fcd28be1ba8a2e94b3161c2e3475187561d4216bc2d72619292e1ae8a7a8caf0e7432b421f873a087a310c36f0c411536418854c91f71f8c47d42b186be0ac2262c55909891b261c386c88b9718b42e540d587060352387c5590e1d28f61c28389070e32924a6c55d06c6253239cc55f06c22532053c499014d089e114847d044d1a561bc81cb1019105634796ee814f1a5439c8415014e162c5e7855b0b5e0f7e4aa9277159d029e39c80a716f90f761ef83dd13a51ce634a8415014e1ce451e855b07a6309251ec4150d2a029c51e873893b70d746cb4739970e2e4c2ad8738882b1a5420a89db1496162c53e85af12ae4a045e788a917b1276e4ed8bcf14971a541ad841493b7292c34a8415070e162c2ad85af12aa49f409380e112c22424979859f13b61de453086c717921acc42a8445178e121cabe83fd1529276e070855b0b5e25844848bd72d7a2f1c2ad85af12c224244ed878b07421e34a5649db97ae16bc4b0890913b62f22525c695082a156c51ec09d2e2510560538b87014e10545be47238b0e499a20ac695014e10541c2855b0e1b29645c846cd92c2242456446078d1e181a20ac6950b3e029c27286cd14c2571c2c386b3055e156c2d789611212256c4be895525e623541c28b8f088a4f2c243881b076a1944193841504511b362c3855b0b5e2584484895b12fa2e0442a86c510362dfc19286ed06c20bd433f8b5b171e15fcbc646958d2a2f2a363c83100e91a560538694832b043c1d0878b0b3e571c3f6825922da033406384fb032a18f407f8a2a8d2b30045c184bb8ab608ee1c88a788187300460589671769029e52580c30e4604c451e84e50476156c5b089e717b62f640858587088a1f94ba5916f1eaa1b1c366895512ae24c444d92810df249c4b7795c9014e1a5425d870c84770e142ad85870e7208ec6214a3d8ab6161c7aa89572502299451e8b61091e2f6251ec55b147a2afc5ba4a6589ca29945b08bd701062f62532c55b0b0e3d547a8896112122992391c1310e452b261c2963a8e472b240618acd179e2dac612855f0e452b465d7934516c12b3656480c30ab6161c7aa895524ee2b34567d68117b52b362ad85870e7228f45bb4ac99592292e2c3813101862f3c5258b6a93d33b043c1878712e60e9c528811106fa0d544f4880b154615dc33d94d52b620a3410c4ac98ab6161c7aa8f5112c224240988a51018629945b08bc901ba2f5a532ca6513b628f45b94a65947a2d924edc2f50649233636289da8e1b23344a540c38262161c6008b671592302c1b7926681071f8c08584450b0e156c5328f5512aa255c498889b25023ab4b01890b1f8a020c05380c30e1a4c6c2534ac99802156c5e58ac9163e3032564cbcb16ce30042c3855b14a230247aa895712b6226c4be9345176a1b14562c24b0dde194c5ce4ac18d263b1a55fc14f0d66050a55ec35f13592aee927910095730bd45e44ab7aeb22ac642c873b02e505e618188c4808b05e402288c4955f1ee43e8850481fb03f419c42d1a902103c168850494eb156c53a4aab8d863742330c5fb10e515862b08660842f18b410b4aa982fa426a553c90f20512a8e36d88c12a4912c628284ff280e12a42584aa1942e2e7a54fc55b0ab236fa54cc59f2b8d2a5e21f843b0c1a4e9254ac53b0a112a462038068808314ec29c8040951300145448fe3036645a2544c1bd225919ae3358a89037a06dc88d466b8cd645aa0dccab7152206e40df91228ebb1d744e68fef037645da549c005152606fc0d8918e9527471c0da916895232aec8af4a8ba97a13fa2a8c17d0aa12a263358fd6950f14ec2f7924309fd138e0ce80ff09c52a0e2c48b9294fb15742ad8d6094f70da41b38c6e94f3027451b4a75893a2c7a477c8ef13850ade3d182b70f55232e46583b6940f18fc319843e8c57207c31547458e8a281a539c4a909fe0194a0e45338a66116a537c57b06a129b638b95dc8c57290c1fa43e58c560f92534c2750979299664a902a92275924489965a94c3167c41894fc9413157c2ac8c6a8efb143c3be8a0894bb0fbc2364a5986c620b2528c83114fd278e4ab89611212278a525c55f147b0d8440d4a39870e5af251bc58b2e2117ae37a85ea946320bc45f863d03d61b621f1ca3107c62fb2518c3e3146128ce07f80f7005928c65fc82fb17b916e62bf877d0b720f12263c30d098d17be29d945287c717bc1f14a2f869a4da2515c25905d11a76351869d02e5280e501802c944b41b486291a32042456492981b326b127364e6875c94471cdc48c4a1d88d63a9c237428b80020a2a50bd533084a3a3c8f84a118aba156c61149f997fa0bb45f544b18a7612c473447738cb219740b945b98ee61eb44fc4429885216e2505d54d1485282625483011116281e1f692dc940706549ba4a018ab2156c60d49ff98064a7460549f993d229aa162c2f70589201ea199519100d218ebc392b68ba7101c21d40db90c6174a00fc01f0026036a26ec19f09b927de19184d493e31acc71f49ef84da2ef23f3c733041d1d6610797808e1f0d7c9b84201a5ca0d741c281df0402)) (q (ReplayFast.packedGroup 6 0x4ce447f8901120a29b493e889b1e521e044648c1b023a0bac185815508022e8460e86530b22071c0938129009e2c5e0518450962b2bfc5f88383162a2ee4bc7856b027a2daa58ac2430d122f3a588cafb16122c4409c8b7b0d0e04f45ad4b1184862c42589c71905f65a1a588c363278a26dc484933902722df2587cb6516e6500441b952916dd2c361c3978f2de6158c5f184ad18352c263478567070e1912582c8372a512bee603813d16ce2c0c6008687176a090c2fbc91b1795123e3bc874a826b123c57d8c3d181a309462185f7070e04d45c94afb891e2bec09e8c3a95f7123c57d813d180d2bee2478afb027a307a57ec13d17a9123e57e8c3d181a30945bb8c43091e26dc484813908e22e4a57ecafd1846302c5ba8c3b07120d84b878bc3160a2c1e09c8b90960b165c4798b0184862f6257ecafd180e30045b3848f0d0e26ac5da8b01160704e45c14b01a4ee090ca888bca95fb0e2457d8c1f16d615acbc78bb915fa2bfe09c8b8695fb0d8c2cb88f304862f3a57dc68f0ace0e2432248a984862f0a416cc3b1152301a39cc3830e7108be18488390ef64fcc117867b10592be61d0882f27220ba257bc25902da0dd43c04af58ef6262c6c7863d04b204441d087ed09f52bc62bb87432ced2bbe24c925a95db0e343b08ed295d749fc55e4ae9a7e6363c4e68a4495cf4efc154438f915a270c1c74ae586be2b8e24e8d96954b0e844664aa3861657ea466c37d04b256c439248bf86ea50aa416c8c10db218f452340198f12006222ac371020a115412c8309049e59d2399c70b0aee20a22a6c7d10f9e4542248c3750fda20c439b8ebb0e661a6c2a6423b892208ea392c25907420c2c3924781a502226cae6416d8fda0dd4a1581ed02da0b7419c4725a596072c3c481992679020e12c839f022222fc0f683752b62020a353c35d02ae59fc19a827c8b731cdc39240c3954a1cdcb154083861a1cdcad7967103a20b74a56407b810601ec06188cd180212642dc855f0ab228445b58c1b0262297c2568b8718422f8c1c397832d7916e624c80c3119a300404186a716d604c45c3858b070e16bc4b089092c7616e2353c4990186233460083611b2e2e1c7a88bf1070620b22dcc243177101ee0618c25154616244668c010f02157c2ac8b6b18360dfc2568be306ba01ec39a936d0a1e19fc36093310d4e4a345dc864705d616e43ed407b81862a8c3c0855f16d6156460d84ad17c6020c0988b87119a30042d38c212da623fc93b807b1ece2fc23c0c0c30f012b8647f963a9547030c5088781919a174460044e38aba5e3a07bc781073a043c1bb830d043e096442c8aa309c651b40b980f7057658dcb2a802d054a07c41454acf8d8256d2566c84f140927de32891c68af320fc72a40c38932030c0418131026e3d4457089f70b0e3d7c4ab896111364a04484857914be2b345718ae506be2b3a572cb5f01ba2eca571cb6711ae2ed2570c55b15c2090c2e88b7711ae2f12567d345159d2b865b3858715bf3d7c4ab824311362b769a28bb495b35d541db4ad5894224c2061cad90932030c4668b830ab6020c1218b7b06be1a4c2c385af26e6256c1c1897d15aa2e0256dc35f2e1e0cbc2014ad9818623345c18b930ab6174255fd63b16f5218e09d8b5a81872afc46684990b16156c04185af12b625844be890913ee030c52f824510c60e1cb1d8bc1076a2e52431cc09176a218c5ce4ad7848a2e7256ad2f915312b4e5af8a5b16cd030e2ad858b0b5e258448489572502030c52d841517852b3e5668b6711da2d92566cbc1268a2dca55fc8cd0b16020c4b38c0d1ebe25844848a5b141f090c5e2496792ce283c4aa49f78486020a466c247010515e62bc88cc92cf162c7af4677893216ba2bcc55b0b5e259c4ab972316e90c6e1c4963a83570e749e041218afe53c4441869480f749dc93e837f0fd60e740878813048659bca878f39109a091407086b30ea653c484392bf110618440ce81ab04621aaca2b8677063601ec0d68579024212b419e89f695470c34a2b4a95ad2a322a53cc97d2599218e34992cc80531b14014481590c653da391c38b02fa5c22367cbf904aa2f9a2abc589249e2052201d345010a589a099c4912f31029e2018c788107020c5e781330106029c36781370a52155c29684990d8a176c66284f119851b3e04180a7119604dc5c341338106029c5e78aab0abe0f4c5c3813316d512ee367937a88075be463b4041880a0102041c499014e04ec04184bb0806029c09b8ca3188a0dbc3914083814e04ec053808312de12ec20181370ab629e454185ae94f3156c4ab9281163e29e2041c0a7027612ec20180a7026e139454a8b5b01062e4254accd5189a1a3c2c3865e8977029c20184bb17b204ec2ad858b0b5e255c940848f16c129f65c894ef16f529ee2fd842310e529e6628848f19ad299646384fe939b18f40d448cd96be123c5e145418d1e1a4c5e144038a82100c05347a397b644dc5c94403826e100a2eec6c517b5100e2ad85dd12aa100a311c6c11949177693b927d0bba44dc8808b928bbb2df47b18bda8a83124446680a712de16c44aa895924fa219c4e688350b3e0e6c415923909ea486c27c910d0f061d4c2788541223218e42ee977912de0dcc3f584e5154651d42eb867b2f2a1d341ac870b051a0a3c3d387a3000a) (q (ReplayFast.packedGroup 6 0x23fc93e838707560a0c6188a990f161a3c2ca812701c2124a141cbe505f60dfc5df8131171a296c48088df11fe49f41c3955b016a164409380e10d1e59941418c290e7e06b40ce86df14d638ac396823f04ea4afa36fc8df25ca19fc353870485071c7414187048d1f2efc301cd8317a9159e29c812e89874bdcb3644a586be225a249c237048a22da022c37f0afe53d4022446395d644da222c36311e50f7632992cd08fa1baa193c7ff2c55079e1ee84c282ff0d84252412b84ba05ca054c6c50926111434785670fc604342ca83910dbe23a4495892f064e07940f38923250223dc45788dd08c6520c3fe812b045600f430186f7015205fc0c089d2834f175430a8609034d05be12c837d0f1208fc0e5816e95970e84b6e4a079b520bec69049fb8ca627ea35ec0bf0d7927361d0933d295a273441749e985f63bba216c42d00aa275e42b956c8d7b1c7443246b78d7a1adc4cb468385f632e2339d6a91b01111e22386b90d06079c339460babee182c3314999894610d20a5c2ff19d905260a4814b111d26065ad80eb16c924961b7836d16bd246e1b4836f16c5227e25194cb21990ebe17f83ae912f225ca7943418d860d0244bd58715790efe1bc83be8ed32d943b48b6e901344dc5d7440386d6077c201476b96e61d6c5b74193873a064c18881d12db51a863508c0c8beb0dbc2fa42f385e62fe23a4cbab05e62fea370c23f1e111aae3f284a31f6e4b3a30fcea5177515a609e8b60894b5a7417c861e88a340ac22842d3870a0bb412a82d315790f0e0988b70871f56743b5419ba8021b0c1c74135826a04dc0cd8135183e2e3448d8287848e2f52042c5690d26021209ac19b180e307c09a83c30e921aac0988b7106c21db41be883112fe168c760897329fa0a1c2528c290eee2fdc5f294752d8a1b823b6d27518790a1e1d389731d820444b02828713d21db23a4c19b180e30e41e1819b183e1d24121849310122f523a4c98112120ed43a448098d8a4adc3a4c24b174d1aae5c6891b04862f521e1c19b183e2efc34983c302621aac5b843c3826a066c60f8c07177e1d244048b8d028215fca788e5511062f941e1867512364cc45ea8c3d2a524fcc6188acb17ed20264188781a66230f23a4c19b180e2efc60f820716e204c45c6891b17aa30e45df8693180e2e3452d890512fa124c9668705848a2e9a2e5c23f105d066e09f819a899309b45e2419b826a066c26485cb176a30045e5826d027a2d9a2e5c4c90b962f3c5dc8d8315fd172e26485cb175e246c09c8b7a8b97132409e820716c22b24482897d0b9513262648c01176a1a4c09e8b670d5715a404244c989921aac66c8be3107a04e45c3813d0d36309426b9529074a04645f8870518391aae09c813d099220f43a4820716f61aac2fb88ff178a49f426b9529176650045de4749827204f4264879916b61aac47f927d0bee2ddc26b8b0e8bef04f434d44c9827a13242fb86dd97724cc461245f78d3617da355c3872da22b4a34dd27526620d845af45f7978a081c5bb44c9899220cc3a4837906fe1acc36886d30bee30845b58be305f60c944808905113625f4b4e8c1b101205dc33f86ab0c261bb424b911f0a2e303a2fbc83309920de4249824506461d448e8419b827a090c0cd8c010bee2c0a0cdc243026a1a6c66c883d290a1cd40cd8c1b179e2dac5f183850db91a6e1258243026a1e04419869b1066225c44f8925133204e45c74999870a5a044e2890907660ed41b08b5c924b04e45c9489f9236225e5b096d917b51e061258243026a0df42b8880d25de066c385867f174230845e782ff076a194c482890312fa219c37587a50d661b0c3a98dd718491b761ae96ca8d430f4c5e5448787fa121a34dcc252db22daa305c37d0d42182c40842df8caa0b7a321c59711e510a619181ab06410f162148b9e85bf19445d4419b826a066c1e282de87e717ec8f7803b19e90f162b896e5078a0df46fd92ef0d362034308813904861b741f988970a3a1dcc21f8a070fba190c175824b0f0120b60029013038248f23c0c9dd105a2e7236ec243027215c41e28cd906fa4bbc406824b0dba14741aa46dd8dba205c3e38e3716151b765ff8bcd170a30645f08b9f05f21b722f1cb67180602fc5ef42df826a066c1be857125de19fc125824302720b7c2f18781105b0c9447f927d24ee5a043d145e39796547c5ed42df85be1e04a8f8c4105fe2eb21aac4410c6a10ea16fcbcb17ae0bfc5cb406d809e01b20cdc135027a0df42b8883325de084c406870b077e0d141aa84c90336166c1258a811a9a0b7c66c8dfb0bc61f1c4168fbf12362de216fc321113e249415183e306422b1c16f90a722ee3fbc8e88b5d16f2275c5cc80bb016e0164048849b1331249605a82df86422b1c5ce8b5d17522e6c06e92b105bd227e5638b96905b2f2c5b08bc9178e1b845e8478192362e0a042c085268a227c4928462826b1e0460f8c3b026a20b45df868702762dc2416c24d02691e0609f813488032ecc0be8b94826b04d461d8b071816308c2008bc30a822b6c09e8b748803308c121891b17b104d657d8135183e20b44db890926722f545848b8d02622dc43438243177d04d657d813516222c5426b8c2115fe0e1c2008bb92f1e2c342b58b6a88030e1c5068363027a2dac2b589b917c609641ba8243179e) (ReplayFast.packedGroup 6 0x11b49a083ed097d0e7e2988900871f25cc4c587b5109d0df611b960083b307641914353aeea403a137c26f1939040e0328102863f351c69a8c5f11e235120eed2fb000902ae05593be82df1a941be821903de0d4c1a382430af653443058fbf2a3228c2068c3a106fa4e1c10c81ef02de2734a5689150b3e5d9a057c57f14d60d4414d878903462452013c83106fa1fac1d385a31d821f9c0f780ae803b007409a824301a2204c0138ea3107e288c6038be50b260d742574027803a009c12180d117aa44044e188ad026e44dc5c6402781a2204c00e80270269034609a80d1187a00747518835180d034600e837d03ba0c7c09880d1026a288c35289191d46090c9b6870b1062353c6e38d93190e19cc6c080bf06c2391443240d1863e077409a83c306c2007475183ab109a168c48c870b0d4a090c2bd8c3917aa2fdcace89ad1202241448188df12fa219c0688c1308da11bc30b83eb07ce152c226844b18525b7c35e8c3117ca18ac0e68509080a29ba18fc4ef03ba00741218b8d07560e3c5ea41dd897a0774b0b8c3c83bb12f409a801d02620eac1218b7117aa0d840ee89ad0496564a0eec01d1d460eac426824317aa0e142bd86a50b460eb461c8919073e04443f588ff120a23544be80d1182611b4237861707ce0fac226844b0e9a0c7c16e823f04b2077457c44bd897a00741218b8d070e0d845ea850bab3244da25ec4bd09df007409a8e6d187912f600e84bd1896090c1c3850b18cd12f61d5801d021e30f45c682430b2a2f54362809d1c721ca40ee8a9b2d5512360f98a6e866f15942c784a3259e1aac4de8443126e261496d42cd91064f8a163c30904b25cf433194650c66291a050c0a12b0a08f2156d44b2ea609d200ec01d026e0b1a0c9c19302e5030e189825906e6093c061401d977e007412f8b8d048e180a00ec01d055a0b1c09d82470ded0b1e00e8c06855b32dc09d8c4a80e701cc9f9401d803a2efa140c57b2eb629bc3a086d3077509be0ab8c9284af0de4bc6874e82ef125c24640f186f20e943a08176817b02f4156401d8f021a3c07895c5003a0eac09a86df074a1fac5b88b8d1872044419c80e104ae0de42558c310b1a09bc5fb959d064a0e0c3b088ff1202239449f92e5058e4aa41298c292cda1d0c33f962f048a0c82137c3ab026a12ac61886df030e1484614826f128e242419282452b2509be251858d0672038495484ef0ea60ff41ff898b0cae2a5c60942578672038408586df187215ec5f296f7064a240444d969d1852061c5fb838304aa286c13787530ec202d4760898b1862037c07a80fb100a08020c3c339023715ec07c80f30402044e2d186990d3e0a0c1dd8ec104ea1ffca08401d8d1e04d407895c5003a0eac5108b7117aa2e341c28a51187258ec47f8901120a23544be811304ce1b144f5809b012a3d445fb959d023630a4b3687430cfe592437684971825046e1c2963b11fe23540ef8229030e1c8c482897d12024b9444d85652ede047404080b910a222c408d86850d1a06164c782570559046eb3f86eb0c9a057a089cbd5070a042c51083ab17ca5bdc08d807d010203f41408bf7133e0c7419b8e9d04de05f40c280b713ae379200ec3ab026a15ec166957d06f21a3c07895c50fd62dc46188bd5171a30e4085838502220e9c56488ff12022414472893f25ca25f40898bf72b3a1d842c6833901c2007416392a904a630a41ac966d0d3207da089c8d5074e168c0888bd503be0de42bd87eb04b245b4a96855513d60ce407983ad096a59b43a181130cfe0bacb1743ad843a1e12166c0f12b8a1a3c5b8810b075604d46188bd517ca2e341c282cd05022fdc17683ad1202226cb4e8c29003630e418e86c50ec23b9476c91571dbd0b365ea81df070a2f94618810b2c2e5bdc61c83ad133223fc4828c2911aa25f436293e702270ce407980f917aa1b141d381110af61fac100867f0506044c3768ec1059a125c4028359182654b49be420188da11bc1f7844d0059044e46a86c5045205ecb8f83a70cfe1a6434f82830dda05cc4c5811308f218ec761888e8237226cbb9811b0a5e0802257cbd511e630f2255c4ab0d321a7c53483f50e5e12ba255c57b2eb638ac53787410da612f2008c0b900210a065fb8bd505a62f92137c8df1136047408d827d050214bc0ff81fb04dd0c5e34f8350833f0274362812529f64f9a0bbc72f0eb209d499e81f3033e072a06fc73f0af61fac36886d301be09d418b8177095645244118a8d09c20d3c741414b8756052a3b6c59502511d662bd80df03e608fa37bcd8318cd1b7e1d288312d6e1b7c15f833d0dee09d40f981728def20c4393935c8dbf177c36987588d1f03c44f9414b940e052c6bf42838d321a7c11f40ff90f60222078c135177e0d7c3b6837f02622e345df835f2ab602d40788c3901fe2fdc47688ff1202241493e88df12fa5004618859f05062f946c18bd50d1e4d5436986d114de072c34f84af14d11a3e1bf857f0f061e1c06f8a6903e6124e34f8a6e85070dfc432870b0e3a2a34614867f2c92304c0e9c651092e1bc2078c0f10c0503fe1d08bbf06be0dfc0988b8d2ab6043c61c8a5b11fe49f4141916d092607c40bc819d0d1e30c407f81d28d1f0e1c2c8812701c257ec5518a2b05d627ec5d3449382621a3c5c64283977e04c45c68c3914b6)))) (q (q (ReplayFast.packedGroup 6 0x4dc6064015805600545e3402b8eda00aa06ec3ef066103561f6846c810716243618693245500ae00a813116c5005604180d5039a005408b811100f62f4c5e78ed712aa255c4ac896124ee226c433890900562b4493880dd17b60dd405a8bc9074e096457b816d2b622f64a0d82ab0e4a0bac385950d172d00560988b610986124433d814312ae258444d890924e2037405a801501e61a945e4816d0f1a4daa079c57b06f2168c3f6811117920eb48b683392a5a03ccaf6401586f20e9c08887432cda246434c8bc904b245b4a6c82ab03ee0c2c00a81068cf712442618799075604442d3884f12e63b0431c86f7043a23040a187930cf6255c9408bd915363ac436646f792e63b0431c821d28ea0f0a248c4c30dee2f4a0e6c13116c10356098808316c2020c0e68bd70922050c4b0890901aa2bd43a6cbd90e3f29645d746cd9aca296469440d597922f6406a8a59172e092c5d740cb8166032c058945889873d441b0855f0b0e16b44b089092ade2f221efc957076d07361ef81438abe0eda041c08309860e9c088876d039a01ec0a1813116d62dbc2ad849d0b0a16a44b089090d9a2d7cbbe83b505ea2d744668b648d9b12743664143839a1db426187990756169c42789730d6604c45b5814316e907363b68131039a161c24c86c50e3e2d7c352966d04962db440a8b5c8e3f1264366c6cd0b611c4e2d183a70fda04449968713089a034c15a47138af62192261c7990756169c261884d12be1c4c03d81310ed231dc3a6876b0f122daa389c4c307561e642d3884d06f20e1475187e7101e195e33f8f4089871c7c098876d16ea2ddc1b1858926a2271448489ad05fe092c5ae40838986020a248c379074e1cdc41884911015130e0e684c30b1e04c41c28587050e2dca261c1cd109204c4b9c83850e26318456485870d8a1264482937312fa130c32b48658e8659b42548e8325e921261bc87371062202e405897304ca21220a1c49d028507360e688538aba2146aab9338839b04c43b68b748083053c28a833908da0fac0e6844d26ea07d423780410db11e0607980b28ecb0e1414340838eca169c1d58781107e04c40418768907f15ec35282568ed30e1403d8c25186e2ddc2ad849d0b0a5d7a041c78102621d345b98a23010601ec5b587690ab61e2624e86c30aad1e063c487808fcf1db41d585a70af604c412b8c650cfe2b2448284990d8a4b0a3c4c74d0f1204c42c4973911e51e261bc87370f1204c43f348058b122ee43fec49d1d8d1f9e2c48b6b16be12745604789951a19fc3c2c3851e811d963b287818eda04c45bb476d86c21c4a0f6c1ed26e91d963a681310eca2dd23a7c57514751d362c4836111e51c7e098871f16be228c5bb471f98c61c4e2af86bc8e0b21344af46f79dae255493b802b17b51af62c386ab8932206a347c75b1d9519ce2d3895f0a4248e232bc55f0ab231fa099c133268918ae30c929b1591185e3ba96a28c07318c64093708b1f0e9c248452986be23ca277c70b05a112f61af8bc2895f1cf4b2142878abe298a0fec57b1ca905962b587e315c205940fe976e84df0e1c0bf4007800e04dc003824d04de0a1c003431f800a53fc25942b9a8ea1754968426f971a360c5df426b837641fa003c007180d09a621584c4840b146c07fc3e701fe4df20f1c387267223fc480927d0252160409341e1870e052e2b5978e800f2f9400e8007187503fe225846d2cae1222003c0070296092c09884af0296090c07f838517a903fe0a5832512024a0444d813504964a745b88c2902ca5a1c5899603145a19fc3858c39016a11b49c6943901fe304a0a5c14b05f21c145ea8bbf070a4ce46e089008297001c09a814b048a04c45df832512024a0494e890512fa232446f92e506ba113c3488a1f14261fdc6418c5714ae31f438587130e3e055c3538205040602d401c81e303c24e340448c7110f619544b196f10389052e0988bbf12ea284c6334007800e092c122814a8313077c34887e304d609a447d82b8829756441ae83b311fe240493e8189029637045ea414b86ba56441d988ff24fa052c0c4cd2b226e32720a5c97517a9030633f9340800f001c1219591000e0d741d988ff24fa04d412180c1171a44dc57e40c186ba0ecc4809281113623fc46a927d03f21f8c227970108ae0304ac78fc51d5a580c340868b0e2600e405b8271111e01e4045887b10a2258c42981890d7e08ac04b8b8c8183319c89b8c4a800f04d4227801d04de03040a5831f022e001c64e96f3199d001e1ae83b31206219c47f927d12021f8c08685950eda115c093800719b6351438c950c800f237c97286912de614c469081e1000d0c7e18f89352de6320a137c35d065e0e1c64e8c9304de106c348958881830304257c2f9174d03061ae83b312024a0494e88df25ca04d40608c9d192609bc663869124aa1a9c38580b5271a5c1c65d80ff892e0012060c0c1177e045c1ae87e307662404086845711be4b9447f927d089e0ca43ab86910a5214c409481e1174e001e35382050072001c07f40c186ba1f8c1d98901021a115c47f927d0182165462f8127025210160498057079d03061ae87e307662404086845725024a7446f92e511fe49f41948a130eae1a442948c570a621a9c102812903c200e400380a311120302135c7e32a0a09ac9f582028787) (q (ReplayFast.packedGroup 6 0x2dec3158b90810700542d380830281025e5bb819b16c9020e07280a50b0a034404b816707f612b40418c2f177614a46014083861a169c2bf825706f2395412c8327072219fc2ac8667041225840708909032e020cb1d88051789020e60080831819065e18683790e6e096415286150b721a640e894ad05ca0d1c0cb937506050fee06881670722039405282a1095a0722185cbf12bd63092150c559095d07265f995eb185d059e05280d1002a122a04bc11701ca02942c284e501a200542d3884d12be421c29081c904a206bc86290210ce623148368097054245640b3920707f6011c2278417098907262d3884d12be1122072c0150b4e03940a0419981d626045f8826d1765039600a80a52c7e03442458391021e0de412884c122da0c2c0729729122a03843a98ec904110396185825906f207240cb8199054a0a8c0728302899b3d7c60d44c1872212b4257852b0ab22fcc3df8c2a895f16142d6820912c203ac4848bed14b62eca245c4ad0b0a11265c18b7b17120e143874283977a1a1c61a40a5814a093400a80d1014a0a0c5c58451089111561b581df072204343f18951135626cc4da888f11a621ac1298a152be20472228c55f1195112609d83ed9b063172141c283032a0342141c0a501a2005414183cf849a2dea141c283071729645c8428380f615ec278813b050659b416dc67f09850a0e141855f15562e4a141ca8318a2311c24c8559157508ee2ad823a82130dbc2c59559041216b49738108845f15742af8b7483d315742ac8c2c82df15742af8c4e814b02940b780d1002a08bc5c581e9072230145088c350b3230720f4c58b050630145b781e918390a0e39b963f14d6301461b867f0ffa3072117c0a502de034400a828306b608bc2c583790e6e38545468da70cfe2bba141c283199615744288cb4850732d45118e1519365db42948ccc814b05bc0688015059201ec1ad82db014a2a0c1418499163e206c1b18cd68507157c1a084ad0505029616d80a509320d041c2870c868315742ac8cc885b70de439b8e15151a19fc3c28b9285930054068819517050b062568140814b167c3bc8795113a12a428784af14e613fc985931d01490a3e348836d068102a604e80a88123157c1c8858b041255642d680570122255c940828e83c707840f1428f92a20f3a0b7c01501a205bc9fa428390a6313a117c4611b4905be0ca816e83ef15649b8835f177906562f4895507ad05be5c5816f1706122c99c8b9082df0ddc2d3807b2ab607dc41f86a5123228bc125819505360a840b78b7883ef01ec1bb955b016a12b424c85b112ae258449b890903ee32cc261867f08da29ac1ed82c083ef0e1455f41f5948a5abc6c7822f0a920b6a084c057162e0472072c1f5039500461b5977300fa047401c801081a32f1c07280d1002a2df4141807b179e2f4c2c583131ebe255493e940117920e5c12c84d517b604240fb4283830a07de5ec824d0e3d039600a85a70282005407280d083cf15642e840e596fa162c0868bcb13ce0a0cb1f8bdb0fca07dc03d8bcf17a6156c7af95eb07b23b54a9a8db312ae2f2402b80e50d761ad42748763126e16e446d941f016a2f4422481e683ef2df4141858b179612b45118bd10d5e07da141cbcb1d422f62071d24f2ef5034600a80d116fa038c5ed813b02d72d84073c55f1ec5038e00a80d116fa162c09d8b6101c62f3c199824d175d038e5b0855f002a2df42c58bd701a20dc42d6895701c62f2412c83091e522f6441a8eeb2ef2257c40784550505038e2af801516fa162c2d689572502226c4aa927d13ce0e34a0082092ab22f4c07180e70b3e05ac2288bd885070a0c54740d1802a169c06882c917960a3c5be8bd717b22f442c5836310e90a3e9ee814081a3034403d8bcb17a62df45eb8bcf0b0a3d7c4b0890903ee0ed41258b9681a3169c164883f01a22f2c5be839916c10346352824b123222841bc955b018e22ec14d828f01a205bc5cb42c9893216c44b0890917962df40fbca5b175d00a638591b4802b00540148137179506162bd8578805304dc014801517bd04ce56384cd0eb902e644693b9131501064ab8666805307dc00a813700520104604813116ce157c1db84990d8a256c4be8ac48083161c09b813116ce157c5da8041017204cc60040b9980a157c1db84c307da255c33f8379126e59b45468c030e16128c26083db08d9010609b813116ce2ed41b581df005230242af89fd00f63d445f6838b076e126436283ed12aa255c4ad871311aa226c4be8c0313d608a408e811f0dde19243768095013600e405c864d0d0a0612014c13702622d9c2af89fd0b0e0104602802903f2163c605836f15ea092c1db84990d8a2fb45ce895512ae256c32f838b02fa2354472889b12fa1a2c340822b0452047408f86ef012a026c19a80390c960f3c164876712c6499ca344029826e2ed442480291815010609b858702622d9c2af807b029e29443598c0b076e1264014895b0cbe2ed44be867f049601045ce86cd97fe19ee32a86ee898712643628eda892315d444d92812c063f14ac780b50e1619fc237854b0aea250427043ed981600a45da4331861a1dec4e641f7802a07dc09b813116cd020e5da8393010507de00a8137181a0736880858711dd05b62c384950b51050e5fc902b17e503ce7888bec8057) (ReplayFast.packedGroup 6 0x139413380830b4e148486281f501f2599400582dc84cb0fac236400ba472002c98a8479244107d600c805b09ca169c290812304ce020c10d8791026e0c840ebc1cf09ca169c29092fd0211072627285a70a4a443c91084eb24b1044e0e489250225072650884990b5e255c9408113278a29645dc41139422310c2e88c0a810b2e845ae8085172900661338083048a044c2d3804d00b61394133808303920ce41e3884f06f2075c098801883af044421494990466262a00cc5a7078e090c427833906fa01341d18019069a096412e825b047a005cb198275103e1d0424c81d72cda0b3443f8613151210f455041d78b4e14849c0900f238a463491b9235132643ca00cc37907460444a36835915e208ccb3a898b0032005a0e4c5a7078e2132089c5a700b613941338083078e0914427884d009a15ec1bc83a306720df40e487432cda1cfc45082ad022608f4190834d2ced072619c837d0b460de41d1811103ae51b41ac8a4902620724119869f064e0eec19041d78af60d3412e8a29047a112c369831704e903c62bd825901e259da07acc5914b2314a02dc13700b5028613a898a80b7028402d80f5180a30cc61a90f7186d074e1f3937d08da4c0422585d50d51069e1d19683025d041e1f3937d08da112c17786a90baa18241a140f58b4e213c13380830746048c088821b0b4201ecb0f8f5101f603d4b3282b5020e091419081a709fa52ac0e7d0c520da49648d1840d00ee016431688870321069e2d3884f0211041e133808300f6090c2d384f7048a041c0218527265a15d410080d307de112cb2b92f4820f0fac23696470879016e2d380a1109e04c4133808300b6090c0838c1d05062dba083c0a10b4e213c19c8ec126ae041c084d0c5244211e491c410784ce020c2d380a1109e016c290852507ce090c19c8ec126ae25cc23686d10da60bbc183834280b70ce4760935712e61b441d1821b00f60fd422785f32cca0ad401783f11d820ce427c81230c5e4314836920700b601dc04f888525da2c2c9cb40a18262099c04181a7014230746028b6f040e090c5de40a1834e0de42d3857b014221343828257101a148434c90c50212072a050c1a706f2099c04183a304ca0ce412181070e8659b439f82ad0226262c00b82450642542c0504107834e099c041837904ca04c42d38521039219fc3ff869f0d32041c6198587184e304422d978703a5072612183390b4615ec1bc83a32eb638ac3a0872f03960a0413a801713164e04320823d069a0914190964e820f0ce405c85a30746041cafb843e820f0ce405c85a3074604440b981c904ba041a05cc0650171072612295f92a85041e9c082ab054e041c0eb843e834f0de43f582670106169c03d84ab0af621343828257101a1a640e583a32c3e169c42681a7218a04260849238834f01ec2d3884d0b42044427984f70a4e3a0c21e863103331264061410988fa11e4929863b2441030e90d8349217d029e2549302814b599415a40978a56156c54f87bf17e102462ec85d50f2d020e00a80d1014a020c04b8109014e04ec11780c303322aac51a809116ed06665558c42818716145c98b5b11de576a053c1851ca65be40538199049a030a0ccc1c90cce25540cc92772bb62e4a084c4e503ea041441c839b06260dc409d824f049a5784084822f0286069ca0080eb114e440c940817d080218645d541a797f62d9422a8bb282870e2c5bd410990720e6c126824f027655ac1898e152afa3aec29c867f039e069c5ae8b9508062e8204bc083014a034400a80970212050a0b7c22f1fcd050e0a1839102de04ec126822f068e0cac3479281187e18645e04347946a2ddc0488c4282df0fec09d814302de255416dc6671dae2db20b7c30904b20e5c93e84d50f45050e09d8142821302942728083021204ec117816f114a3f9a0b7c0d1014a020c00a84e5021244dc0b78346839b2e447948b5a821320d424c8672812f020c05280d1002a042404b41c983922e2204bc13b0286025c2af8199872216142d6820912aa03ac93b95db17f9050e5c981cd16b5042604180a501a200540cc82db14220d1c1c88143096e04ec08480eb093227220a1c13b02850d1e2c28b91170e499c1b7886285b7020c05280d1002a04ec0b78391028612dc084940101d649f44aa8fe70a5615745768c3e821327d45fd8b650aba04220a1c48b190208244ab898101d64a040a18bfa82df04ec2c284e50b4e2e3c0b78b9116b63f9c1b7895710ea12445c4419989ca04141b885a7106a0d1c09d8521221e0b6c1e7824d03310f3e1b884e5068e04ec08288350b4e1484887898105b62e1c13683ce85b720d416d880e8917199c2c285ad0aba30b2224c51f0f761ec486b843d08da4c04009950a83eb0dc43f681f487f70f1c4af43d587820f1c8834347906a257a1a0cbed2bd63032072c3772ab5020e05280d1002a020c0728341068e0e142c28ea1050e2dd21a3c3850b0a0f545c8434181ca12b41ad83850b0a0d041e48b9081cb2e0c2308c0a8107020c05280d1002a169c072814083372e0ca008bec81cb06542568b831712043c2ac866712c22aac4848b93064a58fc5c782ff05ea2de45528b8081070294068801501064fd407283910b0a059c0cd84ad032d066e2c2855926e23a8425e4197985a138c5dd4167976a171c60540e59706))) (q (ReplayFast.packedGroup 6 0x27caef8a7f2ad625cc76086d304ea223409882430672005c9c095bd0892042204fc2670106091413380830b4e0444005804b013e04dc12c830d2cb2087c2638249260203d4097826504ce020c088800b0096027c1248259098e0c3410f9659260204dc07a8283158e08dc0cc42838016169c13380830222012c04f824904b2131c186821f2cb24c040fe813701ea04bc32e90d708da4b440cc412fabe60a0c3ae812f262e147c14f82d484cb147c332873b05a904be86b843c81eb2e745ca93311759027e098800b01ea0c5402581fd0246099c041821b025e09943e9817124ae43148ac906d2042181401d8077009e027c442828926422acc0af4289a95608dc910848524a509961338083001603d41898315009607f40b88265050b2774a55828282e3090c86b817110fe11b2141c9dd046e0a0c7d3900d090a40ba141c2832452432c242925e850707048489141090a4592132cb9d175a0f2c5d5417184860e8c08882850522435c0b8946d0d5211b2097c2670106002c07a831304860c5402581fd07460444385873b0e561f2c14a829905121f24a36965702e653440978265082e10fc43b863b144909966408043262e277416640f584ce020c12280f4828b302cb018b66814b0e8c05240f58262099c04182430016012c0fe826701060e8c1568145025e587c29c80f503ea0aac12bc34d067e095a07ac26701060e8c005804b055a051409785830a72587c0fe8c810fae02442d6895701ea1904b41891121ae483c1544145828a099400b9381050509960fe83a301f6599415a82db039e244411e830704ca266a16dc34d067e59c20a2c7df0fae13e40488017028903d6133808301ea08f496894d081eb0d3419f875d01e90ab6005804b03fa1c2c09b83d712ae4a04156858716ee2d9c1c48602855b3f146058c430e92008a07ac2ad01e90b365ce8bad2e6a2eaa156cf2917550aae11e81cf1222004c9078283a8920aa212bd73d2ae507d631883071336482c36a87d9087216ca0a2d3811c35028639d872b0f5a0282055c13710961cdc12b950b0551012e00582670106169c09b804b0156168c079cd8f046e2b2a055c30d04b2090c42583790af6095c12283268097099c0418243026e002c2d380f31c2a02ac0258307071d012e13380832cca03cc19c824506fa02ac098800b1c2a32043f68243026e0e8c08885a703ea0bac3e895ff046658949ec94970882012c15a80b9028907d60058e1519020ce41338083074607d400b950b27020aa4400873b25a208f20fad6651c2a0e8c20882b503ea58940258fbf016a04b607a8d37023a226c1ef40ab84ce020c079833900163854121813702620914236837d2cca435c05581f5002e02e4141812d0f9e269a141d0d725260aa42c382eb0a9a03d45cd8739173907d61d1885908220ad41f88274834f59c4b3a41458b4e147cba18c1717fe0ca45db412d887e10f43e887c32b8103ce1338083048604dc00583a30b4e212c1bc857b04ae1a7c122814501e61f3c33281cf069a0c9a079c2670106169c09b884b0af6095c0798145034e0e8c0058243048a04b409881d305d60a0a0d3c483034e252498a41d38e6e0de419387db069a0974a2587970c8208f20a2c267010609142d38137109615ec12b869906f2090c00581450f9e1dcc12e8326828b169c13380830746002c1218137109615ec12b824501e604b434f867f0e6e0de4098843f08824bf472490d7047a0d34ac28145055604bc05a858305d615340fa83251202241c44d892724e20b6c22d8c7a825b15ec39b83790fd604c43e887cd0a3e0c9c12e825b096a04b4097854508d6435c573412d822204b4b198e83087903ce2d38137109615ec12b869f0d3219fc098800b10b205cc0e982eb0fa21f3cb3380f3055a0c942dd8906855b2824bc58c0c850703cc140c4952e4107d6504978b1a01074e2d38137109615ec12b86990d3e002c42c81731116099c04183a32c3e168412287eb0e6e0de4121813102220c9c1a681cf0fb614548a384f71d06075c5b48bff1832074c01141d7892a285a0e9cb9f0ede2fba0e7c659133618dc11e4145802e4e040ba82aa81e72da45ff8023183102265d98f11178902160798c0c80b74cc45dd401989ce42d2005c089095a002c02d8585003202244af8a110b5a099c0418243048a091c4ad897d0109041e3ae9449158d028e5ae8ba1268a2e52042c6ad09320214089924512e6150435992b71841022600c805b09ca169c29084992471002e00c805b09ca099c04183a30222169c00589731d820ce411986d3111a0f841bc8375011203e429281088113169c2908108801704c41338083048a113c00c805b09ca099c04183a30246044410d85a7001604bc29c85450a8e041c449846f08d6377c044895f26fa4f64292866924a648e4372924c811313942d3852105b6443c862906d204245644ab8057006201dc0a2889b013e221443e88570116022405181c986d6157c08e410789ca099c041821b0f22091c121832108de11ac309810712be4df435481c90bbe4fea083c4e50f22169c29081d68017006402d84e504ce020c2d3800b12be041c121966505ba034c1f780f90a4a4e0a083c00b0032016c272826701061e4412383210486257c091821b0b4e03e429281cf2956042207cc10700ca074a005c01900b6) (q (ReplayFast.packedGroup 6 0x4b40b38a5b178610545dc404d8016169c02640a794fa2e1a04bc07b171630745de88bd18690216042825904ce020c1ce812d00320de43f5807b0016169c0a0810f0afe12b40d5946d0a4207c4090884d012e16141229317118a05e406680af014e393c193915105d62de45ca80d3064a0d7c48393f1124e156426640d398022e746048f5f093a1a4c061ca7912b5025e03d8b8b180a309c2c5838703ed021609680190016169c0a084ad010a030c04b80b881872e1c5c18b81171e1274bbf40b9895e02961c3838d17d9021603d8b8b180a309c2c5893b03ed006600582670106169c00c84ad048e050200cc01904ce020cb32844f0016169c04282470282045c1bb86ff2ab60c0c0ce8245014a149c3349239204202e4215924c814b169c20b80a50a4202e683690c5204213140838297156502965198a90810b006413380830016169c09681410dfe02142908105218a443c12283210512477408394672345021613380832cca169c005812d02820ddcaad83030dfe045c00c844f010a0e94b50859f0da21b4c4158783048a08dc1908107014a149c334906d218a48e48108269249902962cf84070686034c54b408584ce020c12282670106169c005812d0282045c00c844f06420214293866923ba41b4862923920424934144919904d102160058019025a169c0a08267010659941bb955b06060c8437f810f080e021411a8231046e02e40d095070516030c3c7850501ea0a149cd408586422a4408380e117465dc42ac845b12aa49dc052820907b20e3467840198b4e002c00c84ad009b04b40a0401984ce020c12282670106169c0cc808504ce020c0b883a50b4e073c290804d00160de441a811301e205043ac810f0dfe556c0d58175053607c41dc819d145601940f5806b003102161338083048a002c0e7810502e2099c04185a7048e213c0a08321118a59940bc83790af6044c08786ff2ae207ac0f981cb010a068409541cb83e659940bc83a500d2075c11e81cb2b0907ae1d282750466541a0ebc57b0da618fc2049355008e5a0a0e9d743173d073e2d38267010605c42558199848e213a0b8c5a7109a04b613382470105044e2ea85d7092503e623684130879034e06995f881eb5194069c4390c1211b205cc06305ae4c2cb2740a790fe05d42ea8350814b2a5464b4085864e593c1a881a10605012e12c81ab00020a9200bc2670486020a005c2670106090c005804b026e005c098808501720de44bf4085802e04c4048826701060914005813703321614052830d09320212052c267010609140258131002e04dc04881990b0a126408981eb04b22bc2048c55f0ab62daa00bc2670106002c09b804b0e7a0e8c08885a70122005c3f68e152bfe0994119949709be5d749ec9340802f099c04183a30096002c39e80a501220c3400b82eb048a04dc2c380f501a61f3ca2481fd014e091486282891565034e048812d04ce020c005804b014a1cf418680f50912169c09b884b0faa444412280d301f104b613380830746012c005873d014a024418680f50912032c00b8245096e1e641bc895f2cda1cfc34c87b910fe1cc40b982452cca00b40d09151173e1254002900f246a419491b8605006217aa07cc281173d03d613380830016161c18682eb048a04dc3e887d303fa029c069c24502e20a12053c97101e9024613380830016012c12280a5026e1cf41d180a7002e024470a833906fa03e406982d5025a1cc44c5933f0da60c1c1e1412d8e7a1ddc3b8881f078608f443f958481a73854098873d1cde034c86b84d10551034e23691b510fe02d47df8971025902aeb4989568123099c041804b00161cf40538245014a04dc1d185a7012202ac12b81cf09120b544cd9581091a212a055c73d0fbe212c0e9966c8123099c04183a30096002c39e80a5014e005c122851b0122095ca2481cf05525604268846c814f09241f780d32369024613380830746012c005873d014a005c1228575026e169c055884b014e1f5c048817505525614268823d0c821e5c177846c8157099c04183a30096002c39e80a5002e146c12285750b4e0de44af966d0e7e1a6419393cf015621fc1a6825d09a205cc0fa81d7261218ec11e41f59f7e06840fa41d783ae2e7a132c7d1129d005e2ba83ef01a6005cb3484e0849309643c0965903eb599401640a783ea0922052c50f014e0292124d20b0fad066603d8c1d180a2dbc050c2071779012e02582670106090c12380a1026202e603d8587093228442d789572502256c4be86ad02260ce40d385410dda02e490b84852171028609880a10fd6099c041811106f206ac0258499048a091c1218587001631dc2d7895b12fa07ac0cc88310cfe50fa0f5c07b010a1ecc602412f8e7604ba050c04b0b0e099c04181eb048e091424c80a105d604c463b85af12ae258444d8909064a300456e8b66810b16bc4aa895724ee226c04480850145069e5dc8c2312a22daa0ccc8311d75028602580a1067e0d341338083074609240cc8131034e0ce2124c33f069a58ac5359677034e159a050c2670106002c39d87370e5609e40cc80a10eee3b020ccc1370b0e04c4089412f814209d44b940858b0a16bc4b0890912aa49dc0428ecf04ee2ff2084c421243903d62d6896112120c945ce409f8a76523a025c00b04ce020c1d185a70096) (ReplayFast.packedGroup 6 0x87e013807b043e2f4c11d8278843f002c013821f04da2f8c5d8855b15c909b6136835d0ab609c61348d96843f009c005821f01a208ec5f1421f804e087c136c35b179d087e1ae8027070e012c2c5855b043e500c2bf8703016a09b4104883104d209c4277908684e308ec5e8426d8ab60b345eb404b804e002c0258c25181a2fac2ad835d15c5012e013804b12ce3002025c00b00962f8c0d3c35d24e9012e4b38027804e04ec0d3807b17161614013824d0095069e09b8027801601ec0138b8717162e0c5bf8585034e2df47af89611212106c103c24516f1069e013807b17162e1c2ad800b16fe2e0c1ae82d6804f04c40134085856a30da013c5a70282002c013808517be2d8c5f182070147090c5d84085810a30041428b670b0a2b7a050c2431769021603d8243010a2dbc0508278810b090c136827104ee2ee40428c23034e284c4da82f910d60914051408584ee0ce407082690b0a02442d7978512ae308444d808484ef09b42c2849d127a3d7c19989611786242442a8bb32c2e5e145e04271848609b436e85851ebe255c4b0889b12124d145e28389048a04045ca426d8b0a0d740488b6b16be127449e978526e609dc5ba8b7307062ddcb0b8b6482e3106c5d540278302009c0b88c01176a2f2c1368b6682e3009c03d835d05b605c45e989ef04f105c61ae82db004e02442c2807f01af0e141349372810b585c4188ec10ea6286c042407f979e0ccc5d740278122002c12580d7180227f41428bcb16ce2e7424e858514ea24f41b38f5f181a302c4aa895712b625640138447113623244be886718120c8c08f811d0c92274432982fd1fc600e403f80b7132e09ec0e2805310c1035e1258091001601ec1ae82db04e2168c1d380d717a609e45d283850c0e12740bf82f9186a309c0138577064605c430591c681af0d74005858505ba009c15b82c7070a0ecc3d08901120a232424e8a0d18462e84aee80d70c890b760058fe70ea25d5216dc09100f62dac5b78b6105af1614166c49d10350ade15b82c7979e0aee49e8bd8856f0d7440d42b580f62f4c53a827884e30d7413842ad96d62d8453a8b7684e302442c38269103617345ed41e5977a2f147058bc0838f2f3c5b088d7175d06ae4aa9277035644046068b77055a310a0d5c9611212255c5258bcb16c22f6c0d58bd88303020c00a8b7e81af1b9c34087e302165a34138827b10b607140e381e500a6060406b42ad870a0aae1b389572d8e2582150c385043d0a7e4658d5885370d9c2af821e8533207c281409b8b160e1c3414095812a026c4eb429589020264049893110c213a437c84a685235af494d9516851314b414040f78a2a03da142c07b180908062ba820082ef16340bb428386e20b1a140c5950bb509e603d8c1c84eb00044e54269893204d2132ca010269095e50881348107099c041408f8a722a1a046c56314d9000e04780030119038e24e80e284ab10b421842498ca632f20d0c49f0b0a268c0d0423586ce08d2071c58b01c508f63628622846b156405f80ab8b1602ac2d64051817e0142118c5850b1632d210fc58514a908261bf897e83fb0be435341f79b2a199a0b2c38302c907d656a85f483e7157c13b41f18c42255a0e4c6510103157c2c585ad12ae226c0e480b72ee601f4040895910ce256c4be838d13920bc451b8057056e1ea44c8885d0e361c443af86b712961a14374416586c209540b240d385da034a0f5c4870a09075e17e86ef2b721ea20e7c3a105d1072e0ab831e83575a3468b41858eb606120d0c2f10ec226320b2c2ed02c906668a28e4683275a7444d89570a6610d20c2c4990d82155a0bcc35f075d05d61b6867082e330cc3298ba481871a4c24e80c30b51059e17f8a12825f0e0c657412d85ea1e9a095c35f27e1048612c8f24820f0e5434740f790b21de420895ab04e903c61c680eb0f7e14ac10440d381d61b22063c0c7154e3fba063c0c72d1e44c2063c1bd121e457a05cc58b150502be395812e802f213c760400b802e002a04bcb8f0ec22e02042cbf116ca4d145d9404d88fa1ca200cc39d033a28aa005c00b010a006404b404b970e2d6c1998b7a803302bc2c58085009a04b40698167009612b41c381970ab2039406386ff0032099c041978f149e2ef493782a101c2599412c830d29ce00b2025c04d025a12b4057858b010a034c0b38387032e156407280c70dfe0ddc0878019186a012c05c40d3809a04b4057801904ce020c07b80a5010a02bc096804d095a034c2ae858b14b20f245da40d39786302c616835f00bf15649f8404b84ce020c2d3839d04b20c34a3682bb00960a940f8802d033a539c6c7805f01c2212c3a981d10f7a1d749fb81691a4d02be042800b02850226287933e810b099c041800b0032091c042804d2c7e02bc03d976d011203c2057c73714d6043c1bc839d04b20c34152946d0c2a034a044c07b015e041c7af895512c249dc4848a5b01122ef2083c07b06163072078cb8717062dec5c9855b093a09da069c21f061a096439b8379032655ca042c0191c2a061404280d3095a041c1c3858b01e22f143878c2e81e34cc40788bba820f303407acc0301e315647b140d38016029a057c3411809029e5c18b7b26622e4a042c019030a002c9fa40198016006404280979422025c2c28fe712ae25849408909014e))))) (q (q (q (ReplayFast.packedGroup 6 0x15740398c09060a545a061c09b0aba009c06180d701da30cc5b996cd1856244c60a8587092a16bc4f182ab171e0e0c07e8bf881db026c07680c281af00a406b40c3804e01cc1078b668137005c5808c3f00e6302c1c296bd1202241c44d89270136009c0148131186a08bc5ba81ab03ca579200bc0c3002e29645e040178186157400b80730b4e265438c821f137227940988b8b159a2e0210fc0c3033701cc0b2ca591769030e00b813100e6302c61f85371721026e039809b1815005e03985a7045e05945b3819b16e62dd40618b6f0e320bec00b878b13aa2d920b2c0730216075c10f80270052083c4788bc1040605945fc421f8b4e01cc0eb80170ea6292c6058c3f005230d419c8f5101c22fec4a988e711d9083eb668c09180626540a88c0512262ffa101c0fd186507ce07e8c0483cb05b405a965b182d075e03993f48187030c5b34073848e01ca0e9c00b176229645f441c7977a296461a41a18ca6075a039c1a1106a01cc00a80d1004e020c751807b9762360c5bf4073834201cc03d81a1106a009c09d8ea316b62d846c18b5e8237360c5eb407b826e068403d96f912de157c08b8267106a0dcc013824f1a0617942bd880f2df617843bb88290cfe117c38586b328ba088408d86d71712232c5e8407b834201ec039c96500e501ee0d08027106a0dcc407867f00f6130c5be407b8342157c08b88cb076e2f5c4ac8867049e01ea0d0c24d026e06820d5cb75187e064c61641a1827608bc0a1858b11962f642e38bae83372dd44ca8b72830f42f483d84eb215906165e48d83176505de91880050382403a0b8c0bf1745046e5e9811b02e20c3c7df8ba482e32e945de81df06ce055c10188cf11aa1c8c5fa411b87da3122058c57b008a12c44ae81db1f7e33740588c8c81f3500489b8bc881432234760402584120dfcaad80b51d465904843870b014202c45e5401fac820dfcaad8209003e4f6ca788699210e184410787271d4601142bf87eb07424fcc012945d0826088c99d82e501f20c444ae915103a502c689b88ab11b2028e3aa8bb4814332cc04ac49905a101469be83e70a36112c180853c805304c4014801500162d8c0288be914b2028a028c0290016014409b8bde80a300a400a800b004e157c1db85d112c22fac48486df17ce0ed41228b98805304c401480b100a204dc0504051816200a408d809500a204dc6014095823602c401483690aba16140138499076e260c4ab895b0cfe226c940891f12fa3ab4b0187f9007202d405b870b2cd60f6c1f3813713fa2f2c5ff86c507fe19ec0b88095085d05c60bb8929076d046e08d80b1805202c404881710051024652c8090816300a405881718aba05be4b683b6816300a41b4855d0b0a1aac5b0404b8262012c05881370052028652c80a0823704dc5b340b1805215743f9813703560eda025c0290b0a012c2ae8a590ba2283a025c55d07561fcc0d58676805304c4025801b045e2dd41db8961121200a4042c76d17b209140b84029826e302a00dc5a302221394013857b00521b7c00d8831295e25cc2f3954d096a02c419c4029804e2594133811b16ce30242af83671dae064c4ab895b12b2300c44d897d10ce2764af280b5010a2f2c0c383e317da06843b08bff0f4e0f9c0144085804e259424c8c090d8a4adc5ce824b04ce009c0428edb0cfe07fc259411b804e05bc76b895712c2226c484969d10aa066c0c283391856046c5fc419b89321db4bc28bd6830b0bec192416f96e601fe24c9784809704c409b804b00fe302c621822f0ba101fe03f8c0d16ee161476b896112121d9420d8bdb024709145d6407f804e01fc5b3855f1dae2aac4ab895b1796226c4be95e52d3a091405a8c0309321b045ce8735271a1b3203fc38906ba161403f8287020f4cc4048c24316bd01fe1c4858500fe157c360937a80ff23cc5b0404b80fe012c6068c4116ee0becbaa8ed680ff01fc605404b8b4e213427280271d46012c0488b671812157c0c24091812212640f940e38d422e0a04dc35d187e2e4404e809a81af030c06b8995171e278c0b740d7987e2e441c3829a81872d6c5ba89cf16e501fe03f80910712382c61f82ab02dd02465bb8e0b16e502165da82a11781012e0f28bb4804f02140258027048e2f3a013c07304ae232c0134085801601cc02580270b1602145f492670276246a042c04b048e01cc013858b04760aea03fcc43132a3102039c04b048e012c03988350276009c1268269038e027485f407b96c22e5c0c989d10e662f42039c04b048e012c03d80732df2009c2c5813b049a0ab403f808509923092042c265155501ee03d808480e7030c025802700e604ec04840c3804e08ec2ad8bdb01c62f5a039cc25020e3082025c0270b16048c025800b01ae30041428bdf1ebe24f44aa8c0b24fa066c10f8bcb04862ed41998b67018620c403940c381ae3004013858b043e2f2c1218bb50ab630240618ad6843f035c600823b004d035e00580270b16035c10f8be317d20d8c933421f81ae095c013835d04e1035e06b80270016087c5f1855b15ca028a10fc0d7004e012c03d835d043e30741218bb914b6241c4938667183609c40488209184209a4bc2421f84d2156c4ed802681af009c2c5821f01ae095c00580d117c62fa41b182cc81af087c013858b058e162c1ae825701ad) (ReplayFast.packedGroup 6 0xf2c61f407d932a382c60540478276005c6218c41181a273c0988b928043005400b80210276002c5f5824317be4cc45d8402186fe005400b85a7004e04ecaad82430262008403e884d210e53c4269867f00fe011c00a826705f6091419191dc80ff2e0c1ca8f4080fb008400b813b04ce169c42690872a76535436a9362808f4cc45e0402581ea2e0a010c017026204ec6208b930a6e303200ac021026e008400a802517960d7400b927517b50096040802480572dd4b4e8c2c804b00ac012807d005616240108047002901f61c9807f16cd00ae03e80170056008203ec027002e008400a807d004a2ddcb668c2f0aea0e1414882ab1882020c76b8c368107008400a836904ce005c25486210a1e2404aa889f9076101f60128021002a005c0138c4316ee157c03e8081181a0e140418bc51592241c3d0804b124e02d461b965b02da3062041c0170b4e23aa040c137004101f600b802516ee008400a8c2f017e04dc60683850f410106020969c804b04c4010c02116fa0084012808316fe0e4c03e8b5b00ff157c25d407d8b1204ec5c1804786ba23ca012c0250043008402380738aba3d8a023c021008e2f640b580d10b16009c09d8bcb06ba01cc5e886c126624a345d782fb2d9e2f5a039c13b03ce2f2a010c021008f11441e9804700bf005c5bb404787a604ec1ad80170d8a0a7c24c8288808b005c6218beb2a2e3102012c0171725008600b8bda803f28cc28140178016008400b81d30486007a010c01f0042009424c80270dbe005c5b1855f0b0e16bc4b08909064a09143a84025802e04c45bf801f0486008424c801717625e0c52d402180e6005c5ef401f802e060400b80d106b6005c03982c880374cb4287844b0cde528200bc025002e15740b7801f002e006c0484017803e009400b80270dbe008200fc025003e005c0138029008a011cb66805f0aea15743b68bd303e20eda02fc76d17a1011e022855d004a006c4288b60808b007c01480250036005c022802114a21db45e9404596de29445ba4025803601cc5b3801f0b46005c0138029180a1de40a78a5118165b3460187950a1e244c25480fb14c9008600d822f16ea555c042401f83ae006e098801f0fe6009c00d8017004a011401081c704860202022c01f0aba1fcc00d80450486050c1c38047032d01162ae835d008a1af45be40458aba0e1c02280478e425772012c01f0aba1fcc00d80250486050c1c3978f0b0a006c1228b9505f22532012c01f0fe6011c012814308c21d32012c5850aba006c1ae80250d562df2012c0270afa1c0c06496fd002e161400d8387149e03e4093877b01c2280c02f82eb05ca00940d1869d0785017e2ae835d2aae5552023c01f03ee1fcc00d8b8900be090c022c35b17a1007e00d8017003e08240988b9109320e1c1ad8bd9048a2eacbc18100803f04c400f801b06ba01fc03e80270afa006c00b826710620dfc36f82bf25de01143bb80810b3e298436386cb28ba18f4258851512ba011c0dc81db078902065c5835b17a501fe013801b06ba005c736807c803f006c1ae8029003e01f65c881e927e1007e0148585004e15f400d801710620dfc40688c50e1602d400f809506ba2e240698bf2803f099c013801710621b7c272801e80bf0e1c0cb4025874229da00dc131003500863bc859f021e1fb4254932d0a1e13fc225844d14e600840d6863b2e4a556a00dc073004a017c0b2801a80bf01cc02f80731816009600b80250ef2167c013826700e620c41bf8a610d8e297c36582bf1cda18f431880b0804b04c4012819b004a01cc02fcb8308c2090c5e54025802e0094104801a804b01cc00b80251b4608c42d68957250227fa012c02700e620c436f8025019e32d200dc0731815005e03e801704ce01cc604805f16e6157c56c839907c62e3c00d820280bf01f40398c0906ba009c00b826702620dfcaad8b8f016a04342c5838700be1cfc24c835b17ae59940d682431782296c9b988ff120214bc93e88df24de038404086cf063a0f8c13e888f03f6415a02fc131171e01cc604805f1855010644d804080fb01fc06b802700fa005c09885770b46044413380730fda006c5b38c0503e6161c24c855f265a0f8c2d7844d12ae256406e889b10ce579405a954925ea2ffc38595ba81af01f4039813100fe300c0c98b66819f06546aa40a3a26e2f4204dd37d089a026a040c759033a03f203ec07f002e009c2bd8073170627f406b8bb506ca028c602859f019e2d9c2af8193180612a46c18499076e2f2c4ab895b12b20e9444d891f12fa219caf2811f016a02ec05b807d2cb62ffc32881a1010209545f683db140a2a64270880301bd033e2cf8027002e099c03987ed021e0dfc6c184991796033c996873f089629a41fa85e10e5a5924a08856117fe0c741f189f6819f01cc013801706fe556c6c18bcb016a300c38e886d15ad028e03980170b4e05040398b8301e22fb406b858b004e0dfcaad80b501da300c1eb837f2ab6032439f80cf016a2ed45c1895512ae49f446a88df01462f2cb328759005a067407e80e1024e0cb409782fd15ad04be1b2827d02ae2b5a07ed2bf1086073a076c5590332116a06bcb83048606545e540c3870e04ba04dd65b0a1a0f9c2e981ac802f026c2ae801701860dec013955b016a035c7208131171e0d6c1218bd681af)) (q (ReplayFast.packedGroup 6 0x1d2a0fac56b0fc6042c47f81f512010a1e2518840850b20f46fd427d8ae217c213cc69103e109de00e816484e30c543ee426d843e1ab424b924484d3125cb40897924d9099609c814e84af1b0436d84830109050e00e814284ab1c5c2b1899c8483091c0f3423b92f6563a102c4a32c524b842764181809e015485941518b3a1fd2088c1430e2e0442046c01d033605440b282fb0302081409884ad03ee07241c3808c840b08140cd816b003a059412581f10ad65e3c1c2824503cd08d689b80b88017002cac8423180165b0a003c00b000d0076005801c845f002c26d42238016562a110c00b2e01087e0058d3e841f002cae54209801657a2102c00b2b25080e0058cd283fb002c65541fb8016353a0fbc00b171907ce0058aac83e3002c5df41eb801634aa0f4c00b1941079e0058bd483cb002c6b441db801632120ebc00b1b19074e0058d84839f002c6de41cb8016331a0e4c00b1851071e0058da08373002c6b141ad801637120d5c00b1b8d069e0058d428347002c65d41a18016312a0cec00b196d066e0058c068333002c5794197801636aa0cac00b1b3d064e0058d988303002c5f2416f80162fda0b6c00b187905ae0058b7082cb002c61d4151801630e20a7c00b1825050e0058d46826b002c64e412f801634d2095c00b1a8104460058d44820f002c5d340fd8016347a07dc00b19c503d60058cda81e3002c64940ed801633e2073c00b19fd037e0058d2281bb002c63640d78016321a069c00b18f903460058d24819f002c62b40c98016345205fc00b1a4102ee0058c668173002c6ab40b780163342058c00b1b6902ae0058dc88137002c6b5409580163522048c00b1ab502161ff84972431007e3c5801e81071e1cadf40818fde1fc40b9407f801604d202fc83700be01ca03ec00b131204d2039c3a50231017e4f689b080b7126c4d7404b880a049a023d4d1105501161d094b680830e1c1b0850a80531c2c4b5914b2495009e98f89c512123bba011c353004648c42139204804710acba440218b3e0a6200bc775138d00562c8810d0fc6158c44f400b8016005409b8016802b008c00a8b7f01ce008200bc0150042005c2af85d117bd008600a802116c5005e00b8bea8047005c5f58015802a01040148045008e017c12385890abe16b44ab889b2d3a4a04013801700b60204485968d0096008c6018c050e9e302202fc015048e011c2af80450b1216b44ab889b2bca02d4b4e89611212255493b804100be54fc78888551812300c3f08c0480bf005412185890abe16b44b0890917da0c6c5d9404780520114010807300fe2d9a022c0410052011c1b3855f002e2ff45c981370b0e30344fc82e2805300a4022858b021a157c1b38235015616b405d80b701062552022c07d0053162c02080270042005c042805f0abe08d42d68957188630bc94080290aea01143108c36810b162c0138015002e090c023855f06ce08d405585ad016a25545fe8a35178a30bc93e9401186e1f84b2d84991882072460c4081970627845c84041802a01042c480810216157c1b385ad12aa255c44d969d2bca02ec05b808312c224241218247002e02140258f51180a0c6c5de408597060c6c5bd4083a4ee49f43f283952b2a59bca878f3902920a52039c02100e50206020807d8042005403e807f8042041c00a407d848e2d9a039c13716b5010602380730082009c2ba855f002e310c0148c3712263d4460c80b902a216b40f88c408053005400b8ed70052255c5c9928113c625441208c0c80830104023407380fa011c020801506ce157c00b8c371ea22e4c05c80ab0b5a02d44b087e11212310451c807280fb011c00a8243002e3b5c5e2802912c22e4c4848a5b00e7091c60640418082005c6178c37046a3d445c9405b98162fec17680228083005c02040478042017a020c041185d00960d781ca8043011c0128021002a016c2ae93311151016e01285d1008d009601080470276302c2ae81311ec62e0a010c04700424cc400a80210016090c02381a717610086013813106fe008402d80470b1204ec5c18c05072a00949b6850f1ec6126498f86c10d3214b44e095b50efa21a407081ea80b7011c09d8015005201f402d8b8317220e242ae978f04862dea02dc07d008e009c0058021002a0e5402d8073048634bc102807f27e215742d28bc280ff0f2c60b407380fa011c09d8073181501f6014804702760054121807d17064cc45bd407d808e016c010839506fe195c9b6405b808e0054121813b00fa156402d8c0280fb002c03e93f102560d745d8407d80520092023c13b002e30340988b93070e011c621855d00fa5e3c5e2407d84860052023c13b002e303400a8047186e04c45c983870b16002c5f5835d004e00841bf8243178a1264b1d9373120a15644be8c2f01364db460c867f0de219540914047802e04ec606801500522e4c1c3804718861574bc78a0e808f005c0058beb027630340148b93070e0054010837f048623145e280b52c76240448392e511be249c3338c2f26da19fc12281fd1759008600b80210276002c0238be917d62f9c87b8bde808f04c409d804700fa2e3c60483cd187d01f609d804700fa01fc04083892da62a1447f40818276009c6058c05013605445ff407f8b1207a403f835d0712295203fcc0b0b56300a03ec07d1812) (q (ReplayFast.packedGroup 6 0x54c7c78fc91482406430284cf204d054e20f800502a63e320ebd0031f163e6c0a98fc283270a6c0c981d3013610ac14f84cf227642c45208605244d074e0029215215a054c82d41938326108421190b6833331546478cfd0082337a0c9c479000a29ec242923c82df0344a40866902de20b400281930382485424290b6832752047ff818f890a3e720b7c0d1290219a4023816f02ee06067d184771f3505de0e090c908ee42c20b7c0d1290219a40a381c1037a11e478791bb1e1a4894191832105960b3c1ba8359041a1b8c911414788f203ee23e900681a3087474d863d0785011ea408669008e16fc84884792281011ea4081dd008e034423c908881a352040df9125081e0a743f48c10808f52041fc90a308f206fc892401f8496006c035866903da15bc121824d008e3efc7438323064222844ee85bf0b6e211c15f83ad041a07bc1e1846f14ba17542a5801f058e120c05080d101de03ec88b810988f241fa07dc1bb211611e489d40ef9f8611e47c940d181a2039c0da8f9508f23f4a073cfa108f2400a068c1b30382426423c918081430014ba2881d1fa9026e2158108812304140348a0280d7145c1f381930911011e00d8243049a04e4125813d0559006e00e8243049a026c00d86b30142213c023801d06720e3c4c587b726ae10fc048806b2e41028600d86b301360074121824d12e6011e023806382ca066c34481e6808f1b140f4401b803a092c1268047109e006c050820f00c6472c07792328143026c1269577000e2a6c565820d29a201fa031c24b049a083c00d80470136001c1ba8243014201fc0f680628143007419c95ff13164d5c8528479237d018e107801d109e0504aad83030142520403180e708f2442406891be81cf429483e80d1955e088a050c0d10172039c0ce81d3013a2aa200dc24d003a011c427809b000e092c12188230662006c05080d10172039c0ce81d3046a02742a840d1803a05940f3868903ed02860038331067203840cd820f064a07ec47f88d511ca079c083816f02fa0b0c19a822680370934abb807f089e092c1268007003a011c42782430136208c198820f104a5a6440f87ed06ea07e400d94750db213ec33681ef292608648b48fe32142415c8e791c9051a051c03b80310c5a473404585fd0dea22044a5401b808e026c412882304860874126801d109e1fb400383750c6218ec00d820d06b2096c05080910536119c74184651d4e1c0c0a0833909965c82050c43f2e9e10f428a84b51d05024600e82650121006e318824b049a001c00e8047109e090c04d88230662083c41296992946006c0c79169238e3f8c0dd8106803718ec318824b049a001c00e884f0486026c4118331041e2094b4c81f9000a006c54991c7236e29ec7f1401b88da18ec318824b049a001c00e884f0486026c4118331041e207ca5187ed01de1f1421f94e1294a12b42ba93410036110c0bb80e701be033c07e83250b1a07d2023c09b000e0dd412180d129460284799807f01f609641d08a9b2b620834460804681f7405c8358031217e01dc0fc844f0116220445c8f33000e099c1258243049a083ca1991d1031e001455a8158814301fc07d8fa7207a38ec12194a30136001c125824d03f202840c090910416063c54d820f214d06068598421030200c413381992af6352a0ccc1b30382427c865943315d24e920c7c0070496093450c89bb074e062e072814081f7090c04d824d00fe028407d8479201903ee23c824d0486026c050821d2946001c1258f1b01f6050437f84ad0afa062ca19818f03de2a6a0c5d0630062113c0fc8077011621f443882432316062c109945d13ba21e4914418ba0c6528c236846f294a112c20b86d929a618c40dd922881f73c6c04d87ed000e092c121824d1d820e9c19c94550c7213ec16c9493041e470a050d5830c761b6433c846f0afa02840a040d18136001c1ba801d0496090c12681f912e6491c83990d1205e01fc0a080770062113c0f6955b01160c0c43d8479245a520403291af222603ec0c580f101ce1a2406f409b800e0dd400e824b0486093411886db10960a44868902f01a2026c03f81412ab603ec8d7948114e103ee0db81b323da0a5c8b2409b849a007412186db0462212c8688291013602e423c80fb2459026e1268243003a0a4436d82311096434423c922d01f60794b30809a81f70934121824b003a0a4436d823110964344068902f1ef241cc0039481235e05f40d981bb22ca0a54109820b08a6498c45f846d08ba075a068c0e701f6037c068847b088902a60738199032e02e4054819c85c701f4b4b874a85bb528c16dd3a500fa251216bc26505a333f466f8d0d0d12323a166c1b51f990b266468cdd07a63402163c3a1047e28ac45b42bf86422a6c19142bb96fa2e3c04b8e071701070e0e091ba837f06fc7e181c3227506fe0df81bd20050ade1d085ca856b30145c58b6f00822f4a156cb7916ba2e5c0208b9c85370a6c50b842514a50aae21c938485430d2c13a40b78ac62a72058c0b1016d016e1b1805a853f3e3c210905c8537285c14d84270832400a14dcff7084247d214cc507229e375a14ac2310db6497a0d1d26324be1b9c92340a9815206520c9c35526861102058c1db00820792048c1a3032602c434480908523212c11886db248d0a269fd91110c76) (ReplayFast.packedGroup 6 0x92c121824d03f2007c0218013018e00f40018f951f263e0c01d803102a63e842fd89690c4a2264458800900f24a3c9ce818d055e57d41908ca71f2d00c67ce824b00aa4e940c04003807a0934121824b003604f409c801f0086004c20b844f03f200c40029413212e40e40d9807110e221f4990800302b225a41338171216e076406c85bd21cd00c601e801b049a090c125813d0272007c0218013018e105c22781f90062015433193a50c3a014c03b81b30117354484a405380a601de987908480a7105c22781f91bd6014c85584392185014e23b909500a601c4437928f296100c60a98047006240d48198071006a374a018c031009e41fc0298d4b10e221bc43e928f011611cc03c86c51c722de2027c0310bf625a444c88b900120b9c6a54047a13240ec8458071006221c443e9321000605640b8826701b241e201ec01b049a090c125813d0272007c0218013018e105c22781f9008e00f403b804f015a10fc2df89dd007211e482e40ada74a11e40688035015a00e4828949b20bd034623e913c815b06cc23e9184809f013c0029413015a198c9d280d1036645fc242919281a301bc438932102ba0564302826703b216f4a9d91cc80ef00f4027824d0486092c00d813d0272007c0218013008e105c22781f900aa01dc056c0a102dd01de2b7803703f2105c2278077223a41540c7803880ef11f402cd06f22ba06cc01c403d849a090c125801b027a04e400f80430026011c22781f9015a00f402c805520223e3c520847d0c024094ac1902280b3031c02c80ef01cd016602c9010807b006c1268243049604f409c801f0086004c063803d0142015402cd3a51ffe1214809403d849a090c125801b027a04e400f80430026011c05680c7089e07e407d80e71bf23e3c7ec8df71f7e01dc01d805906460c8404582af007a21ec812928f0c52034207dc24d0486092c00d813d0272007c0218013018e0154077d3a5028d031e35181f480ab092c02a40ad849600147e480ef00ab18d422986630d4611b2023c56f089e07e4323802f00663efc74380a106460c8413381b5147e03bc23e8fcd294600f612c86db043a18ec1d083568067113c019800501de11f47e68037a9460874ac1863b097e11ba019c5fb14823e24019815d02b600fc13380d91f0900ce312805911624a3c0c6809d16f100be20b81f9009e00bc01985fb077900ce20b844f03f2001401b8039208a410c1f483eb006611e4823403383f2113c01c8e0d0ade00f4019847d207e413c05685c3043a18ec5058172807b526c82795830dce413201cc04f00ee00c421b8d4a805f191c05081c1037611e4023847d0dce05348904013889e07e43348055018e004c07d81991f7e0c8c1908267055e054c0b0802f009e07040dd8177208500be0da8fbd1f0e01dc0c8808b005e00f401c8fc11f525294907944c8323189402c887b251e064404e8248836b06d47c48077007622d49d44161837e3e3c7e480770076022c44088b902c211f43009025029b560c0a641bf809e063c825817780ee00c40bb418f809e06cc01a905500ee05de1fb808a82a7054c7d090990366422a0a9c1531f2a06d47c94153838209aa084cf9f0856430207dc497002503461128190802719a422781f9000a02840cc8023216a004c2fd8a4120c9004e22781f920ce29042f986010c0a529491d923f00261a94b8b9310818f015433481f90b7e141c9cf89dd0332125c00280c701363e72063c497248217fc328809d19c9026e84b90b720f642f42fd821680ab19a422781f900aa16fc4ee81990136074c07d81d6813703442118421248101563348055018e0664068809b2e41031e05080c70212054c0d984792131054e23c908a821307040dd8108818f03bc07381b508f23e5202ac669018e028402382e101dd011e0239181036644ea023c1c10376445a021c01f003615bc2278139027a092c121824d03f252040c980550086166c1188cad0b7e011c33480c7037e44940e18fe0818f19a4063404783f610fa021c56f0326520402181fb087e16fc914921b0dca48b2021c56f0326520422781f90cd2011c2df804303a6075c0cc80fb885648a2023c6692902113c0fc8047018f074c0eb809b0331011e334948102ee011c063809b0382018491240c781f63e6a02ac243003615bc0c98139027a092c126805502a6031c2cd8669031e32b48518479000a07040de91c6831f089c0c7882c844f11e423b8fa2818f0934121824b0036007c09e813900aa054c021866929021b6c0bb80c7044e107c80c42278db6018423c8fa282ef1b6c416972100c1031e3349481008e11e40bb40438cd252042b785b50b7e148c02180c70646103c19082cb07f20b3c1ba85090a96153c9c4846e82a752040fd843f0b7e089c0a98479000a07049204153a19607048484055a90207e40a981fb087e01542df8226846334445404227a02e11e47d341fba8ca51e40fac3e927d9015620b856f089e01540c9866103bb4c4c00241939d3618f436c867908dd015602a816f08f211dc84590c910e63a6c30090c682df504c83390b700de01dc21b4153a902113c0fc86690332034421084232e4216fc92040d183de054c23c9010803f113c00d8139027a092c121824d03f201ac334801f290203440b781990536064c0eb81dd03df3e7420f8fa083bb)))) (q (q (ReplayFast.packedGroup 6 0x11b4a1c84170972228400d856f08de112ca68820b03da04e409e8243049a004c00480170b7e19548654017821242d2009c4170972152c30d9439027219a45338453006217b401a80c50a3213fc065932f00d20ad420b82570bba0212004c4170aa650e4004801315360afc32a8497238e404465381b7013a463c9208bd72a3216fc99b4013908e1b6c16f81a324821b8c92e40098972154c30d9439018a1464bae8891052e0a2c3ed81d10751000e00d81390496090c12681f9000600240098017089e007c36d802f0caa125c050882d2902121490a402f8db6010c16480470c9e125c0028a4120d1007e20b856f089e166c41b84d711222a042898299003e125c0e9848507fe11fc67082811921007e41b89dc802f004c004801b0006243409c813d0496090c126801705ae007c2cd883709ae2a044ee401f803e027465f8cb12cc2330200fcd531abe31cc93a40178ade113c0fc89870a3a1b6c21f844129020f9c00b80a108fa00cc017801e8067409402c91a6803f0b347ee40178db615bc22781f90086005c0178032802f409401c906e8027002400d8003121a092c121824d0026105c00b4013807a191c09c85ed002600d43a5801f007e0b24023c047191209a464b40478086125c04e862719cd010e11e809d0d82339a01fc043007d00b633295810059010e23e8a890f9e1f4c634403f807e00147e68421227900fe01f8fdd0362406c3e98fea807f06cc8c284212325007e00f82d6807b0b7436d401f8e96018400f40358c6e3a2c332802d8c1a11b200fc01f005a06cc8c28479232500b60239006803f015489e40178036000c3cc856f089e04e409e824b048609340fc807d0a3a031c32c86db00a2290c3b986f3002e00fc06c801f07b6238c21d8545290217043e0802d006a45548f49128806b19ac6f5402d9f6243646f5803d037a437200fc0030cb2014400d813d048601f436d8a430ee60934125856f0a3a031c00b803f01b2002422781f9003e00b43e085c10a8a238c229804308f243ca016c01f00061964028801b027a090c03e86db14861dcc126824b0ade14740638017007e03640408139005a00d42db804f069a0d3c130870711fa014c19e8e830431014e86f8fab007a434a027c003049a090c00d813900fa1474063865901021b6c521824b0ade1dcc00b802d0f6a014409e803f01b2002422781f90e12152c471845300863ec402780550c0a06f4439404f88f2439a021d0d51f5a43940279040807f0dd412e872b0549007e126824b003615bc001851d018e090c03e86db14861dcc00b86f30cb2014404080090f32113c09c813d03f2007c01a87af0f821c042e085450a925344471867f041a0854229835907520abc39580430352014c8069141007a00fc8b3405380a6015401e803f22d5015623c800480a71b6c242804788f2404a021c6db008640040ee85e3008e09cc5f584791349011e7f683e51f69010e36d804303ba00fc24291eb07ca4412021d1b9228200fe0de8273173100d6126824b003615bc001851d018e090c03e86db14861dcc00b86f30cb202040048799089e04e409e81f9005a16dc3da8263006a0abc4e3854b11c6114c01f81a90086011c830913f2382013e0de8038808f011c23c9248808f0f9423c910a808740247dc83e5206100fe01f900908f2405201fc03f007a001423c913e807f465423c9186806b1b6c521877311fa00d422983eb2dda024201ad17d226a00f47fd402d8ade17043ec854929a217140e8820d042a5d9200bc7c9002d007e385801f002f1f3c73385c10a8655e400b8318803f1b6c00f800508fa454a00fc5c9007e22e4173801f00da4004242901a803f5204229866b1fea00e482c40098036000c3cc856f027204f41258243049a002400f948108a618d4009846d11c6014434e84170a3a152c2a286f30b821f3c3da87c12af203640168043008e00d4841803d2125011e83a803d20ed010e847803d213900d68f4885f04f64202016cf991f2e3e948f48f90803f0934121824b003604f409c80030012007c23686a3006211b4a2e8139005a147474580431f3a3e6c7d18f9908320182016c46d027210ec74580431f3d007e12682430496006c09e81390006002430680310db6007c0c08f9c803f090c125801b0006093409e81390012183401886db148624340f6856f003e00d428e865907d61dcc37980470eea1ed444588fd075204142e0806929a200b410682152dad011e3cc804311fa06a415794a7215e1b6c02390cf07ca41f2023c06708ee061a021c6db011600f403b8004807b06cc15640358db60b5c33280610c6e15b2018c2db05c5007e00f90af055642ca00fc421216a0aac85f401388a638dc2364009889e07e400980051f3a40e485b8035038217ec44c815d001222e4173806f082e42d4211851303a6120c88894810135004e2b7844f03f2004ca408193003e060401e803108ee4322018c03103824c4a018c661006100f68589085206e0704027401f803e10ac21090b0803f07bc7cd40138026007c7cf85bf1f4d007e21590c10b7e432a009c153089e07e401880131f2a426402790348027054c3cc81f9003e004a018d08b0dca423484888370db5007e22781f9006a37ac0388871264225a402390a929ae0f9c16840139f263e0c1f98fa08007113c00d8139027a) (q (ReplayFast.packedGroup 6 0x72008c565002100f61b68188807306bc099402d805a167c41b85130b8200b424785130b3e1de429d85ef09fe0194463807d005b00b4003402f8ac615ac069402d805a0c340348039007a58b400681fd003a05940178563039100f64b7806900b100e6034896f033500b602d803900d20034016801d00d601b4058800b06c60ecc480928111fe49f448083630fc6002c1108031007a05244a8804b026901b6072807e80d7016c4b7806680b700e4034802d003a167c4b7877901ee1044121802900da1acc0b281f100b60034035818b039d01ae2b1849702e900e6034801d0b3e25bc3bc819700d603dc2088243005201b4359812f0072125c0e386910ac64a0a035c06912de02e4016801d001a0674086839100d603741bb80e5032a02a4125801d032e1f8c097803929de077c4d586972b4e223a035c96f00d2003412f406386de1f8c4598950806302ec34481a0805b01a4016896f01ee0074006806303ed00b60358411046e01ac03482430b3e020c208896f074a363c1228233003a083c0189577005a0a2c7df8106806300a424b803080d701a44b7800d00d60502036c50f00da0222035c06b12de01fc2cf87790fda043cb16857d00de01c442c8a1d089601d42058173156e05a40334075a9421f343e1975909720122038c07f00d20334b16801d0b3e1de441794a3294a11b400082b880df15f408787ed0606113450e406da83a12a4545406b80d6549c19d834514fe54a403a806910b225bc3bc806d0fae531c40b802880db00a400e87c70c6223d4b9e945d02e619e433292cb04da11a40a0406b80ea00a4034801d0ef21f743ec8631298e2ac45858675297a00042f785b304d901a62cf8779106e135c289877f00d2023c2e0406988b20cec1a28513160a20dc4b7877900ce0c5413881d50545019e000825080c3300c5b38c05181a302408583368047008c220802880b300340a0405587fe00a2029c007049e091c1208001001a02fc07a80f112de2ba41c880fd033e03b2027cfd1009e0bcc604404f85fe0bdc5f64049887a0a6c01440478aea15ac94085f52b1e152c060402980522ffc09f814e8053053c0148049106609940238bcd00fe2e147518d83176d01260278b6904ca014c1c2805502960004024405584ca010465f405384ca011c64f804f16d23574561847100a30e1c0a588ff120249f4025404f827a053a023c14f027a2da40278c150052014c1c38055008e0142027c029074a053c2cd805500a604f45b4804f10561d4c1c38a5b1206219c02883bf25321ea43298245173d013e0a7813d16d200a4029838700aa20cc02840499932012402740558052053c09e8054809f013c0a74055874a053c02a8921176d01565b48c1704ca090c0248c98809716541c3804b28a100a60148c18808f1b7c03f4029808e4cc408b8265075600a41218bb6808f011c0a74053829e04e45c240518296305a027c13d18b501260f08bb6808f04f45b440438272003201fc01d03ca001c1208001095a02e40f580bb001a07840f4403d8ad60d841d995dd12021c2c44d8b1902c500e61b1836d025d00d62b8801c8067037c07a80cf0d0e0322018c6ad043e472200bc7e50fc602aa009c69f0cb500360068277002615ac00b8385005f000400fd78f03e1005e00b81e680370e140ef839f1579005e00b800103e1005e13b8017001a006c2b5978f071205b200dc00d0262005c99880d6802f005c12181f0802f001c00682770d220d8c09b80130ad6254450986fd2f1e26cc175808d016a0cbc46980af2a360aa2009c13102d5003609b819a8003000403f40098d865444ada91610b0226f2001d3d30006479437391e080074f4c00186e523bd000e37193d280030034004801b0ade000c109846f0896154c236861b049650e4a688211041604e409e8243049a000400985bf055a00a4b33817314de216412e9507108e0e0400b8821057e49f4a9b80e1003e2f2c89b8b82803f007c48081cd0b2a049a014cbff179a2e140208b68802715bc2e089770a22289a000c00d0012006c001821308da186c1259439027204f4121824d0ade084c237844b0aa65344108820b000207b415680290542541c1ac817304b2041401780e3147a004a017d69900d200dc31f882e8027004c47f927d24ee00ba014c2b5055a15bc1c0801724fa49dc46a88e5005200be98f87a280532a6c07c8b7d170a2e04362898702fa08a45c78097066a0b1200bc381055a15bc47f89ab00262a6c00b85bf150214fc3ae83250642261c5ff401787020ab42e08d4d106e208400f8b67181630247e282bf0051004e071801f076624341b0836316e90036004801b0ade000c109846f0896154c2a5846d0c36092ca1c94d1027204f4121824d08a60034a3286630cd218cc21c94a1002624646a68049051a09d41c083a905ca038415682b5002e23fc071801f876a0ecc1b08b72802f49f493b93e5263e2e4a009c01b0ade000c10994d108da092c121813908de152c2258009001a19a421c85c108a6186c3318633294201ac2f094650aa650e4108820b027a09343a388472bf22a6c15f8345054e02d415682b5057603e4453927d113623fc0a283b508e25c52006c61b2872004c25c86650a3200342e040138a3a1dcc2e0825d0e564b4a004c24b003604e409e8243049a0ab412580030426) (ReplayFast.packedGroup 6 0xb426b8b8317162e045be8b5b00aa042c1c28b7b029601dc5c88f0500b60b4c03d4049800a2e4c09c816c800b00140008bc4800b012460680051886014c0f08b7680a704f40b640059b062f6c0028245002500160248c0d00fe16546c18bdb03f20e1c620963b11fe241493e88c928a2049c070805300ae2fac1228bad2e0e0c8c3298157225600140e293ef08fa05ec11c40598c8e01c428b8e2680af360c5ed8049181a0e1c2ca963b11fe49f409380e100a6514404980991206219c482897d120205b409e8b7700ae2ff4091837911360124606835f00fe05b42b78a3507ba194c33f868d0d0a2044b36870b185e1e942b2875f057a02f408e4057801a01fa029c049181a0bac17d82ff05ea2fac5d6812117f901360389240809304fc0b6401da6622d9a009c01f00b601fc00e890d00262ec441e96b700ce2f7c02f835f24ea2faa009c07f003a20f4b5b890d00262e5400f8b9d0092019c029813d00be2e8c5ae8bad2d3a4ac418d4013803e01fc00e883d2d6e016c033813900be04f402b82f906ba013418c8013257630bc5c9826f16ed004e41e96b700b65ac414285190e6a173c30b8699067a004c0e884dc80af01fc00e890d027a20f402d857b0d622ed40ab800500ae146439a911f07ce01da029c83d00a5015e2f180d921b5013600e807f107a5adc033805f121a04e402d857b0d6204f402680538a321cd424482d4809b0134029817f04de0e245c9405385f25a2c5af404d85f25a2c5dd404980b601fc4868b9505d62e7418c84d7004e2eb201fc4a3126500f641b807280670bec013403180e201dc9364029827a001a011c595094603ac02a892d0249007e09f8006803720cc75140198d220e240ef801b0a6200f44de853526a100361ce82470086001c09e8001001a01a42cd801501e62e3c61f8bc1181207845b94015800e166c1ce80690fda091c0218245027a15bc000801918162ed45ce8b6717061f8c1b686910ad62544329810b0b2a04544d589b3047625f403b86eb0d6611d454c8931180a128400a85551806112c28b8745056d0066003839d00d2010c122813d000200645af8b7516b62d74348838702f202dc4828b6d12fa005c28b80fe80330e74034804300322e445bc816716f500661ce8069027a318cb9388ff120249f40088bc313be012a008c5952e4e23fc93e9451070e049c070890310ce24144be88c91202226c1ce8069043607845d5865305fe0f7433f868d0d0a00446168565023e1eac0ff87a900ba0712008ce2b0166080400c80d5047d00361238043000e04f40008c0d16ee2e4c5e2800b03c2310a005c0070002091402183790cfa044c02d82590fd60d8400496d917262eb462097270ca60bfc482897d001630bcb36867f0dd64b342ca804c80170d840218b932e4e240c4338901113609145d68c4105fe194c51a839d055e1ea43a985950d921ca4070805705d2004498b946509ca13ac97e8f0c80130d8493a8bc4800f09dc0008279000207c400f800d000e0e440fb4007803e001c2b18001001624943fd89ab11aa0024011824f020e53e4362801e804700343aa819c8013007c005800d000e158c00e8001070a5e3c1c2856303e604d45af800903c6577404a859100f2044200fc00d03ee00040058925000e158c00f83872e4e5e3c0f9805116bd007e120819a802f01dc014400b800e000409d800b0336158c1c3801e801700340fb4007803a005c122824f001a001c0d681b9038e1a240e54007802e00341278245000e0074256800b0162302a005c017048a00fc000824f000e12b4011800d001603740ce8951005f26ac46a87548017005c0068245001600041278007095a008c0a580308047003400e81f3025e050c09a8b5f18c6002c02883b2802f072401780170482018a00bc21b00ce0f0410d802300ce003402480170002003410d80670046012402c801d00a600ca02cc00d01ea360c0784053834a201c2868845045e0a52019c21b00ce0f1c3ae4017895200040038067004612b400e88fd0cd2143400b839b0b3e57e430787450c1200cc10f8fca8093088c082810704120f52011c00700ce0dc4006800105060c241cb93cf00a6008c02c95fb0206012202cc00700ce00041b8830900a60a0ca4080488047019c00382830092008c27a9481148d014e12c90d7282a506a017c00100a600b402c8241005e005e00384ad04820034101801d002e00040b68165124a00341109101137a2704940845711b201f409a800916bd01f63aa89510341014e029805880c7003403e4053810600343cc824700c60e6c41c95e10446041488183d51f7606dc02940638482001c18983710106003400e8001040600bc256873d044202040aa82a504a60214055809500c6035a042c22302ca0a4c0788135149a0682041c00d000e00740008059048e0904042802f095a020a017c00d003a06b409581cb03560a3c09d802e810b20e4574408386e20964186873d112a0a9449c81550ef602060408b5f03b6068406b8a1511a25442040c1651c4a07cc04a80090269016602c8007095a072203ec2c1000d00a601486f080f300b40d340298caa00a203bc497005101d620e802880e31944014402583f20092037c389050d009e1c4802680db00b41444035806a1a52035c27d003901a61df801c80cb00d4bad405b99b2))) (q (ReplayFast.packedGroup 6 0x3c3a98011000e000400d801d000a20cc00b401d800217dc003401b8002001c09e803d0ea6006c93a8048802f0014016859b104e2f044f88bd6801f003c3a980110002001c00b8bc3027a00f4b9388ff24fa20240008007027a2d7c004801b906601ca00bc00f0ea60044001800706be005c1e88bd924ea00142df8072802f1d4c014835f0022000c0038043003e4cc4002859b1066209c784807302325c9c359833b11fe241426c927d12fa19fc07c86eb056a14440384015802200043448bae801f0d8c0088001001e277c0148b5f00a25c9a007c3630fc600441c3810d003e1a44b7980150436077c03381af002e003c55e88ff120224140a4888f25ca4a044be86fb142a4e6401d87150f36057c01086ea801f0d8c3ce87f7001e26da00bc69106c61294a79879d27d50056348801103c20e1c0018007027a2d841228b5d02f202dc482801716d9004603f80430002001c5bd8011005a01245c7801b10662e4400a8383070a2e045be824516f2003413f8b7e802b00543a9800100862dec0088049000e006c4198b910d22166c0168b8f027a2d6c4a8893513660bd43cf897d1702011437540158002010c5bd80110092001c00d883317221a440168b8f003a2de41228b7d070a49a45bf813d0029008635f86b901b50076000804316f600440248007003620cc5c88691005a2e3c00182ff0ca609543d48b891342005e28b897d002d006e0218011000e01fc024813d16b600b45c7800116f6000c00e801b00ee01c480b921b217e490403a84850bf2250c923401b802200b4021800700fe012409e8b5b171e000c288851717162e244cc8b7f002a2e44035801b25e21a6434f870b12061b844338b81012e04b200ec56f171e0ff400e846b089600843a984f50c7e141c5c585170b1a2e241028999172200d45bf40218b3615bc4138073006d0076219934900ee0132008c0430b260e243f2800116f60d7c001807f000e5a044de89c113864a0446c897d00222dfc09e8b5b021625445c8805b171e00fc5c0800b16fa08b401885110a2e2e2c5c4806f0946159423f88f88023010cb4089bd250200045bd80270d82204c001800700660be45c78b790a3214741228b8900ee1b6c94e9247107a2e42001c007027a010c00f8001000600445c18bdf176a00746058021005a302413f8d83173a09145e540218022007c03f804317062d9c00e8c0b00062f7cb668c03008e15ca00ec0110006001c6a680198092007c0008bb517be010c5c1807f29be1b044e088d90eaa2f2c1229707173a004c0ab8c090646194c17e912f27de44aa008c011003a00641c38003000e01fc0008005005a353461f8be9178627a41e8890117b2226c122802b175603fc03b8024803b0064000803d00060074016972711fe240402592812b1e4e645b1871916e5007600c80030002008400e8b6280431fcc00c8001003a2d7c02e82f9004d007640981e100110066001804300022d6c5bd8b7f003a2e444788951171e26dc016890907120064080820716f9007602180071a9a000400f80a68007001c021801f0002000c00e8b911a9a029a00ec003002b00040218b7b16b6007c5c18951136e242403f80532c462b240068b7c8007015c001801180021a6a001c00100ae00f4003807f005e005433f801d2e4e23fc93e8901070e027c236801f000a00b46a6804b16ea30fc5e1859507a2049c5ec80e1048a0044190804f17f6500461a80210a02114c001404ba4fa0e1c01e810d0fc61a440a4804b16bd015e00a8007003e00045da8061000a353402b406180fe001c00a867f0ade00bc00f8001176a11bc225809f08da204c1ca8691159e302c070806500c23414043850280c3016cb3680610e160192017c00700fe005433f85b7003b001c2b794d10b81005600f801516ce0e1c0008b5f005e001c03f856f003a22445b9817905fe1654482872912fa0f7200ec01f000200545af801d009100560178007000200546a6805b00921a6c02fc01f1812194c36080e8802b00bc000801f1a6e00541c383b311fe2404482927d250225f4ac79275005a30fc1ee859528a1005600f8c0b2b1e26ac4d9927d24ee25f400a94df0091005600f81af00ce001c03f856f112230241ee80150b2a0294094402f803e000402f806300da2e746058bb5048a563c0178bca80db000400f8d37070e0ecc48092812b1e2f0c5d5824507a22f62031c0071a9a012400f800100c62e745da824503062f2a031c04900024cc4004405f800e007c0008b6716ba00f41228b6100ba3534321804880bb2d741228b61003e2d9c3448b7480af1a44605403f85ea3daa01ec36106be2d7a00dc1f700fe006c5bd8813005a2e3cb1d832507020bec0348b7e805b012402180070002008e09e8023007a1d4c03f86df0b3620dc26b802d107604fc01f8c0517da2e0c7598c02807f00fc5fd8b91018630d47528c2c807f014c052803f177a187c5d9403f83c200fc3ab405396f62e045ad8383029500fe4c08b6e8047000401684d7020a014c26b807f027e166c41b883b131200b40c28057007e027402e805f180a008c601405fa26e22b404e810d08c60ac41598e2280af01fc2cd8837107626240168057007f2f4c5e88055007d015e04e91371156236402b405d977a008c5dd40578d8a08aa029c07f131201b4000813d027e) (q (ReplayFast.packedGroup 4 0x10c5c1800300fe001c13f869117be017c09e800d16ce013c2b5823b02a201dc38b85171805002e004801f0016004c1228bcb005a00040218bb503062e0a005c01f0012302c00f800900522d9c0168003000e14740008bb50d8201dc4d44009800e003c00580250016003c00b8011002a078461f824517520d7c0048007003e0004b9388ff24ee3ce4002859b074a20cc00dc06911c20c8c11b80388017005c00a8245001200441c38003000e00a40058eef11fe240c43392770f521e9c79c865300e21c2c0028b5d0a2e07845d18bab256601ac5cc400b8052005400b8245001e004403f801f05fe1d440278b5d001607845d54017802a0914007800900022f045ca82ff0ca6245c3d440158036005c5ec80150022001c0f085688037006c00ac017000200545e140178022001c000813d002e2d7c0208bae802f003c008811b000201fc003813d007a004400e80052e4e240c43388ff24fa002400b8d83178e01ac1bc870b0cfa2ae448e4017870e0bec95988c300b2028a007c011070e00b42cb80091032271448489bf25be58ec00180070a3a14642898001177a2eec251805509d900260218001000e003c01180170012008200bc00f266200b2007c017001e00440008007178230fc0f08025827a2dca010c13d16bd006e1e88010802f) (ReplayFast.packedGroup 2 0x12007c00380030b6a16fc0058001176a010c5c18d83179609140068b9d1816003c00283a50035003e00f800900862e0c0008bb51b062f2c0068c0b048a2e7400180070b7e002c409805f003219fc978400d803e00240058c09048a2e743298001176a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38896 : (runProg 6 (evenMask 217) (s38896,get4 s38896 0) p38896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h39 h44 h56 h64 h72 h76 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3196,(R (R Z6849 u44 44) u68 68),(R u1 Z3 1)⟩,⟨(R Z1116 u24 24),(R (R Z4079 u12 12) u76 76),(R Z7746 u104 104),(R Z1116 u24 24)⟩,⟨(R u39 Z1784 39),(R (R Z5003 u12 12) u76 76),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2529 49),(R Z6016 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z264,Z3378,(R Z7084 u71 71),Z264⟩,⟨Z1330,Z4250,Z1330,Z1330⟩,⟨(R u39 Z1993 39),Z5176,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u56 Z2736 56),(R Z6372 u104 104),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z559 u76 76),Z3615,Z7323,(R Z559 u76 76)⟩,⟨(R Z1434 u12 12),Z4550,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2237,Z5372,Z2237,Z2237⟩,⟨(R u113 Z2928 113),(R Z6567 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z943,Z3832,Z7599,Z943⟩,⟨Z1553,(R (R Z4925 u12 12) u76 76),Z1553,Z1553⟩,⟨Z2381,Z5646,Z2381,Z2381⟩,⟨Z3035,(R Z6712 u64 64),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3244,(R (R (R Z6868 u44 44) u64 64) u68 68),(R u65 Z26 65)⟩,⟨Z1165,(R (R Z4101 u12 12) u76 76),(R (R Z7781 u44 44) u64 64),Z1165⟩,⟨Z1825,(R (R Z5026 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3456,(R (R Z7120 u71 71) u104 104),Z406⟩,⟨Z1353,Z4326,Z1353,Z1353⟩,⟨Z2083,Z5230,Z2083,Z2083⟩,⟨Z2778,Z6412,Z2778,Z2778⟩⟩,⟨⟨(R Z722 u70 70),Z3660,Z7497,(R Z722 u70 70)⟩,⟨(R Z1464 u76 76),Z4614,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2291 u76 76),Z5409,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2965,(R (R Z6602 u44 44) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z981,Z3862,(R Z7616 u44 44),Z981⟩,⟨(R u93 Z1592 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z5733,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3067,(R (R Z6742 u68 68) u71 71),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3306,(R Z6908 u70 70),(R u1 Z44 1)⟩,⟨(R u88 Z1229 88),Z4126,(R (R Z7807 u64 64) u104 104),(R u88 Z1229 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5055 u12 12) u76 76),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3501,(R (R Z7152 u44 44) u71 71),(R Z481 u12 12)⟩,⟨Z1380,Z4380,Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z5276,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6498,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3718,(R Z7538 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1487 93),Z4687,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5489,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,(R Z6638 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z1005,Z3884,Z7702,Z1005⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4963 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R Z2482 u104 104),Z5809,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3089,(R Z6796 u68 68),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7006 u70 70),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z4190,Z7844,(R u93 Z1293 93)⟩,⟨Z1945,Z5099,Z1945,Z1945⟩,⟨(R Z2675 u120 120),Z6260,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z512,Z3566,Z7218,Z512⟩,⟨Z1408,Z4502,Z1408,Z1408⟩,⟨Z2187,Z5334,Z2187,Z2187⟩,⟨(R u56 Z2841 56),Z6528,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z908,Z3764,Z7559,Z908⟩,⟨(R u29 Z1503 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z5557,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3009,Z6676,Z3009,Z3009⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4062 u12 12) u76 76),Z7719,(R u29 Z1050 29)⟩,⟨Z1735,(R (R Z4981 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R Z5980 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3105,(R Z6830 u68 68),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3205,(R Z6853 u68 68),(R u1 Z8 1)⟩,⟨(R Z1121 u24 24),(R (R Z4083 u12 12) u76 76),(R Z7758 u64 64),(R Z1121 u24 24)⟩,⟨Z1801,(R (R Z5009 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u113 Z2549 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3412,(R (R Z7088 u44 44) u71 71),(R Z269 u8 8)⟩,⟨Z1337,Z4258,Z1337,Z1337⟩,⟨(R u39 Z1999 39),Z5194,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2743,Z6380,Z2743,Z2743⟩⟩,⟨⟨(R Z563 u76 76),Z3619,Z7366,(R Z563 u76 76)⟩,⟨Z1440,Z4565,Z1440,Z1440⟩,⟨Z2241,Z5377,Z2241,Z2241⟩,⟨Z2942,(R Z6574 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z955,Z3843,Z7603,Z955⟩,⟨(R u29 Z1557 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5670,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R (R Z6718 u68 68) u70 70),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3259,(R (R Z6873 u64 64) u68 68),(R u65 Z31 65)⟩,⟨(R Z1170 u24 24),(R (R Z4110 u12 12) u76 76),(R Z7786 u64 64),(R Z1170 u24 24)⟩,⟨Z1834,(R (R Z5037 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z6120 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3463,(R Z7131 u71 71),(R u1 Z421 1)⟩,⟨Z1357,Z4342,Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z5252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2782 u120 120),(R Z6420 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z748 u16 16),Z3680,(R Z7515 u44 44),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),Z4620,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z5424,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,(R Z6610 u104 104),Z2975,Z2975⟩⟩,⟨⟨Z985,Z3868,(R Z7622 u64 64),Z985⟩,⟨Z1604,(R (R Z4949 u12 12) u76 76),Z1604,Z1604⟩,⟨(R (R Z2456 u44 44) u64 64),Z5744,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6750 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3313,(R (R Z6951 u70 70) u104 104),(R u65 Z71 65)⟩,⟨(R u88 Z1238 88),Z4140,(R Z7815 u104 104),(R u88 Z1238 88)⟩,⟨(R u45 Z1880 45),Z5067,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2633 56),(R Z6206 u44 44),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z492,Z3512,(R Z7159 u71 71),Z492⟩,⟨Z1386,Z4418,Z1386,Z1386⟩,⟨(R Z2162 u44 44),Z5296,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2802,(R Z6504 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3733,(R Z7542 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z4700,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z5502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,(R Z6648 u44 44),Z2994,Z2994⟩⟩,⟨⟨(R u88 Z1016 88),Z3946,(R Z7707 u104 104),(R u88 Z1016 88)⟩,⟨Z1659,(R (R Z4967 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z5868,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3093,(R Z6800 u68 68),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3335,(R (R Z7012 u70 70) u104 104),(R (R Z139 u68 68) u71 71)⟩,⟨Z1309,Z4199,(R Z7848 u64 64),Z1309⟩,⟨(R Z1971 u104 104),Z5138,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2679 u120 120),Z6276,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z530,Z3578,(R Z7241 u44 44),Z530⟩,⟨Z1412,Z4515,Z1412,Z1412⟩,⟨Z2205,Z5342,Z2205,Z2205⟩,⟨(R (R u56 Z2861 56) u64 64),Z6536,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z924,Z3773,(R Z7580 u104 104),Z924⟩,⟨(R u29 Z1507 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z5579,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3018,Z6682,Z3018,Z3018⟩⟩,⟨⟨Z1065,(R (R Z4066 u12 12) u76 76),(R Z7726 u64 64),Z1065⟩,⟨Z1750,(R (R Z4989 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R Z5992 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6834 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3209,(R (R Z6857 u68 68) u104 104),(R u1 Z18 1)⟩,⟨(R u88 Z1132 88),(R (R Z4087 u12 12) u76 76),(R Z7767 u64 64),(R u88 Z1132 88)⟩,⟨(R Z1814 u103 103),(R (R Z5015 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6064 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3422,(R (R Z7094 u64 64) u71 71),Z314⟩,⟨Z1344,Z4277,Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z5202,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2749 56),Z6388,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3639,Z7390,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1448,Z4584,Z1448,Z1448⟩,⟨Z2273,Z5383,Z2273,Z2273⟩,⟨Z2950,Z6582,Z2950,Z2950⟩⟩,⟨⟨Z962,Z3852,(R Z7607 u104 104),Z962⟩,⟨(R u29 Z1567 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5696,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3048,(R (R Z6731 u68 68) u71 71),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3291,(R Z6881 u68 68),(R u1 Z36 1)⟩,⟨(R u88 Z1175 88),(R (R Z4115 u12 12) u76 76),(R (R Z7797 u44 44) u104 104),(R u88 Z1175 88)⟩,⟨(R Z1844 u44 44),(R (R Z5042 u12 12) u76 76),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2602 113),(R (R Z6142 u44 44) u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3488,(R Z7139 u71 71),(R u65 Z447 65)⟩,⟨Z1362,Z4358,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z5258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2786 u120 120),Z6430,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z3704,(R Z7521 u64 64),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1475 29),Z4662,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z5451,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2982,(R Z6624 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z991,Z3876,Z7688,Z991⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4953 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5778,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3081,(R (R Z6757 u44 44) u68 68),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,(R Z6962 u70 70),(R u1 Z90 1)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4155,(R (R Z7826 u44 44) u64 64),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1925,Z5072,Z1925,Z1925⟩,⟨(R u56 Z2645 56),Z6216,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z504,Z3528,(R (R Z7169 u64 64) u71 71),Z504⟩,⟨Z1394,Z4446,Z1394,Z1394⟩,⟨Z2177,Z5305,Z2177,Z2177⟩,⟨Z2828,Z6512,Z2828,Z2828⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3741,(R Z7546 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z4707,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z5531,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,Z6654,Z2998,Z2998⟩⟩,⟨⟨Z1024,(R (R Z4054 u12 12) u76 76),(R (R Z7711 u64 64) u104 104),Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4972 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R (R Z5956 u68 68) u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3097,(R Z6807 u68 68),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3352,(R Z7029 u70 70),(R Z165 u12 12)⟩,⟨Z1317,Z4212,Z1317,Z1317⟩,⟨(R Z1975 u70 70),Z5152,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6292 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3585,(R Z7258 u44 44),(R Z536 u12 12)⟩,⟨Z1417,Z4532,Z1417,Z1417⟩,⟨(R Z2212 u44 44),Z5352,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6544 u44 44),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z929,Z3799,Z7584,Z929⟩,⟨(R u93 Z1527 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z5595,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,(R Z6688 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4071 u12 12) u76 76),(R Z7733 u104 104),(R u93 Z1082 93)⟩,⟨Z1757,(R (R Z4993 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u113 Z2521 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6839 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),(R (R Z6863 u44 44) u68 68),(R u65 Z22 65)⟩,⟨(R Z1146 u70 70),(R (R Z4096 u12 12) u76 76),(R Z7772 u104 104),(R Z1146 u70 70)⟩,⟨Z1819,(R (R Z5020 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6082 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3451,(R Z7101 u71 71),(R u39 Z318 39)⟩,⟨Z1348,Z4310,Z1348,Z1348⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5212,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2768,(R Z6400 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z688,Z3647,(R Z7493 u104 104),Z688⟩,⟨(R Z1460 u76 76),Z4596,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2280,Z5388,Z2280,Z2280⟩,⟨Z2959,Z6596,Z2959,Z2959⟩⟩,⟨⟨Z971,Z3857,(R Z7612 u44 44),Z971⟩,⟨(R u93 Z1582 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z5712,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,(R (R Z6738 u68 68) u71 71),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3297,(R (R (R Z6893 u70 70) u71 71) u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1183 88),(R (R Z4119 u12 12) u76 76),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u88 Z1183 88)⟩,⟨Z1858,(R (R Z5048 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z6156 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z466,Z3495,(R (R Z7147 u71 71) u104 104),Z466⟩,⟨Z1374,Z4367,Z1374,Z1374⟩,⟨Z2145,Z5265,Z2145,Z2145⟩,⟨(R u56 Z2791 56),Z6444,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3710,(R Z7532 u44 44),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1483 29),Z4675,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z5464,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,(R Z6630 u44 44),Z2986,Z2986⟩⟩,⟨⟨Z998,Z3880,(R Z7698 u44 44),Z998⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4957 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2473,Z5787,Z2473,Z2473⟩,⟨Z3085,(R Z6776 u68 68),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,(R (R Z6994 u44 44) u70 70),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z4183,(R (R Z7832 u44 44) u64 64),(R u93 Z1281 93)⟩,⟨Z1937,Z5086,Z1937,Z1937⟩,⟨Z2662,(R Z6232 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R Z508 u76 76),Z3540,(R Z7208 u44 44),(R Z508 u76 76)⟩,⟨Z1402,Z4462,Z1402,Z1402⟩,⟨Z2183,Z5317,Z2183,Z2183⟩,⟨(R (R Z2836 u103 103) u120 120),Z6519,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z904,Z3760,(R (R Z7551 u44 44) u64 64),Z904⟩,⟨(R u93 Z1499 93),Z4732,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z5541,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3003,Z6664,Z3003,Z3003⟩⟩,⟨⟨(R u88 Z1033 88),(R (R Z4058 u12 12) u76 76),(R Z7715 u44 44),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4977 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5968 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3101,(R Z6812 u68 68),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3359,(R Z7047 u71 71),(R u1 Z200 1)⟩,⟨Z1324,Z4231,Z1324,Z1324⟩,⟨(R u39 Z1984 39),Z5163,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2719 113),Z6360,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z555,Z3595,Z7285,Z555⟩,⟨Z1424,Z4544,Z1424,Z1424⟩,⟨Z2225,Z5358,Z2225,Z2225⟩,⟨(R u49 Z2907 49),Z6556,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z934,Z3826,Z7588,Z934⟩,⟨(R u93 Z1533 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z5614,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3031,(R Z6700 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z1095,(R (R Z4075 u12 12) u76 76),(R Z7740 u64 64),Z1095⟩,⟨Z1762,(R (R Z4999 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2525 49),(R Z6008 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),(R Z6844 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3197,(R Z6850 u68 68),(R u1 Z4 1)⟩,⟨(R Z1117 u24 24),(R (R Z4080 u12 12) u76 76),(R (R Z7747 u64 64) u104 104),(R Z1117 u24 24)⟩,⟨Z1789,(R (R Z5005 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6020 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,Z3382,(R Z7085 u71 71),Z265⟩,⟨Z1333,Z4251,Z1333,Z1333⟩,⟨(R u39 Z1995 39),Z5184,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 Z2737 56),(R Z6374 u44 44),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z560 u76 76),Z3616,(R Z7331 u64 64),(R Z560 u76 76)⟩,⟨(R Z1437 u12 12),Z4551,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2238,Z5373,Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z6568 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z944,Z3833,Z7600,Z944⟩,⟨(R u29 Z1554 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5653,Z2382,Z2382⟩,⟨Z3037,(R (R (R Z6713 u68 68) u70 70) u71 71),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3245,(R Z6869 u68 68),(R u65 Z27 65)⟩,⟨Z1166,(R (R Z4102 u12 12) u76 76),Z7782,Z1166⟩,⟨Z1828,(R (R Z5027 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z6107 u71 71),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3458,(R Z7122 u71 71),(R u1 Z408 1)⟩,⟨Z1354,Z4328,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5233,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z6414,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3672,(R Z7500 u64 64),Z724⟩,⟨(R Z1465 u76 76),Z4616,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2292 u76 76),Z5410,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2968,(R (R Z6604 u44 44) u104 104),Z2968,Z2968⟩⟩,⟨⟨Z982,Z3863,(R (R Z7617 u44 44) u64 64),Z982⟩,⟨(R u93 Z1593 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z5736,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z6744 u68 68) u71 71),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3309,(R Z6946 u70 70),(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4130,(R Z7810 u104 104),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1871,(R (R Z5056 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6192,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3503,(R (R Z7154 u44 44) u71 71),(R Z483 u12 12)⟩,⟨Z1381,Z4381,Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z5283,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u56 Z2796 56),Z6499,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z830,Z3719,(R (R Z7539 u44 44) u104 104),Z830⟩,⟨(R u93 Z1488 93),Z4688,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,(R Z6640 u44 44),Z2991,Z2991⟩⟩,⟨⟨Z1009,Z3885,(R Z7704 u64 64),Z1009⟩,⟨(R u88 Z1650 88),(R (R Z4964 u12 12) u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2490 49),Z5815,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3090,(R Z6797 u68 68),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3328,(R (R Z7008 u64 64) u70 70),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z4194,(R Z7845 u64 64),(R u93 Z1299 93)⟩,⟨Z1948,Z5100,Z1948,Z1948⟩,⟨(R Z2676 u120 120),(R Z6268 u44 44),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z524,Z3570,(R Z7220 u44 44),Z524⟩,⟨Z1409,Z4506,Z1409,Z1409⟩,⟨Z2188,Z5335,Z2188,Z2188⟩,⟨(R u56 Z2843 56),(R Z6530 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z920,Z3765,(R Z7560 u64 64),Z920⟩,⟨(R u29 Z1504 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),Z5567,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3011,Z6678,Z3011,Z3011⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4063 u12 12) u76 76),(R Z7722 u64 64),(R u29 Z1051 29)⟩,⟨Z1736,(R (R Z4982 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R Z5986 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6831 u68 68) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3206,(R Z6854 u68 68),(R u1 Z11 1)⟩,⟨(R u88 Z1122 88),(R (R Z4084 u12 12) u76 76),Z7760,(R u88 Z1122 88)⟩,⟨Z1811,(R (R Z5010 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R Z6036 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3413,(R Z7089 u71 71),(R Z270 u8 8)⟩,⟨Z1341,Z4270,Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z5196,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2745 56),Z6382,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3620,(R Z7374 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z4567,Z1441,Z1441⟩,⟨Z2269,Z5379,Z2269,Z2269⟩,⟨Z2946,(R Z6576 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z957,Z3847,(R Z7604 u64 64),Z957⟩,⟨(R u29 Z1564 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5671,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,(R (R Z6722 u68 68) u70 70),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3260,(R Z6876 u68 68),(R u65 Z32 65)⟩,⟨(R Z1171 u24 24),(R (R Z4111 u12 12) u76 76),Z7789,(R Z1171 u24 24)⟩,⟨Z1837,(R (R Z5039 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R Z6126 u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3464,(R Z7133 u71 71),(R u65 Z434 65)⟩,⟨Z1358,Z4347,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5253,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2783 u120 120),(R Z6424 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z750,Z3682,Z7516,Z750⟩,⟨(R u29 Z1472 29),Z4651,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z5426,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2976,(R Z6612 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z986,Z3873,Z7625,Z986⟩,⟨Z1606,(R (R Z4950 u12 12) u76 76),Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u44 44),Z5745,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6754 u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z3314 u120 120),(R Z6953 u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4146,(R Z7821 u44 44),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z1905 109),Z5068,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2635 56),(R Z6208 u44 44),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z495,Z3517,(R (R Z7162 u64 64) u71 71),Z495⟩,⟨Z1388,Z4428,Z1388,Z1388⟩,⟨Z2164,Z5301,Z2164,Z2164⟩,⟨(R u39 Z2803 39),(R Z6506 u44 44),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3735,(R Z7543 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z4702,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z5522,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R (R Z6650 u44 44) u64 64),Z2995,Z2995⟩⟩,⟨⟨Z1019,(R (R Z4050 u12 12) u76 76),(R Z7708 u104 104),Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4968 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z5938,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3094,(R Z6801 u68 68),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3337,(R (R (R Z7015 u64 64) u70 70) u104 104),(R (R Z162 u8 8) u12 12)⟩,⟨Z1311,Z4206,(R Z7850 u64 64),Z1311⟩,⟨(R (R Z1972 u70 70) u104 104),Z5141,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2680 u120 120),Z6280,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z531,Z3579,Z7248,Z531⟩,⟨Z1413,Z4520,Z1413,Z1413⟩,⟨Z2209,Z5343,Z2209,Z2209⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6538 u104 104),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z925,Z3774,(R Z7581 u44 44),Z925⟩,⟨(R u29 Z1508 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z5580,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3020,Z6683,Z3020,Z3020⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4067 u12 12) u76 76),Z7728,(R u93 Z1070 93)⟩,⟨Z1751,(R (R Z4990 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R Z5994 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6835 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R (R Z6859 u68 68) u104 104),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),(R (R Z4088 u12 12) u76 76),(R (R Z7769 u44 44) u104 104),(R u88 Z1134 88)⟩,⟨Z1815,(R (R Z5016 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R Z6068 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3427,(R Z7097 u71 71),(R u39 Z315 39)⟩,⟨Z1345,Z4278,Z1345,Z1345⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5203,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2750 56),Z6392,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3641,(R Z7394 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1452,Z4587,Z1452,Z1452⟩,⟨Z2274,Z5384,Z2274,Z2274⟩,⟨Z2953,Z6584,Z2953,Z2953⟩⟩,⟨⟨Z967,Z3854,(R Z7608 u104 104),Z967⟩,⟨(R u29 Z1568 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5701,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3049,(R (R Z6734 u68 68) u71 71),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3293,(R (R Z6887 u70 70) u71 71),(R u1 Z37 1)⟩,⟨(R u88 Z1178 88),(R (R Z4116 u12 12) u76 76),(R (R Z7799 u44 44) u104 104),(R u88 Z1178 88)⟩,⟨Z1846,(R (R Z5044 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R Z6146 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3489,(R (R Z7144 u64 64) u71 71),Z455⟩,⟨Z1368,Z4362,Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5261,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6432,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z806 80),Z3706,(R Z7523 u104 104),(R u80 Z806 80)⟩,⟨(R u29 Z1476 29),Z4666,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z5454,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,(R (R Z6626 u64 64) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z992,Z3877,(R Z7690 u44 44),Z992⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4954 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5780,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3082,(R Z6766 u68 68),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R (R Z6964 u44 44) u70 70),(R u1 Z91 1)⟩,⟨Z1254,Z4156,(R (R Z7829 u44 44) u64 64),Z1254⟩,⟨Z1928,Z5073,Z1928,Z1928⟩,⟨(R u56 Z2646 56),Z6220,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z505,Z3531,Z7205,Z505⟩,⟨Z1395,Z4447,Z1395,Z1395⟩,⟨Z2178,Z5306,Z2178,Z2178⟩,⟨Z2831,Z6514,Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3756,(R Z7548 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z4722,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5532,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨(R u88 Z1026 88),(R (R Z4055 u12 12) u76 76),(R Z7712 u44 44),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4973 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z5958 u68 68) u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3098,(R Z6809 u68 68),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3353,(R (R Z7033 u64 64) u70 70),(R (R Z166 u8 8) u12 12)⟩,⟨Z1321,Z4215,Z1321,Z1321⟩,⟨(R (R Z1976 u70 70) u104 104),Z5155,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2705,Z6350,Z2705,Z2705⟩⟩,⟨⟨Z550,Z3586,(R (R Z7265 u44 44) u104 104),Z550⟩,⟨Z1418,Z4533,Z1418,Z1418⟩,⟨Z2219,Z5353,Z2219,Z2219⟩,⟨Z2893,Z6548,Z2893,Z2893⟩⟩,⟨⟨Z931,Z3800,Z7585,Z931⟩,⟨(R u93 Z1530 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z5598,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3028,Z6692,Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4072 u12 12) u76 76),(R Z7734 u44 44),(R u93 Z1083 93)⟩,⟨Z1759,(R (R Z4995 u12 12) u76 76),Z1759,Z1759⟩,⟨Z2522,(R (R Z6002 u44 44) u68 68),Z2522,Z2522⟩,⟨Z3158,(R (R Z6840 u68 68) u104 104),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),(R (R Z6865 u44 44) u68 68),(R u65 Z23 65)⟩,⟨Z1148,(R (R Z4098 u12 12) u76 76),(R (R Z7775 u64 64) u104 104),Z1148⟩,⟨Z1821,(R (R Z5022 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z6084 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3452,(R Z7103 u71 71),(R u39 Z319 39)⟩,⟨Z1349,Z4318,Z1349,Z1349⟩,⟨(R u56 Z2042 56),Z5216,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2769,Z6406,Z2769,Z2769⟩⟩,⟨⟨(R Z692 u16 16),Z3649,(R Z7494 u44 44),(R Z692 u16 16)⟩,⟨Z1461,Z4599,Z1461,Z1461⟩,⟨Z2282,Z5389,Z2282,Z2282⟩,⟨Z2961,(R Z6598 u64 64),Z2961,Z2961⟩⟩,⟨⟨Z972,Z3858,(R Z7613 u44 44),Z972⟩,⟨(R u93 Z1583 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),Z5715,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,(R (R Z6739 u68 68) u71 71),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,(R (R Z6895 u70 70) u71 71),(R u1 Z41 1)⟩,⟨Z1187,(R (R Z4120 u12 12) u76 76),(R Z7803 u104 104),Z1187⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5049 u12 12) u76 76),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2613 113),(R (R Z6166 u64 64) u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z3496,(R (R Z7148 u71 71) u104 104),Z476⟩,⟨Z1375,Z4368,Z1375,Z1375⟩,⟨Z2146,Z5272,Z2146,Z2146⟩,⟨(R u56 Z2792 56),(R Z6446 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z3712,Z7533,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1484 93),Z4682,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5471,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,(R Z6632 u44 44),Z2987,Z2987⟩⟩,⟨⟨Z999,Z3881,Z7699,Z999⟩,⟨(R u88 Z1641 88),(R (R Z4959 u12 12) u76 76),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u80 Z2474 80),Z5788,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3086,(R (R Z6778 u64 64) u68 68),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R (R Z7001 u70 70) u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z4184,Z7835,(R u93 Z1286 93)⟩,⟨Z1939,Z5092,Z1939,Z1939⟩,⟨Z2663,Z6244,Z2663,Z2663⟩⟩,⟨⟨(R Z509 u76 76),Z3542,(R Z7214 u64 64),(R Z509 u76 76)⟩,⟨Z1403,Z4467,Z1403,Z1403⟩,⟨Z2184,Z5322,Z2184,Z2184⟩,⟨(R (R Z2837 u103 103) u120 120),Z6520,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z905,Z3761,Z7552,Z905⟩,⟨Z1500,(R (R Z4904 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5546,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,Z6668,Z3005,Z3005⟩⟩,⟨⟨(R Z1039 u68 68),(R (R Z4059 u12 12) u76 76),(R Z7716 u44 44),(R Z1039 u68 68)⟩,⟨Z1712,(R (R Z4978 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z5974 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3102,(R Z6813 u68 68),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3372,(R (R Z7060 u71 71) u104 104),(R (R Z244 u70 70) u71 71)⟩,⟨Z1327,Z4234,Z1327,Z1327⟩,⟨(R u39 Z1986 39),Z5172,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2720 113),Z6366,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z556,Z3596,(R Z7291 u64 64),Z556⟩,⟨Z1426,Z4546,Z1426,Z1426⟩,⟨Z2232,Z5360,Z2232,Z2232⟩,⟨(R u49 Z2908 49),Z6564,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z936,Z3827,(R Z7590 u44 44),Z936⟩,⟨(R u93 Z1534 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z5615,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3032,Z6704,Z3032,Z3032⟩⟩,⟨⟨Z1101,(R (R Z4076 u12 12) u76 76),(R (R Z7741 u44 44) u104 104),Z1101⟩,⟨Z1763,(R (R Z5000 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u49 Z2526 49),(R Z6010 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3182 u64 64),(R Z6845 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,(R Z6851 u68 68),(R u1 Z5 1)⟩,⟨(R Z1118 u24 24),(R (R Z4081 u12 12) u76 76),(R Z7748 u44 44),(R Z1118 u24 24)⟩,⟨Z1799,(R (R Z5006 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z6024 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3384,(R Z7086 u71 71),Z267⟩,⟨Z1335,Z4252,Z1335,Z1335⟩,⟨(R u39 Z1996 39),Z5185,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2738 56),(R Z6376 u44 44),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z561 u76 76),Z3617,Z7349,(R Z561 u76 76)⟩,⟨(R Z1438 u12 12),Z4552,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2239,Z5375,Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R Z6571 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z953,Z3835,Z7601,Z953⟩,⟨(R u29 Z1555 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z5658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,(R (R Z6714 u68 68) u70 70),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3246,(R Z6870 u68 68),(R u65 Z28 65)⟩,⟨Z1167,(R (R Z4103 u12 12) u76 76),Z7783,Z1167⟩,⟨Z1830,(R (R Z5028 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z6108 u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3460,(R Z7124 u71 71),(R u1 Z414 1)⟩,⟨Z1355,Z4332,Z1355,Z1355⟩,⟨(R u45 Z2089 45),Z5234,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,Z6416,Z2780,Z2780⟩⟩,⟨⟨(R Z745 u16 16),Z3675,Z7513,(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),Z4618,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u76 76),Z5411,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2970,(R Z6606 u104 104),Z2970,Z2970⟩⟩,⟨⟨Z983,Z3864,Z7618,Z983⟩,⟨(R u93 Z1594 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2433 u103 103),Z5741,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3074 u64 64),(R (R Z6745 u68 68) u71 71),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3311 u120 120),(R Z6949 u70 70),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4132,(R (R Z7811 u64 64) u104 104),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5059,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2626,Z6200,Z2626,Z2626⟩⟩,⟨⟨(R Z485 u12 12),Z3505,(R (R (R Z7157 u44 44) u64 64) u71 71),(R Z485 u12 12)⟩,⟨Z1382,Z4415,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z5284,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6500,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3722,(R Z7540 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z4690,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5500,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,(R Z6642 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R Z1011 u24 24),Z3886,(R (R Z7705 u44 44) u104 104),(R Z1011 u24 24)⟩,⟨(R u80 Z1651 80),(R (R Z4965 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2492 49),Z5845,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3091,(R (R Z6798 u68 68) u104 104),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3331,(R (R (R Z7009 u44 44) u70 70) u104 104),(R u65 Z129 65)⟩,⟨Z1304,Z4196,Z7846,Z1304⟩,⟨Z1956,Z5101,Z1956,Z1956⟩,⟨(R Z2677 u120 120),Z6272,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z525,Z3572,Z7239,Z525⟩,⟨Z1410,Z4510,Z1410,Z1410⟩,⟨Z2189,Z5337,Z2189,Z2189⟩,⟨(R u56 Z2846 56),(R Z6531 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z922,Z3767,(R Z7563 u64 64),Z922⟩,⟨(R u29 Z1505 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z5570,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3012,Z6680,Z3012,Z3012⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4064 u12 12) u76 76),Z7723,(R u29 Z1056 29)⟩,⟨Z1737,(R (R Z4986 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R Z5987 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6832 u44 44) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3207,(R (R Z6855 u64 64) u68 68),(R u1 Z15 1)⟩,⟨(R u88 Z1125 88),(R (R Z4085 u12 12) u76 76),Z7761,(R u88 Z1125 88)⟩,⟨(R Z1812 u103 103),(R (R Z5011 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6046 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3417,(R Z7091 u71 71),(R Z271 u8 8)⟩,⟨Z1342,Z4274,Z1342,Z1342⟩,⟨(R u39 Z2002 39),Z5197,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2747 56),Z6384,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3632,(R (R Z7376 u64 64) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1443,Z4568,Z1443,Z1443⟩,⟨Z2270,Z5380,Z2270,Z2270⟩,⟨Z2947,Z6578,Z2947,Z2947⟩⟩,⟨⟨Z959,Z3848,(R (R Z7605 u44 44) u104 104),Z959⟩,⟨(R u29 Z1565 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5675,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3046,(R (R (R Z6723 u68 68) u70 70) u104 104),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3261,(R (R Z6877 u64 64) u68 68),(R u65 Z34 65)⟩,⟨(R Z1172 u24 24),(R (R Z4112 u12 12) u76 76),(R Z7793 u64 64),(R Z1172 u24 24)⟩,⟨(R Z1839 u44 44),(R (R Z5040 u12 12) u76 76),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2590 49),(R Z6132 u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3465,(R (R Z7137 u71 71) u104 104),(R u65 Z441 65)⟩,⟨Z1359,Z4349,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z5255,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2784 u120 120),Z6426,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z757 80),Z3684,Z7517,(R u80 Z757 80)⟩,⟨(R u29 Z1473 29),Z4655,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z5433,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,(R Z6616 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z988,Z3874,(R Z7626 u64 64),Z988⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4951 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5774,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3079,(R Z6755 u68 68),Z3079,Z3079⟩⟩⟩,⟨⟨⟨Z88,(R Z3315 u120 120),(R Z6954 u70 70),Z88⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4148,(R (R Z7822 u44 44) u64 64),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z1906 109),Z5070,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2639 56),Z6212,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z502,Z3521,(R Z7165 u71 71),Z502⟩,⟨Z1389,Z4436,Z1389,Z1389⟩,⟨Z2171,Z5302,Z2171,Z2171⟩,⟨(R u39 Z2804 39),(R Z6508 u44 44),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3737,(R Z7544 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z4703,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z5523,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,(R (R Z6651 u44 44) u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u88 Z1020 88),(R (R Z4051 u12 12) u76 76),(R Z7709 u104 104),(R u88 Z1020 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),Z5942,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3095,(R Z6802 u68 68),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3339,(R (R (R Z7021 u44 44) u64 64) u70 70),(R (R Z163 u8 8) u12 12)⟩,⟨Z1315,Z4210,Z1315,Z1315⟩,⟨(R (R Z1973 u70 70) u104 104),Z5143,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2681,Z6284,Z2681,Z2681⟩⟩,⟨⟨(R Z533 u12 12),Z3581,(R Z7249 u104 104),(R Z533 u12 12)⟩,⟨Z1414,Z4527,Z1414,Z1414⟩,⟨(R Z2210 u44 44),Z5347,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6540 u104 104),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z926,Z3793,Z7582,Z926⟩,⟨(R u29 Z1509 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z5588,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3021,Z6684,Z3021,Z3021⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4068 u12 12) u76 76),(R Z7729 u64 64),(R u93 Z1076 93)⟩,⟨Z1755,(R (R Z4991 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z5996 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6837 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),(R (R Z6860 u68 68) u104 104),(R u65 Z20 65)⟩,⟨(R u88 Z1136 88),(R (R Z4094 u12 12) u76 76),(R Z7770 u104 104),(R u88 Z1136 88)⟩,⟨(R Z1817 u103 103),(R (R Z5018 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z6072 u70 70) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3428,(R Z7098 u71 71),(R u39 Z316 39)⟩,⟨Z1346,Z4280,Z1346,Z1346⟩,⟨(R u39 Z2035 39),Z5205,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2751,Z6396,Z2751,Z2751⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3642,Z7490,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1454,Z4594,Z1454,Z1454⟩,⟨Z2276,Z5385,Z2276,Z2276⟩,⟨Z2957,Z6588,Z2957,Z2957⟩⟩,⟨⟨Z968,Z3855,(R Z7609 u104 104),Z968⟩,⟨(R u29 Z1569 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5705,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3050,(R (R Z6735 u68 68) u71 71),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3294,(R (R Z6888 u70 70) u71 71),(R u1 Z38 1)⟩,⟨(R u88 Z1179 88),(R (R Z4117 u12 12) u76 76),(R (R Z7800 u44 44) u104 104),(R u88 Z1179 88)⟩,⟨Z1847,(R (R Z5045 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6148 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3491,(R (R (R Z7145 u44 44) u71 71) u104 104),Z459⟩,⟨Z1369,Z4364,Z1369,Z1369⟩,⟨Z2133,Z5262,Z2133,Z2133⟩,⟨(R u56 Z2789 56),Z6436,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z807 80),Z3707,Z7528,(R u80 Z807 80)⟩,⟨(R u29 Z1477 29),Z4668,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z5459,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2984,(R (R Z6627 u64 64) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z993,Z3878,(R Z7696 u64 64),Z993⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4955 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2468 80),Z5781,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3083,(R Z6768 u68 68),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,(R Z6965 u70 70),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z4164,(R Z7830 u44 44),(R u29 Z1255 29)⟩,⟨Z1934,Z5078,Z1934,Z1934⟩,⟨(R u56 Z2647 56),Z6224,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z506 u76 76),Z3536,Z7206,(R Z506 u76 76)⟩,⟨Z1396,Z4450,Z1396,Z1396⟩,⟨Z2180,Z5310,Z2180,Z2180⟩,⟨(R (R Z2834 u103 103) u120 120),Z6516,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z883,Z3758,(R Z7549 u44 44),Z883⟩,⟨(R u93 Z1497 93),Z4726,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5536,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3000,Z6658,Z3000,Z3000⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4056 u12 12) u76 76),(R Z7713 u44 44),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4974 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3099,(R (R Z6810 u68 68) u104 104),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3355,(R Z7039 u71 71),(R (R Z167 u8 8) u12 12)⟩,⟨Z1322,Z4219,Z1322,Z1322⟩,⟨(R u39 Z1980 39),Z5156,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2708 113),Z6352,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z3589,(R (R Z7271 u64 64) u104 104),Z551⟩,⟨Z1420,Z4534,Z1420,Z1420⟩,⟨Z2223,Z5354,Z2223,Z2223⟩,⟨(R u49 Z2895 49),Z6550,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,Z3801,Z7586,Z932⟩,⟨(R u93 Z1531 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z5608,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3029,Z6696,Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4073 u12 12) u76 76),Z7735,(R u93 Z1088 93)⟩,⟨Z1760,(R (R Z4996 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2523 49),(R (R Z6004 u44 44) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),(R (R Z6841 u44 44) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,(R (R Z6866 u44 44) u68 68),(R u65 Z24 65)⟩,⟨Z1160,(R (R Z4099 u12 12) u76 76),(R Z7776 u44 44),Z1160⟩,⟨Z1822,(R (R Z5023 u12 12) u76 76),Z1822,Z1822⟩,⟨Z2575,(R Z6088 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z320 39),Z3454,(R Z7104 u71 71),(R u39 Z320 39)⟩,⟨Z1350,Z4320,Z1350,Z1350⟩,⟨(R u56 Z2044 56),Z5217,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2770,Z6407,Z2770,Z2770⟩⟩,⟨⟨(R Z694 u16 16),Z3651,Z7495,(R Z694 u16 16)⟩,⟨(R Z1462 u76 76),Z4603,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2285,Z5401,Z2285,Z2285⟩,⟨Z2962,(R Z6599 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z979,Z3860,(R Z7614 u44 44),Z979⟩,⟨(R u93 Z1590 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z5716,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3056,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3302,(R (R (R Z6900 u64 64) u70 70) u71 71),(R u1 Z42 1)⟩,⟨(R Z1200 u71 71),Z4123,(R Z7804 u104 104),(R Z1200 u71 71)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5050 u12 12) u76 76),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z6168 u64 64) u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z477,Z3498,(R (R Z7150 u71 71) u104 104),Z477⟩,⟨Z1376,Z4374,Z1376,Z1376⟩,⟨Z2154,Z5274,Z2154,Z2154⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6448 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z3715,Z7535,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1485 93),Z4683,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5472,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,(R Z6634 u44 44),Z2988,Z2988⟩⟩,⟨⟨Z1003,Z3882,Z7700,Z1003⟩,⟨(R u88 Z1643 88),(R (R Z4960 u12 12) u76 76),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u80 Z2477 80),Z5797,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3087,(R Z6793 u68 68),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,(R Z7003 u70 70),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z4187,(R Z7836 u64 64),(R u93 Z1287 93)⟩,⟨Z1940,Z5096,Z1940,Z1940⟩,⟨Z2668,Z6252,Z2668,Z2668⟩⟩,⟨⟨Z510,Z3543,Z7216,Z510⟩,⟨Z1406,Z4472,Z1406,Z1406⟩,⟨Z2185,Z5329,Z2185,Z2185⟩,⟨(R (R Z2838 u103 103) u120 120),Z6524,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z906,Z3762,Z7553,Z906⟩,⟨(R u29 Z1501 29),(R (R Z4905 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5549,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R Z6672 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z1042,(R (R Z4060 u12 12) u76 76),(R (R Z7717 u44 44) u64 64),Z1042⟩,⟨Z1729,(R (R Z4979 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R Z5976 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3103,(R Z6814 u68 68),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z255,Z3373,(R Z7064 u71 71),Z255⟩,⟨Z1328,Z4247,Z1328,Z1328⟩,⟨(R u39 Z1987 39),Z5173,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2731,Z6368,Z2731,Z2731⟩⟩,⟨⟨Z557,Z3613,(R Z7312 u104 104),Z557⟩,⟨Z1428,Z4547,Z1428,Z1428⟩,⟨Z2235,Z5363,Z2235,Z2235⟩,⟨Z2916,(R Z6565 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z941,Z3829,Z7594,Z941⟩,⟨(R u93 Z1535 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z5616,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3033,(R Z6708 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z1105,(R (R Z4077 u12 12) u76 76),(R Z7742 u104 104),Z1105⟩,⟨Z1765,(R (R Z5001 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z6012 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3183,(R (R Z6847 u64 64) u68 68),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3200,(R Z6852 u68 68),(R u1 Z7 1)⟩,⟨(R Z1119 u24 24),(R (R Z4082 u12 12) u76 76),(R (R Z7753 u44 44) u64 64),(R Z1119 u24 24)⟩,⟨Z1800,(R (R Z5007 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3385,(R (R Z7087 u71 71) u104 104),(R Z268 u8 8)⟩,⟨Z1336,Z4254,Z1336,Z1336⟩,⟨(R u39 Z1998 39),Z5186,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2742,Z6378,Z2742,Z2742⟩⟩,⟨⟨(R Z562 u76 76),Z3618,(R Z7352 u64 64),(R Z562 u76 76)⟩,⟨(R Z1439 u12 12),Z4556,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2240,Z5376,Z2240,Z2240⟩,⟨(R u113 Z2939 113),(R Z6572 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z954,Z3842,Z7602,Z954⟩,⟨(R u29 Z1556 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5666,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3042,(R (R Z6717 u68 68) u70 70),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3258,(R Z6871 u68 68),(R u65 Z30 65)⟩,⟨(R Z1169 u24 24),(R (R Z4104 u12 12) u76 76),Z7784,(R Z1169 u24 24)⟩,⟨Z1831,(R (R Z5036 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R Z6114 u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3462,(R (R Z7127 u64 64) u71 71),(R u1 Z415 1)⟩,⟨Z1356,Z4336,Z1356,Z1356⟩,⟨Z2107,Z5247,Z2107,Z2107⟩,⟨(R Z2781 u120 120),(R Z6418 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z747 u16 16),Z3677,(R Z7514 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),Z4619,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2294 u76 76),Z5417,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2973,(R Z6608 u104 104),Z2973,Z2973⟩⟩,⟨⟨Z984,Z3866,Z7619,Z984⟩,⟨(R u93 Z1595 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z5742,Z2435,Z2435⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z6747 u64 64) u68 68) u71 71),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3312 u120 120),(R Z6950 u70 70),(R u65 Z70 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4136,(R (R Z7814 u64 64) u104 104),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u45 Z1879 45),Z5066,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,(R Z6204 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z491,Z3506,(R Z7158 u71 71),Z491⟩,⟨Z1383,Z4416,Z1383,Z1383⟩,⟨(R Z2160 u44 44),Z5293,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u39 Z2801 39),(R Z6502 u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3724,(R Z7541 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z4691,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5501,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R Z6644 u44 44),Z2993,Z2993⟩⟩,⟨⟨(R Z1015 u24 24),(R (R Z3899 u12 12) u76 76),(R Z7706 u104 104),(R Z1015 u24 24)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4966 u12 12) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2493 49),Z5846,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3092,(R (R Z6799 u44 44) u68 68),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,(R (R Z7010 u70 70) u104 104),(R u65 Z130 65)⟩,⟨Z1307,Z4198,(R Z7847 u64 64),Z1307⟩,⟨Z1967,Z5110,Z1967,Z1967⟩,⟨Z2678,Z6274,Z2678,Z2678⟩⟩,⟨⟨Z529,Z3575,(R Z7240 u104 104),Z529⟩,⟨Z1411,Z4513,Z1411,Z1411⟩,⟨Z2203,Z5339,Z2203,Z2203⟩,⟨(R u56 Z2852 56),(R Z6532 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z923,Z3771,Z7579,Z923⟩,⟨(R u29 Z1506 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z5576,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3015,Z6681,Z3015,Z3015⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4065 u12 12) u76 76),Z7725,(R u29 Z1057 29)⟩,⟨Z1749,(R (R Z4988 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z5988 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6833 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3208,(R (R (R Z6856 u44 44) u68 68) u104 104),(R u1 Z16 1)⟩,⟨Z1128,(R (R Z4086 u12 12) u76 76),(R Z7762 u64 64),Z1128⟩,⟨(R Z1813 u103 103),(R (R Z5012 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R Z6052 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3420,(R Z7092 u71 71),(R Z273 u8 8)⟩,⟨Z1343,Z4276,Z1343,Z1343⟩,⟨(R u39 Z2003 39),Z5198,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 Z2748 56),Z6386,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3633,(R (R Z7382 u44 44) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1446,Z4583,Z1446,Z1446⟩,⟨Z2271,Z5381,Z2271,Z2271⟩,⟨Z2949,Z6580,Z2949,Z2949⟩⟩,⟨⟨Z960,Z3849,(R Z7606 u104 104),Z960⟩,⟨(R u29 Z1566 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z5679,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3047,(R (R Z6725 u68 68) u70 70),Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R (R Z6880 u64 64) u68 68),Z35⟩,⟨(R Z1173 u24 24),(R (R Z4114 u12 12) u76 76),(R Z7796 u64 64),(R Z1173 u24 24)⟩,⟨(R Z1840 u44 44),(R (R Z5041 u12 12) u76 76),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2591 49),(R (R Z6140 u71 71) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3467,(R (R Z7138 u44 44) u71 71),(R u65 Z446 65)⟩,⟨Z1360,Z4350,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5256,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6428,Z2785,Z2785⟩⟩,⟨⟨(R Z776 u71 71),Z3688,Z7518,(R Z776 u71 71)⟩,⟨(R u29 Z1474 29),Z4656,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z5441,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2979,(R Z6620 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z989,Z3875,(R Z7629 u64 64),Z989⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4952 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5777,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,(R (R Z6756 u68 68) u104 104),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3316 u120 120),(R Z6955 u70 70),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4152,(R Z7825 u44 44),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1924,Z5071,Z1924,Z1924⟩,⟨(R u56 Z2640 56),Z6214,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z503,Z3527,(R Z7168 u71 71),Z503⟩,⟨Z1391,Z4442,Z1391,Z1391⟩,⟨Z2176,Z5304,Z2176,Z2176⟩,⟨(R u39 Z2807 39),Z6510,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3739,(R (R Z7545 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z4706,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5527,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R (R Z6652 u44 44) u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u88 Z1022 88),(R (R Z4052 u12 12) u76 76),(R Z7710 u104 104),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4970 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),(R Z5950 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3096,(R (R Z6805 u64 64) u68 68),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3351,(R Z7023 u70 70),(R Z164 u8 8)⟩,⟨Z1316,Z4211,Z1316,Z1316⟩,⟨(R (R Z1974 u70 70) u104 104),Z5146,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z534 u12 12),Z3582,(R Z7257 u104 104),(R Z534 u12 12)⟩,⟨Z1415,Z4531,Z1415,Z1415⟩,⟨(R Z2211 u44 44),Z5349,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6542 u44 44),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z927,Z3794,Z7583,Z927⟩,⟨(R u29 Z1510 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z5592,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3023,(R Z6686 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4070 u12 12) u76 76),(R Z7731 u64 64),(R u93 Z1077 93)⟩,⟨Z1756,(R (R Z4992 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6838 u64 64) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3233 u64 64),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u65 Z21 65)⟩,⟨Z1139,(R (R Z4095 u12 12) u76 76),(R Z7771 u104 104),Z1139⟩,⟨Z1818,(R (R Z5019 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z6080 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3430,(R (R Z7099 u71 71) u104 104),Z317⟩,⟨Z1347,Z4294,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5207,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2754,(R Z6398 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z671,Z3644,Z7492,Z671⟩,⟨Z1457,Z4595,Z1457,Z1457⟩,⟨Z2279,Z5387,Z2279,Z2279⟩,⟨Z2958,Z6592,Z2958,Z2958⟩⟩,⟨⟨Z970,Z3856,(R (R Z7611 u64 64) u104 104),Z970⟩,⟨(R u93 Z1580 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z5708,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,(R (R Z6737 u68 68) u71 71),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3296,(R (R Z6892 u70 70) u71 71),(R u1 Z39 1)⟩,⟨(R u88 Z1181 88),(R (R Z4118 u12 12) u76 76),(R (R Z7801 u44 44) u104 104),(R u88 Z1181 88)⟩,⟨Z1852,(R (R Z5046 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z6150 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3493,(R (R Z7146 u71 71) u104 104),Z465⟩,⟨Z1370,Z4366,Z1370,Z1370⟩,⟨Z2136,Z5263,Z2136,Z2136⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6440,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3708,(R Z7531 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1479 29),Z4671,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2312 45),Z5462,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,(R (R Z6628 u64 64) u104 104),Z2985,Z2985⟩⟩,⟨⟨Z997,Z3879,(R Z7697 u104 104),Z997⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4956 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2471 80),Z5782,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3084,(R Z6770 u68 68),Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,(R (R Z6984 u70 70) u104 104),(R u1 Z99 1)⟩,⟨(R u29 Z1267 29),Z4169,(R (R Z7831 u44 44) u64 64),(R u29 Z1267 29)⟩,⟨Z1936,Z5083,Z1936,Z1936⟩,⟨Z2652,Z6228,Z2652,Z2652⟩⟩,⟨⟨(R Z507 u76 76),Z3538,(R Z7207 u104 104),(R Z507 u76 76)⟩,⟨Z1400,Z4458,Z1400,Z1400⟩,⟨Z2182,Z5312,Z2182,Z2182⟩,⟨(R Z2835 u120 120),Z6518,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z894,Z3759,(R Z7550 u44 44),Z894⟩,⟨(R u93 Z1498 93),Z4730,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z5537,Z2329,Z2329⟩,⟨Z3002,Z6660,Z3002,Z3002⟩⟩,⟨⟨Z1030,(R (R Z4057 u12 12) u76 76),(R Z7714 u44 44),Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4976 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5964 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3100,(R (R Z6811 u44 44) u68 68),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3357,(R Z7040 u71 71),(R u1 Z195 1)⟩,⟨Z1323,Z4220,Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z5158,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2713 113),Z6358,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z3591,(R (R Z7277 u44 44) u64 64),Z554⟩,⟨Z1422,Z4535,Z1422,Z1422⟩,⟨Z2224,Z5357,Z2224,Z2224⟩,⟨(R u49 Z2901 49),Z6552,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z933,Z3823,(R Z7587 u64 64),Z933⟩,⟨(R u93 Z1532 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z5611,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,(R Z6698 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z1091,(R (R Z4074 u12 12) u76 76),Z7739,Z1091⟩,⟨Z1761,(R (R Z4997 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z6006 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),(R Z6842 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3242,(R (R Z6867 u44 44) u68 68),(R u65 Z25 65)⟩,⟨Z1161,(R (R Z4100 u12 12) u76 76),(R Z7778 u44 44),Z1161⟩,⟨Z1824,(R (R Z5024 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R Z6092 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3455,(R (R Z7106 u64 64) u71 71),(R Z321 u8 8)⟩,⟨Z1351,Z4322,Z1351,Z1351⟩,⟨(R u56 Z2047 56),Z5225,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2777,Z6408,Z2777,Z2777⟩⟩,⟨⟨(R Z695 u16 16),Z3656,Z7496,(R Z695 u16 16)⟩,⟨(R Z1463 u76 76),Z4604,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2290 u76 76),Z5403,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2964,(R Z6600 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z980,Z3861,(R Z7615 u44 44),Z980⟩,⟨(R u93 Z1591 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z5720,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3061,(R (R (R Z6741 u44 44) u68 68) u71 71),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3303,(R Z6903 u70 70),(R u1 Z43 1)⟩,⟨(R u88 Z1228 88),Z4124,(R Z7805 u104 104),(R u88 Z1228 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5054 u12 12) u76 76),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2615 113),Z6172,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3500,(R (R (R Z7151 u64 64) u71 71) u104 104),Z478⟩,⟨Z1378,Z4378,Z1378,Z1378⟩,⟨Z2156,Z5275,Z2156,Z2156⟩,⟨(R u56 Z2794 56),Z6496,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3716,Z7536,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1486 93),Z4686,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,(R Z6636 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z1004,Z3883,Z7701,Z1004⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4961 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u80 Z2480 80),Z5799,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3088,(R Z6795 u68 68),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R Z7005 u70 70),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z4188,(R Z7839 u64 64),(R u93 Z1292 93)⟩,⟨Z1943,Z5097,Z1943,Z1943⟩,⟨Z2669,Z6256,Z2669,Z2669⟩⟩,⟨⟨(R Z511 u76 76),Z3564,Z7217,(R Z511 u76 76)⟩,⟨Z1407,Z4490,Z1407,Z1407⟩,⟨Z2186,Z5330,Z2186,Z2186⟩,⟨(R Z2839 u103 103),Z6527,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z907,Z3763,(R Z7556 u64 64),Z907⟩,⟨(R u29 Z1502 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z5550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3008,Z6674,Z3008,Z3008⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4061 u12 12) u76 76),Z7718,(R u29 Z1044 29)⟩,⟨Z1730,(R (R Z4980 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R Z5978 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3104,(R (R Z6817 u64 64) u68 68),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z256,Z3375,(R Z7082 u71 71),Z256⟩,⟨Z1329,Z4248,Z1329,Z1329⟩,⟨(R u39 Z1990 39),Z5175,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2734,(R Z6370 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z558,Z3614,(R Z7313 u44 44),Z558⟩,⟨Z1431,Z4548,Z1431,Z1431⟩,⟨Z2236,Z5368,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z6566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z942,Z3830,(R Z7597 u104 104),Z942⟩,⟨(R u93 Z1536 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z5644,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3034,(R Z6710 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z1114,(R (R Z4078 u12 12) u76 76),(R Z7743 u104 104),Z1114⟩,⟨(R u39 Z1770 39),(R (R Z5002 u12 12) u76 76),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R Z6014 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3195,(R (R Z6848 u68 68) u104 104),Z3195,Z3195⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38896 ok38896)
