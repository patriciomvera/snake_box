import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s39645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389566573) (lf 8781541969884674048014) (lf 57349)) (node (lf 1302559) (lf 711654507528044572) (lf 1044943972181147718) (lf 1302559)) (node (lf 4362575925) (lf 1134993975972691998) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1130504673351368752) (lf 778323) (lf 778323))) (node (node (lf 7305658333200028598407) (lf 3359007) (lf 9076536757075279380502) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 963875879145463872) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 9298122893429356281928) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101296848) (lf 1044949473161969744) (lf 15101296848) (lf 15101296848))) (node (node (lf 10134659219) (lf 3457357) (lf 1044943972181000224) (lf 10134659219)) (node (lf 131403519221931) (lf 138549069316126) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 1044920335097200652) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 828737101985218568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782210711) (lf 3473791) (lf 828759094365454384) (lf 118209782210711)) (node (lf 101717107957911) (lf 15033417824) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 137998776336406) (lf 14430134419) (lf 14430134419)) (node (lf 7047094321) (lf 936825693675978764) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1335435) (lf 1024097) (lf 936830091722489876) (lf 1335435)) (node (lf 53330676293663) (lf 878296495940796446) (lf 9076861048134287851600) (lf 53330676293663)) (node (lf 12684992669) (lf 9297978763947629002798) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1130537658700693552) (lf 1663131) (lf 1663131))) (node (node (lf 13490135177) (lf 3227943) (lf 8707745990788493377558) (lf 13490135177)) (node (lf 1044931881714614408) (lf 1135019264605519939) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127008023044231) (lf 698136016694919176) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 138005084799064) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840614172431630340) (lf 3178841) (lf 1108016358136594464) (lf 83418980840614172431630340)) (node (lf 3288719405) (lf 109962840309806) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 1130494775464869902) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 7305703361494888349704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48929945346057) (lf 11678277678) (lf 1071953475720118320) (lf 48929945346057)) (node (lf 35737953558581) (lf 7527136356769936703512) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 107756703186971) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781667380) (lf 8707754992490189996044) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305793440084505690132) (lf 9463472261)) (node (lf 55528894341157) (lf 89620801896478) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292319) (lf 7822320306140008218676) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 1130537659237564472) (lf 15101304989) (lf 15101304989))) (node (node (lf 9887797121270128132100) (lf 3408183) (lf 936838887815544864) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 891797947497889800) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 1108015261108060268) (lf 7852564517) (lf 7852564517))) (node (node (lf 7822122132367603810436) (lf 3162467) (lf 8560181053094384680996) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 105565330604086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 1130538755930636302) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 8707754990291166740488) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 14362632278) (lf 8707755016679445807160) (lf 101715094462613)) (node (lf 12416639129) (lf 864776898818342940) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151174) (lf 792723704772952100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260759) (lf 7305586271203111387150) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543626759) (lf 3490067) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 878307492533633076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 778271) (lf 1130538759554515012) (lf 778271) (lf 778271))) (node (node (lf 3154239499) (lf 3408193) (lf 891813885987192864) (lf 3154239499)) (node (lf 6936768500368374268044) (lf 112160655638556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 698139315498287116) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 666607513789169672) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517438318590189256710) (lf 3162487) (lf 792724799788285990) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 117661166649416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794705) (lf 1130531059751780372) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 5534662810227242549260) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 878288798956634136) (lf 936856480538820676) (lf 1269899)) (node (lf 1548467) (lf 810734802801426462) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 6789140487533087719438) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 548871) (lf 1139548161054572732) (lf 1062927584633487374) (lf 548871)) (node (lf 86441664369572614550798350) (lf 819744752848519196) (lf 8707908146763358076998) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 819749698637578284) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130512369932877872) (lf 1827037) (lf 1827037))) (node (node (lf 1188963496369373188) (lf 3490079) (lf 7305703369191469744150) (lf 1188963496369373188)) (node (lf 12416589989) (lf 105561572532288) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 1135023662786642004) (lf 125907840311429) (lf 125907840311429)) (node (lf 827427) (lf 1071971070926241872) (lf 827427) (lf 827427))) (node (node (lf 14161207443) (lf 3457359) (lf 1044949469739221024) (lf 14161207443)) (node (lf 131403519221903) (lf 100067101294636) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 1071941932861472780) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 1044909887320227848) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 882802289893998640) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 7084252369413516525592) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610195) (lf 1130533258909286422) (lf 64327403610195) (lf 64327403610195)) (node (lf 111830139851395719213236274) (lf 7674584201973245181964) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1071938082556870676) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 819741998096760862) (lf 1071986461069115480) (lf 53330676293657)) (node (lf 1564735) (lf 9298059828740921819182) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741))) (node (node (lf 80396297311661228071944203) (lf 3375405) (lf 936831191771381782) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 1008922875703066708) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 698140414741495816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1130533264412213352) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 3342681) (lf 7305703376888051138596) (lf 117108257235091)) (node (lf 11879702701) (lf 123156980039726) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 882790748645785614) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 7305739390291907379208) (lf 8389500973) (lf 8389500973))) (node (node (lf 48930482233365) (lf 12885450816) (lf 8781695110963702595632) (lf 48930482233365)) (node (lf 11511056563710617616408) (lf 7896107267041817853976) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1098999269653364932) (lf 138001997414432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 1044912086343942156) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3293449) (lf 7674737328758622568468) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 878307491996762156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222010401) (lf 918833288486420532) (lf 35738222010401) (lf 35738222010401)) (node (lf 16980353229) (lf 936856485035114564) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3211577) (lf 91265370996768) (lf 95118293049477)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 137997836812296) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1108016360619688046) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 936838888352776228) (lf 7822230220957885309060)) (node (lf 33538930286629) (lf 117659958689846) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449698375) (lf 792718756500865044) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 936823495189987336) (lf 1957999) (lf 1957999))) (node (node (lf 84122707067016) (lf 15033172035) (lf 8560226100085774745656) (lf 84122707067016)) (node (lf 12416622745) (lf 8265042150715703230492) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 1130512369127571492) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390070) (lf 9076473702282449567758) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 828744798566613014) (lf 4764917767)) (node (lf 11745419399) (lf 864791194952532022) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 138001997561926) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911371) (lf 3260741) (lf 1062950674377408544) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 138548935098396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 738675560435449868) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 666607517547266056) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 3342711) (lf 8707745999584586399782) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 1130538756333289492) (lf 6510223433) (lf 6510223433)) (node (lf 909417) (lf 7674485122781442850828) (lf 909417) (lf 909417))) (node (node (lf 85835946946058649289785356) (lf 878307490654584856) (lf 1062957271447437380) (lf 85835946946058649289785356)) (node (lf 1564851) (lf 819742002056183838) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 91269867700262) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306679992) (lf 8560027918612425900046) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 1204357) (lf 8523800639) (lf 9076870019049658892302) (lf 1204357)) (node (lf 999886538786652302) (lf 900805692213452828) (lf 8781713137456840015942) (lf 999886538786652302)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 138000521166896) (lf 1810587) (lf 1810587))) (node (node (lf 1188989885655097350) (lf 3178789) (lf 7674674279463350894614) (lf 1188989885655097350)) (node (lf 15637880997) (lf 954873077803057219) (lf 15637880997) (lf 15637880997)) (node (lf 8412670170696942895236) (lf 137998641618964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1107999867945271376) (lf 1892581) (lf 1892581))) (node (node (lf 29139004465171) (lf 3424597) (lf 129749620555808) (lf 29139004465171)) (node (lf 7010555477762724118670) (lf 116559775957036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132458639373) (lf 1107970729880502284) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908965) (lf 7231862342004387381256) (lf 1908965) (lf 1908965))) (node (node (lf 18143619768341) (lf 10469531676) (lf 8560181059691454447664) (lf 18143619768341)) (node (lf 135801968320663) (lf 711652312464211992) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610133) (lf 1107970730551590934) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 7305649324896429572116) (lf 2483101701)) (node (lf 10625756967207516209176) (lf 900806791725080606) (lf 9003074085033454960744) (lf 10625756967207516209176)) (node (lf 8523341879) (lf 1008901982499110958) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 101165472350264) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3408175) (lf 1062931982679998486) (lf 11476787339)) (node (lf 11745452171) (lf 117658683949142) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 747682759421771784) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1130537662458789992) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657349) (lf 3473755) (lf 7674674287159932289060) (lf 86321931657349)) (node (lf 105564995961004) (lf 105565196386356) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 137998239465486) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 7674728314962298044424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31338296188937) (lf 13423370312) (lf 7674728341350577111096) (lf 31338296188937)) (node (lf 106115288719541) (lf 7379409283991684235292) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 127553751547936) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549845) (lf 9076861010750892507148) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 8781541973183208931348) (lf 13221666949)) (node (lf 12148056197) (lf 900815587817930787) (lf 12148056197) (lf 12148056197)) (node (lf 4362477601) (lf 864791192469504054) (lf 4362477601) (lf 4362477601)) (node (lf 6510338135) (lf 1130531062973005892) (lf 6510338135) (lf 6510338135))) (node (node (lf 774704907278172292) (lf 3359035) (lf 891809487940616224) (lf 774704907278172292)) (node (lf 130303739125925) (lf 10201579544) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 1130533257969762312) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 7674476113383164837896) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830433718291) (lf 3342697) (lf 9002947946860493013028) (lf 47830433718291)) (node (lf 64324987297813) (lf 109964048269376) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 882790749048438804) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909359) (lf 1062924286098604040) (lf 909359) (lf 909359))) (node (node (lf 1269787) (lf 16913031292) (lf 1071957873766629432) (lf 1269787)) (node (lf 1581241) (lf 7379472335485979164702) (lf 1581241) (lf 1581241)) (node (lf 122609976533143) (lf 1044925283906158628) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 882783596853854222) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 82469277925398) (lf 11208302727)) (node (lf 127005875298439) (lf 954863182198366262) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 963875881829974080) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 1130533262130511942) (lf 6510288929) (lf 6510288929))) (node (node (lf 95667109314694) (lf 3211591) (lf 936856480001851424) (lf 95667109314694)) (node (lf 61026184060967) (lf 98966650126366) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 828747552983023628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 6493929528659879837704) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 3416479) (lf 8707755006783841157158) (lf 118208171548823)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034097864) (lf 1130500273559961622) (lf 15034097864) (lf 15034097864)) (node (lf 7449747505) (lf 666609716570521612) (lf 7449747505) (lf 7449747505))) (node (node (lf 85837127663780156267462668) (lf 918841536568459288) (lf 8707908145663846449220) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 864777998329970718) (lf 1466539) (lf 1466539)) (node (lf 53332287332377) (lf 1062940781927301158) (lf 53332287332377) (lf 53332287332377)) (node (lf 1024123) (lf 8781442890692871716878) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 8523849793) (lf 675621313871790100) (lf 1204359)) (node (lf 35736342749213) (lf 963856087936163868) (lf 1044949469739286608) (lf 35736342749213)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1130533260654116912) (lf 1826971) (lf 1826971))) (node (node (lf 13490004103) (lf 3309861) (lf 9076626829067826954262) (lf 13490004103)) (node (lf 15637815433) (lf 109959619084355) (lf 15637815433) (lf 15637815433)) (node (lf 56630687899719) (lf 130852286586990) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876131) (lf 138004547862616) (lf 1876131) (lf 1876131))) (node (node (lf 46732801155093) (lf 3408215) (lf 1062977062656868384) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 11543756844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827885064449117683724) (lf 698140415144149006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 7231871349203642138632) (lf 15906726091) (lf 15906726091))) (node (node (lf 18143619768329) (lf 13087522846) (lf 936845485422542896) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 137999849668640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 882782498684698636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 828743701202665492) (lf 4630618117)) (node (lf 1368227) (lf 954849988058832926) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 7822284277342989189172) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 1062950677531951160) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740957888523) (lf 3309873) (lf 9076843001849941131286) (lf 24740957888523)) (node (lf 26941055131685) (lf 86871619387416) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 828747552714588168) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 1130534364192292972) (lf 7852630117) (lf 7852630117))) (node (node (lf 117110136316053) (lf 3375457) (lf 882795692824231972) (lf 117110136316053)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 1071941932995690510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 8781532959386884407304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054144109948558278664) (lf 13691805772) (lf 9076680890955053170744) (lf 84628054144109948558278664)) (node (lf 106115288719513) (lf 7379508363183486566428) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254343) (lf 135250333057056) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 666610816082149390) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 1062930883168370708) (lf 1006706695)) (node (lf 1368103) (lf 918841538044854318) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 918834387998048310) (lf 106115624304824) (lf 106115624304824)) (node (lf 778327) (lf 1130534361507938372) (lf 778327) (lf 778327))) (node (node (lf 7527046286980775231620) (lf 3506491) (lf 1062946276330831904) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 98966515908636) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 1130537656016338952) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 7305550239107557474312) (lf 1892455) (lf 1892455))) (node (node (lf 30238650327059) (lf 3539315) (lf 1071946878650351652) (lf 30238650327059)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 1130517865612050452) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877742) (lf 8781695088973470040072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 221195) (lf 702645109250031640) (lf 891820484265033796) (lf 221195)) (node (lf 1007677) (lf 7895990176750040891422) (lf 1007677) (lf 1007677)) (node (lf 999917328870719638) (lf 1130500274633703462) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 1062927584633028622) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 1107967979624333334) (lf 13355835527)) (node (lf 11208532105) (lf 900827140743299136) (lf 11208532105) (lf 11208532105)) (node (lf 97926090784102505085681668) (lf 918844283602698312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095056) (lf 1107994370387132486) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1204243) (lf 3375433) (lf 1098986069003108384) (lf 1204243)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 936833944040112140) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 675614716802023432) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 3539325) (lf 8707908129171172032550) (lf 100615985488019)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (node (lf 7718232147) (lf 891797948437413910) (lf 7718232147) (lf 7718232147)) (node (lf 892977) (lf 8707538819708075819020) (lf 892977) (lf 892977))) (node (node (lf 990878240020267148) (lf 963853888912908312) (lf 936857580050448454) (lf 990878240020267148)) (node (lf 2056363) (lf 900806795349000222) (lf 2056363) (lf 2056363)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 882783598196326414) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 114852565098911132447113276) (lf 9076689875064563744782) (lf 155653)) (node (lf 18144022421519) (lf 878296495806578716) (lf 1062958370959065158) (lf 18144022421519)) (node (lf 4362575917) (lf 7084333445201925619756) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 882802294390292528) (lf 778315) (lf 778315))) (node (node (lf 1122313) (lf 3408159) (lf 7231871356900223533078) (lf 1122313)) (node (lf 12416508041) (lf 1008913531800387648) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 1135017065716875336) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877))) (node (node (lf 12013707411) (lf 3359055) (lf 1062958370958917664) (lf 12013707411)) (node (lf 97318524477583) (lf 10604232734) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1130531059214909452) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 882780298318970888) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 8560118009296671146032) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 16912466044) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929188018558074372242) (lf 1044920335768289302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 663601) (lf 1062926485121400844) (lf 663601) (lf 663601)))) (node (node (node (lf 1597579) (lf 1024065) (lf 81369766297620) (lf 1597579)) (node (lf 35736342732825) (lf 783715955963707422) (lf 1062977062656868440) (lf 35736342732825)) (node (lf 16980091053) (lf 819750798149206062) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1107982275759226928) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803497552822404) (lf 3260711) (lf 7674737329858134196246) (lf 900803497552822404)) (node (lf 1044936279761125512) (lf 112158642372675) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035945575462789314) (lf 1130481580922486792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 135250333057112) (lf 1990891) (lf 1990891))) (node (node (lf 83418980840616371656237060) (lf 3211609) (lf 1108019656671526944) (lf 83418980840616371656237060)) (node (lf 4362477615) (lf 112161863598126) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 792718756098211854) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 792708307113869320) (lf 1941613) (lf 1941613))) (node (node (lf 48932092846103) (lf 13087653934) (lf 1098975073886994480) (lf 48932092846103)) (node (lf 31339772813337) (lf 9298023787849274884120) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 107762541953056) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 936825694213242892) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 86869874860062) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 7896107282434980642868) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 1130538758749208632) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293049483) (lf 3424567) (lf 90165859352608) (lf 95118293049483)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852101) (lf 1130512367248523272) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 1108015258960576620) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822230220957885309074) (lf 3195235) (lf 8707755005684329529380) (lf 7822230220957885309074)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 738675560972320788) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930401964) (lf 8781541966586139164680) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094462601) (lf 14362001475) (lf 8781541992974418231352) (lf 101715094462601)) (node (lf 12953526453) (lf 7527172387765978988572) (lf 12953526453) (lf 12953526453)) (node (lf 103366625961301253300994070) (lf 828752501791981604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 65428660084791) (lf 675618015336906766) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617368583) (lf 3522835) (lf 738672804677025814) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 900818886352986164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 9298059838636526469184) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 936857584546742342) (lf 8523603999) (lf 8523603999))) (node (node (lf 2080497671) (lf 3547567) (lf 936849882931986464) (lf 2080497671)) (node (lf 8707709976289488486564) (lf 116558702215196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 6789068426640514777096) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 828753596807315494) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 123158724870216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 1062934734143586324) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976937) (lf 639588115048153100) (lf 7449976937) (lf 7449976937))) (node (node (lf 1286173) (lf 810731500307120152) (lf 8560226106682844512324) (lf 1286173)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 7305649321597894688782) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548160517701820) (lf 1071934784022446094) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 819740898585133084) (lf 8781695123058330501190) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 9298023798844391161900) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 936845489918836784) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143286557491204) (lf 3522847) (lf 792716003695263766) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 918844280247222307) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167502018) (lf 1135024762298269782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1130534362313244752) (lf 942183) (lf 942183))) (node (node (lf 14161436819) (lf 3539279) (lf 1062963868517138464) (lf 14161436819)) (node (lf 131403384971431) (lf 105564659515436) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1130534357749841932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 1062924286098145288) (lf 1908967) (lf 1908967))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 8560172052492199690288) (lf 7896026205551489900678)) (node (lf 135801968418967) (lf 7379400274593406222360) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133264076869) (lf 1071941933532561430) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 738667310608580620) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1098959680723746836) (lf 1089541)) (node (lf 10625612834976808796184) (lf 864780749256523806) (lf 1099008059235991640) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 900815591442022446) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 891813891691561016) (lf 8389402717) (lf 8389402717))) (node (node (lf 9597722763) (lf 3391789) (lf 8781587010278994346006) (lf 9597722763)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1130485978969063432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 1071984265065775208) (lf 1990819) (lf 1990819))) (node (node (lf 99516339626131) (lf 3359067) (lf 7674638258362913259556) (lf 99516339626131)) (node (lf 106114751783085) (lf 138550143057966) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960662733) (lf 891797947900542990) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 828737104132898824) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759285257) (lf 13087801408) (lf 8781713125362212110384) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 9298059816646293913624) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 990909030104334484) (lf 114359611818016) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662517) (lf 1062926485121859596) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3326217) (lf 891794095985967124) (lf 11074117765)) (node (lf 12148121765) (lf 900814494413422636) (lf 12148121765) (lf 12148121765)) (node (lf 35737953509409) (lf 954862085505450036) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832738461) (lf 107762542116932) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3227961) (lf 1071947978161569824) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 117657945423896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166948361) (lf 1044920334828765192) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3211625) (lf 8560226089090658467876) (lf 1237015)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449862215) (lf 1130500273425743892) (lf 7449862215) (lf 7449862215)) (node (lf 909419) (lf 8560226073697495678984) (lf 909419) (lf 909419))) (node (node (lf 101165338640532) (lf 15033983072) (lf 8707800052675719594040) (lf 101165338640532)) (node (lf 1515701) (lf 9298059818845317169180) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 936838892849070116) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386258998) (lf 738668406630514702) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 882787994900365334) (lf 4765048839)) (node (lf 15503581351) (lf 864791188510081078) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 9298113881832055013440) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1044943975603830854) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911367) (lf 3293509) (lf 1071957873766367264) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 10470015004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 747682759690207244) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 3449251) (lf 9076680881059448520742) (lf 118207768879251)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 747682760361295894) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449944145) (lf 639588118806249484) (lf 7449944145) (lf 7449944145))) (node (node (lf 85837127537679366701088780) (lf 900809545872900120) (lf 1071964470836396100) (lf 85837127537679366701088780)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 53332287348761) (lf 137999850078246) (lf 53332287348761) (lf 53332287348761)) (node (lf 16510681272) (lf 747675609374965774) (lf 16510681272) (lf 16510681272))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 675621310113693716) (lf 1335429)) (node (lf 999903581552459926) (lf 918820090991370268) (lf 9003074066341757288518) (lf 999903581552459926)) (node (lf 12953559221) (lf 7822338316140471222316) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1044931880975925296) (lf 1827027) (lf 1827027))) (node (node (lf 1188989885655097348) (lf 3195173) (lf 828744800714293270) (lf 1188989885655097348)) (node (lf 15637717129) (lf 963880284506996808) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 90170356359204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 127553751547992) (lf 1925349) (lf 1925349))) (node (node (lf 46731190509587) (lf 3473749) (lf 130849266401312) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 1130538755796418572) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908937) (lf 7305649318299359805448) (lf 1908937) (lf 1908937))) (node (node (lf 13745439023113) (lf 13087506460) (lf 8707755012281399296048) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 6715389545532692463640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7674584206371291693076) (lf 4630585349)) (node (lf 303139) (lf 918821190502998046) (lf 9076861061328427384936) (lf 303139)) (node (lf 4228243487) (lf 1135002772065714222) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 138001058037816) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3457327) (lf 1071939182068957206) (lf 13624270987)) (node (lf 15772016811) (lf 117660831432790) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1130494775062216712) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 1108013062084804712) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 3490139) (lf 828752497295687716) (lf 99516339658901)) (node (lf 3691421747) (lf 109963242962996) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1044920335231418382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 882780299661443080) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48930482233353) (lf 13690830883) (lf 882806687940509752) (lf 48930482233353)) (node (lf 12416639157) (lf 7895918118056491204636) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 138004279394336) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 5534689832924518449166) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 936830092259754004) (lf 13221798021)) (node (lf 15369412773) (lf 900815593925050414) (lf 15369412773) (lf 15369412773)) (node (lf 96716463925156082222497824) (lf 7896107283534492270646) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 794719) (lf 1062957274601717828) (lf 794719) (lf 794719))) (node (node (lf 918820095354028164) (lf 3391803) (lf 936845484885409824) (lf 918820095354028164)) (node (lf 130303739125901) (lf 86871887822876) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 1071941932593037320) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 3285391) (lf 9076734923155465437220) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 112163071557696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 891797948303196180) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 1071931485487562760) (lf 7449960495) (lf 7449960495))) (node (node (lf 237595) (lf 1335422) (lf 1107986671322464312) (lf 237595)) (node (lf 12953526425) (lf 7527046288075924013086) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068439) (lf 1062939682415673380) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880247) (lf 891790796242812942) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 1044917583901622294) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9298167925027583557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510223393) (lf 1071965573368102982) (lf 6510223393) (lf 6510223393))) (node (node (lf 95668115988618) (lf 3260743) (lf 107758045659168) (lf 95668115988618)) (node (lf 61026184060943) (lf 100066161770526) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 882790748511567884) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 6789077433839769534472) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 3441021) (lf 1044926379995103270) (lf 100615582834823)) (node (lf 65424767508519) (lf 123159530176596) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 1130504671606538262) (lf 123159329734856) (lf 123159329734856)) (node (lf 893033) (lf 8707529812508821061644) (lf 893033) (lf 893033))) (node (node (lf 103914386137229) (lf 954852741401444376) (lf 9076843027138708570180) (lf 103914386137229)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 48933972287513) (lf 1130533259983028262) (lf 48933972287513) (lf 48933972287513)) (node (lf 1040507) (lf 828740402667782158) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 1040481) (lf 828743699054985236) (lf 1335431)) (node (lf 53328528793629) (lf 1134992876326379548) (lf 1062963868517204048) (lf 53328528793629)) (node (lf 12685058221) (lf 7379517380278345973806) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1071953478740197424) (lf 2056403) (lf 2056403))) (node (node (lf 10268778629) (lf 3326245) (lf 7305793441184017317910) (lf 10268778629)) (node (lf 15637880969) (lf 109964250038344) (lf 15637880969) (lf 15637880969)) (node (lf 98531217821732469624815622) (lf 138005084799003) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 130852286480472) (lf 1925351) (lf 1925351))) (node (node (lf 46732801187861) (lf 3424599) (lf 1108013059601661984) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 85221680873486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 7305658325498614562824) (lf 15906726059) (lf 15906726059))) (node (node (lf 31338296188951) (lf 11544059948) (lf 8560226095687728234544) (lf 31338296188951)) (node (lf 9076653869361651826838) (lf 7379508360984463310872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 96767425511456) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 8560172032700990390284) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8707691946493453205524) (lf 2483200005)) (node (lf 1400995) (lf 963859941058854942) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130533261190987832) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3391797) (lf 9076861016248450646038) (lf 42334217805837)) (node (lf 24741897609229) (lf 94568200896536) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 1130504670667014152) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 1099008061853302892) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670533) (lf 3408225) (lf 8560172045895129923620) (lf 117108525670533)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1071934784895041550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 7674737322161552801800) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107210772) (lf 14228414548) (lf 7674737348549831868472) (lf 84628054252200188107210772)) (node (lf 12953526455) (lf 819740902544556060) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 135248185573408) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 8781316789903305113614) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543577607) (lf 3211535) (lf 1071938082557329428) (lf 1543577607)) (node (lf 56628540203047) (lf 954858784151855150) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115624304816) (lf 963870384271835190) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523604055) (lf 1098986071620747332) (lf 8523604055) (lf 8523604055))) (node (node (lf 918828892453707908) (lf 3522875) (lf 1071953475719790624) (lf 918828892453707908)) (node (lf 103915460010125) (lf 100066027552796) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 1107970729612066824) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 639585919782993928) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 3195253) (lf 1107975676206186532) (lf 47832446984211)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 85222083985428) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 8781713103371979554824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286299) (lf 878287699444989976) (lf 8560181070686570725444) (lf 1286299)) (node (lf 516139) (lf 783713205037154334) (lf 516139) (lf 516139)) (node (lf 1108007568553951382) (lf 1130504672680280102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1112522164304265398) (lf 1071934784021987342) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 7305649325995941199894) (lf 11208417415)) (node (lf 15637733541) (lf 918841539252813888) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 9298113886230101524552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313244) (lf 1130538759688732742) (lf 15101313244) (lf 15101313244))) (node (node (lf 1543675923) (lf 3375437) (lf 1107993268392067104) (lf 1543675923)) (node (lf 91277957943850287122169894) (lf 116558836432926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 614411) (lf 936825696562053132) (lf 614411) (lf 614411)) (node (lf 16577781959) (lf 8559964864919107715080) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 3383707) (lf 9076861025044543668262) (lf 118208171532435)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1130512368188047382) (lf 14430150867) (lf 14430150867)) (node (lf 7315529777) (lf 738667307118886924) (lf 7315529777) (lf 7315529777))) (node (node (lf 990895282651873428) (lf 1134990677303123992) (lf 8560226107782356140102) (lf 990895282651873428)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 12691792317210304249880) (lf 1107976778201088038) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056435) (lf 8560172033800502018062) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 548869) (lf 1139548161054703836) (lf 8781587005880947834894) (lf 548869)) (node (lf 86440483642843358226989070) (lf 783715955829489692) (lf 1071965570348023878) (lf 86440483642843358226989070)) (node (lf 4362575901) (lf 810742499382820908) (lf 4362575901) (lf 4362575901)) (node (lf 680011) (lf 1130511270421233712) (lf 680011) (lf 680011))) (node (node (lf 40133852209159) (lf 3440927) (lf 7305658333195195957270) (lf 40133852209159)) (node (lf 15637880999) (lf 1135012667535679552) (lf 15637880999) (lf 15637880999)) (node (lf 125908377247941) (lf 1135019264740130892) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1062963871671484496) (lf 942181) (lf 942181))) (node (node (lf 14161191059) (lf 3408207) (lf 1107994367903711264) (lf 14161191059)) (node (lf 131403519221927) (lf 95669054717996) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 1062934733606715404) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274569) (lf 891787497707929608) (lf 7047274569) (lf 7047274569))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7305793455477668479024) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 5829873772398985314328) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1107962482066194444) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 8389402689) (lf 1044916484389994516) (lf 1335443)) (node (lf 53328528777241) (lf 810734798842003486) (lf 1071984262045827160) (lf 53328528777241)) (node (lf 16980091037) (lf 864786794422992942) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1130538758212337712) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3309863) (lf 891795195497594902) (lf 1138699)) (node (lf 1044936280432230536) (lf 963886874261880899) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 963880284776317062) (lf 698139315229851656) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 138005219033176) (lf 1925315) (lf 1925315))) (node (node (lf 86321931657363) (lf 3277145) (lf 7305658340891777351716) (lf 86321931657363)) (node (lf 4362477613) (lf 116559910174766) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301381) (lf 1130500273023090702) (lf 121510062301381) (lf 121510062301381)) (node (lf 59930564993069) (lf 8560081958509419560968) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 18143619751945) (lf 12080930868) (lf 1107982273275953200) (lf 18143619751945)) (node (lf 35737953558553) (lf 864774699795087384) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 138001863180320) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101521842143284) (lf 8781587004781436207116) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 882786896731209748) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 783720904101576748) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 864796144030826654) (lf 9298059832039456702516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980353237) (lf 891820488761327684) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479093899) (lf 3506487) (lf 1107975676205760544) (lf 112710479093899)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 936833943771676680) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1130538762238869612) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 8781541981979301953572) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 112162400469046) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376005647) (lf 747682760227078164) (lf 6376005647) (lf 6376005647)) (node (lf 9298226494919463764140) (lf 9002902895471056437256) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 14362894422) (lf 9076689898154307928120) (lf 101715094446217)) (node (lf 106115288703129) (lf 7822320292945868685340) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151126) (lf 882795697320525860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 8707538820807587446798) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 747680004065984534) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 954870335466537012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 900825487046672448) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 1130517868967493702) (lf 15101321431) (lf 15101321431))) (node (node (lf 3154370575) (lf 3178821) (lf 101160975794208) (lf 3154370575)) (node (lf 8707655931444491223180) (lf 117658213859356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 698140415009931276) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 7305577260705321746440) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546408279848181766) (lf 3277175) (lf 7305793449980110340134) (lf 84023517546408279848181766)) (node (lf 9002857885867424759956) (lf 138551887888456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 1071941933398343700) (lf 5436448841) (lf 5436448841)) (node (lf 909421) (lf 6051171644292049518604) (lf 909421) (lf 909421))) (node (node (lf 18143888187405) (lf 819738699561877528) (lf 8707800059272789360708) (lf 18143888187405)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 936839992360697894) (lf 48934106603593) (lf 48934106603593)) (node (lf 16510779624) (lf 7674584203072756809742) (lf 16510779624) (lf 16510779624))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 1107963581578280974) (lf 1106053)) (node (lf 122606218043535) (lf 864776894858919964) (lf 9003056051943247773766) (lf 122606218043535)) (node (lf 4094009373) (lf 864785694911365164) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1130517867491098672) (lf 1810635) (lf 1810635))) (node (node (lf 1188989884648439812) (lf 3244321) (lf 9076590800270807924758) (lf 1188989884648439812)) (node (lf 15637815461) (lf 918844280247222339) (lf 15637815461) (lf 15637815461)) (node (lf 7822338331541218279556) (lf 1135030259856408672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 1098992668690514000) (lf 843843) (lf 843843))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 1107999865461932064) (lf 7748434236364146507923)) (node (lf 131404458746023) (lf 109962706092076) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132727140365) (lf 1098963530625744908) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257865) (lf 1071931485487104008) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 8781532981377116962864) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 6715326495137909162008) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610181) (lf 1130534358420930582) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 7305703363693911605260) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3195139) (lf 1107966880112705556) (lf 872488965)) (node (lf 10625756950164884652056) (lf 864777994370547742) (lf 1108015258624950360) (lf 10625756950164884652056)) (node (lf 4228309039) (lf 954858786970566702) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1130512370469748792) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3457325) (lf 9076734915458884042774) (lf 11476770955)) (node (lf 11745468587) (lf 116556688949315) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 85221278220296) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130534363923857512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525670547) (lf 3391835) (lf 792723700276658212) (lf 117108525670547)) (node (lf 12953460911) (lf 11677974574) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323533) (lf 936833944174329870) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 8707691939896383438856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945329673) (lf 13423108168) (lf 9076861030542101807152) (lf 48929945329673)) (node (lf 1405158271937331224) (lf 900803496814116888) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1098999269653364884) (lf 10402594848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 1071933684510818316) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3457291) (lf 8560181044298291658772) (lf 13221601413)) (node (lf 11611185285) (lf 918828892922937388) (lf 11611185285) (lf 11611185285)) (node (lf 4362543153) (lf 1135006070600597556) (lf 4362543153) (lf 4362543153)) (node (lf 16980353181) (lf 138001863344196) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552835717) (lf 3277113) (lf 1107976775717404704) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 123155503644696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413))) (node (node (lf 17044108140563) (lf 3260777) (lf 8707800041680603316260) (lf 17044108140563)) (node (lf 64325255864357) (lf 138550679928886) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449665551) (lf 828747553519894548) (lf 7449665551) (lf 7449665551)) (node (lf 1040495) (lf 8707800026287440527368) (lf 1040495) (lf 1040495))) (node (node (lf 101165338640520) (lf 16912769148) (lf 1044936275599753272) (lf 101165338640520)) (node (lf 12416622745) (lf 900805695837372444) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 1130517866685792292) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 747675606019473422) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9597689991) (lf 3293463) (lf 891795194289324054) (lf 9597689991)) (node (lf 15503646887) (lf 900819985864613942) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 954868682575216704) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 1130531063107223622) (lf 6510288977) (lf 6510288977))) (node (node (lf 783713206178758790) (lf 3342661) (lf 1107986671322202144) (lf 783713206178758790)) (node (lf 1433647) (lf 94568603549726) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 675614713043927048) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 3187075) (lf 891803991590617126) (lf 87421443301511)) (node (lf 31339772796967) (lf 138552156323916) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027423944) (lf 1130494776001740822) (lf 14027423944) (lf 14027423944)) (node (lf 7449944113) (lf 5534689831825006821388) (lf 7449944113) (lf 7449944113))) (node (node (lf 85837127663781805736280084) (lf 900803493190197272) (lf 1098986069003272260) (lf 85837127663781805736280084)) (node (lf 1564827) (lf 7896071241543333707806) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 1044926383417786406) (lf 48934106505241) (lf 48934106505241)) (node (lf 16376463544) (lf 7674638246268285353998) (lf 16376463544) (lf 16376463544))))) (node (node (node (node (lf 1597573) (lf 1040509) (lf 6789077440436839301140) (lf 1597573)) (node (lf 999903581552459918) (lf 918841536836894748) (lf 9076861042636729712710) (lf 999903581552459918)) (node (lf 12953559213) (lf 9298077842039919706156) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130531061630828592) (lf 1827019) (lf 1827019))) (node (node (lf 10268778631) (lf 3227941) (lf 8707691947592964833302) (lf 10268778631)) (node (lf 12416589961) (lf 1135017065582231619) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 137999849668635) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 138004279394392) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3539285) (lf 134148203937824) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 123156845821996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 698139315632504846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 7674584199774221926408) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 10940039198) (lf 8781541988576371720240) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 7084324427007554584600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 90170355646496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 8707691942095406694412) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 792714904183635988) (lf 1409392645)) (node (lf 319523) (lf 918841536971112478) (lf 9076870070726705397868) (lf 319523)) (node (lf 8523341871) (lf 819754096684089396) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1044936279022436408) (lf 8389369933) (lf 8389369933))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 1098960780235833366) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 138546921832515) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 792718755695558664) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 3539291) (lf 7305793448880598712356) (lf 117108525703317)) (node (lf 3691405331) (lf 112162266251316) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 1130531059349127182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 8560172030501967134728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48932092911641) (lf 13691543628) (lf 8560172056890246201400) (lf 48932092911641)) (node (lf 12416639157) (lf 711654511487467548) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 129752774836256) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 6051198666989325418510) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 8560226080294565445652) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 900815587818102830) (lf 15369281669) (lf 15369281669)) (node (lf 869299194305118384) (lf 9298059833138968330294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523620447) (lf 1130533261996294212) (lf 8523620447) (lf 8523620447))) (node (node (lf 918828891447050372) (lf 3440955) (lf 96762929217568) (lf 918828891447050372)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 639585916024897544) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 3482023) (lf 1044925280483475492) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 1130512368053829652) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523735087) (lf 1107960283043397640) (lf 8523735087) (lf 8523735087))) (node (node (lf 253979) (lf 1032259) (lf 9076861034940148318264) (lf 253979)) (node (lf 1515673) (lf 9297933719155262193694) (lf 1515673) (lf 1515673)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 936826793187606542) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 1062931982679539734) (lf 10134610055)) (node (lf 11879637157) (lf 900825489529700416) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 1008911878103760960) (lf 55531042086981) (lf 55531042086981)) (node (lf 106389051217826615441096736) (lf 1130534361642156102) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 95668115988614) (lf 3293511) (lf 1044942872669356064) (lf 95668115988614)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 891797947766325260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 3473789) (lf 1062940778773020710) (lf 118207768879239)) (node (lf 65424767508503) (lf 138552693194836) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 882790749182656534) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 6789077436038792790028) (lf 7315726417) (lf 7315726417))) (node (node (lf 121506572181645) (lf 954846689523949592) (lf 9003074065242245660740) (lf 121506572181645)) (node (lf 2056371) (lf 7896107270340352737310) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 1071947981182058534) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007731) (lf 8781478919489890746382) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597575) (lf 1040449) (lf 882786895388737556) (lf 1597575)) (node (lf 35736342749209) (lf 85770363232284) (lf 1107999865461997648) (lf 35736342749209)) (node (lf 12685058205) (lf 7527091332868290822190) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130534360165761072) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3162407) (lf 882787996242837526) (lf 110511187370117)) (node (lf 828759099600830600) (lf 963882476215304259) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023060679) (lf 698134917183275016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 138004682096728) (lf 1990887) (lf 1990887))) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 1071986461069115424) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 100067235512366) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 738675560569667598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819))) (node (node (lf 48930482233367) (lf 11543273516) (lf 1044931877553242160) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 7527091320773662916632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 138000520839200) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936101522781798484) (lf 891789697939456012) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8781478922788425629716) (lf 4630683653)) (node (lf 1466531) (lf 963857187447791646) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1071957876786708536) (lf 15101305037) (lf 15101305037))) (node (node (lf 9887652997285959254020) (lf 3424565) (lf 792723697592205344) (lf 9887652997285959254020)) (node (lf 59926403964965) (lf 95667712540696) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745223) (lf 882790748243132424) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 1130537662727225452) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136348821) (lf 3473761) (lf 7674737337554715590692) (lf 117110136348821)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1130534357884059662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 891787498916200456) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84628054252200188107194376) (lf 14227767363) (lf 891813887195267128) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 7379562406379015110684) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254295) (lf 138005219033120) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 6051207674188580175886) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 1098959680724205588) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 107214061682734) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624272048) (lf 1135007170112225334) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376054815) (lf 1130537660042870852) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3350935) (lf 1107982273275625504) (lf 1171471)) (node (lf 130304812884133) (lf 105563585773596) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 1130538755527983112) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 8781289765007005958152) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3277173) (lf 8781695104366632828964) (lf 47832447049751)) (node (lf 134702591025301) (lf 12885934144) (lf 134702591025301) (lf 134702591025301)) (node (lf 663629) (lf 137998642118676) (lf 663629) (lf 663629)) (node (lf 16040935598) (lf 9003074032256896827400) (lf 16040935598) (lf 16040935598))) (node (node (lf 1302683) (lf 734173610880778264) (lf 8707755023276515573828) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 7084360459103108497438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108003719927611542) (lf 882796796832153638) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 1107963581577822222) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355901063) (lf 3490077) (lf 7674584207470803320854) (lf 13355901063)) (node (lf 12416589991) (lf 954868679756505152) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 954873080621727816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 114359611883600) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5570207763) (lf 3391821) (lf 936857579513495584) (lf 5570207763)) (node (lf 91277957943850287122169870) (lf 117658348077086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 85221547114508) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 3408255) (lf 7231952435987167510576) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 14362329174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 936833944711200790) (lf 14295916691) (lf 14295916691)) (node (lf 860241) (lf 792710503452639244) (lf 860241) (lf 860241))) (node (node (lf 990895282651873420) (lf 83571339976728) (lf 8707800060372300988486) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 954849990877544478) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761939) (lf 1130538757541249062) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 891790797451083790) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 155655) (lf 1139548161054703804) (lf 1044913185855569934) (lf 155655)) (node (lf 86441664369572614550798358) (lf 878297595318222876) (lf 1098987168514900038) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 891809493645049904) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 40133852209157) (lf 3473695) (lf 747680007421476886) (lf 40133852209157)) (node (lf 15637733513) (lf 1135014321366990912) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 963886876946251860) (lf 117111747289221) (lf 117111747289221)) (node (lf 827459) (lf 1130533262801600592) (lf 827459) (lf 827459))) (node (node (lf 12013723795) (lf 3440975) (lf 114355115524128) (lf 12013723795)) (node (lf 105015240155279) (lf 98967589650476) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 1130533258238197772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059760200) (lf 74772696530952) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026205551489900690) (lf 109962102112323) (lf 7674728336952530599984) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 6715317487938654404632) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369477) (lf 1062934734277804054) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 7305649320498383061004) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597587) (lf 794689) (lf 1062930883167911956) (lf 1597587)) (node (lf 53330676293661) (lf 819744752982736926) (lf 1108013059601662040) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 7822320302841473335342) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321749) (lf 882806692436803640) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3326247) (lf 8560181045397803286550) (lf 1006739467)) (node (lf 1044936280432214152) (lf 963886881576763476) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035937878814244998) (lf 1130484879457419272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1062977065811017832) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3293529) (lf 7674593222366639472676) (lf 99516071190675)) (node (lf 1369129474381430828) (lf 117659421818926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323589) (lf 828747553117241358) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 7231952413996934955016) (lf 8389501005) (lf 8389501005))) (node (node (lf 31338296188949) (lf 12886237248) (lf 8707908134668730171440) (lf 31338296188949)) (node (lf 35737953542169) (lf 7822320290746845429784) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 108862053597216) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 9076734909961325903884) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 3260681) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 878297596391964716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 900818889976905780) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1130512371275055172) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835723) (lf 3178809) (lf 792724797103849504) (lf 112711552835723)) (node (lf 33538124849165) (lf 112160387203096) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120437257) (lf 85221278679048) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230220957683957892) (lf 3342691) (lf 9076689887159191650340) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 116560447045686) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449747471) (lf 1130494775867523092) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413527748780) (lf 9076689871766028861448) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828746454143238280) (lf 15033720928) (lf 936849883469054008) (lf 828746454143238280)) (node (lf 12953526453) (lf 7896107269240841109532) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038389123694614) (lf 891802896575283236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390102) (lf 8781325797102559870990) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 792716001010778134) (lf 2617434119)) (node (lf 12282355879) (lf 98964502765620) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 918839885556187200) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 108862053744710) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448981879698046982) (lf 3195205) (lf 1044936275599491104) (lf 9961448981879698046982)) (node (lf 8707709976289488486540) (lf 123155772080156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 85221546655756) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 7674512142180183867400) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 3309943) (lf 882796792335859750) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 13422805064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 1130534358286712852) (lf 6510223437) (lf 6510223437)) (node (lf 7449976881) (lf 7305550241306580729868) (lf 7449976881) (lf 7449976881))) (node (node (lf 33537050976269) (lf 864774695835664408) (lf 1044942872669519940) (lf 33537050976269)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 48934106603545) (lf 1130517866820010022) (lf 48934106603545) (lf 48934106603545)) (node (lf 16510779576) (lf 738668410120208398) (lf 16510779576) (lf 16510779576))))) (node (node (node (node (lf 1138821) (lf 8523800687) (lf 9076861011850404134926) (lf 1138821)) (node (lf 855771350710796430) (lf 900809546141335580) (lf 9076843028238220197958) (lf 855771350710796430)) (node (lf 8389107757) (lf 7822320301741961707564) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 96767425839152) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143286557491204) (lf 3277089) (lf 7305739397988488773654) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 918844288233209928) (lf 12416491657) (lf 12416491657)) (node (lf 8412634141899923931268) (lf 137997836312584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1130537660848177232) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3391829) (lf 127550328864800) (lf 1220629)) (node (lf 131403384938639) (lf 112161729380396) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 1130537656284774412) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 1107960283042938888) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253401) (lf 10940022812) (lf 891809489148756016) (lf 1253401)) (node (lf 135802505322647) (lf 7379409281792660979736) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972254741) (lf 1130537656955863062) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 792710506137124876) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 10625756967207516225560) (lf 900809546275553310) (lf 8781713156148537688168) (lf 10625756967207516225560)) (node (lf 4228309023) (lf 963865986225324078) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 936849887965347896) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3359023) (lf 1044917583902081046) (lf 13624254603)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 738675560167014408) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1099005862830047336) (lf 1876069) (lf 1876069))) (node (node (lf 117110136283283) (lf 3440987) (lf 7305739405685070168100) (lf 117110136283283)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 85221681332238) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 7305793433487435923464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48932092846101) (lf 13422362691) (lf 7305793459875714990136) (lf 48932092846101)) (node (lf 1405158271937314840) (lf 1134990677437808664) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1098995421161226388) (lf 16845045792) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 8781713105571002810380) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 3178765) (lf 8707754996888236507156) (lf 11074183301)) (node (lf 15369347237) (lf 918841537910636588) (lf 15369347237) (lf 15369347237)) (node (lf 4362543137) (lf 7896071254737473241142) (lf 4362543137) (lf 4362543137)) (node (lf 1826911) (lf 1044942876092203076) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3309881) (lf 882802288551657504) (lf 112711552966797)) (node (lf 130304007577771) (lf 138548666662936) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333810761) (lf 1062934733338279944) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 7305541231908302716936) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238247673875) (lf 3309929) (lf 8781587017975575740452) (lf 30238247673875)) (node (lf 64325255864341) (lf 12214845494) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054918) (lf 1130504671472320532) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735087) (lf 1044909887320686600) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165338624136) (lf 16912449603) (lf 1062950674377670712) (lf 101165338624136)) (node (lf 12953526425) (lf 1134992876461064220) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 90170356072484) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798732086115580952630) (lf 792711602964267022) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10134560903) (lf 3326231) (lf 936831191234117654) (lf 10134560903)) (node (lf 15503515783) (lf 900827140072210486) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 9298122889031309770816) (lf 1728707) (lf 1728707)) (node (lf 53332287299617) (lf 1062958374113345606) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 86871016292486) (lf 3162439) (lf 891820483057057824) (lf 86871016292486)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 936859236700815496) (lf 792718755963994124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577798375) (lf 6124994647185017716744) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 3219847) (lf 8560181054193896308774) (lf 100615985504407)) (node (lf 34638441930791) (lf 13691240524) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034097868) (lf 792718756635082774) (lf 15034097868) (lf 15034097868)) (node (lf 909361) (lf 6789068428839538032652) (lf 909361) (lf 909361))) (node (node (lf 85837127663781805736280076) (lf 918817891968114712) (lf 1107993268392230980) (lf 85837127663781805736280076)) (node (lf 2056383) (lf 9298023791147809767454) (lf 2056383) (lf 2056383)) (node (lf 53332287332425) (lf 1130531060959739942) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 792711605648752654) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 8523849825) (lf 7674521155976508391444) (lf 1138823)) (node (lf 18144022470681) (lf 954848888547205148) (lf 9003083073541012045894) (lf 18144022470681)) (node (lf 12953559197) (lf 810743598894448686) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1062946279485440048) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3260709) (lf 8781478923887937257494) (lf 110511187370119)) (node (lf 15637881009) (lf 1135017070347386952) (lf 15637881009) (lf 15637881009)) (node (lf 5839069255) (lf 129752774959212) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 129752774836312) (lf 1876163) (lf 1876163))) (node (node (lf 46731190542357) (lf 3359063) (lf 135247849783328) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 138550008840236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 1130484879860072462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 10603749406) (lf 9076689893756261417008) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 7527046284777389129752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 91269867290656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 7305793435686459179020) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7305739396888977145876) (lf 2483134469)) (node (lf 1351843) (lf 954852741804097566) (lf 9076897092324469669996) (lf 1351843)) (node (lf 8523341855) (lf 7527136372163099492404) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 1130531062167699512) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3244337) (lf 8707908120375079010326) (lf 1155085)) (node (lf 1417261) (lf 85772107743256) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 1130500272620437512) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 1071986464089030764) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3318163) (lf 7674728330355460833316) (lf 99516071190661)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1062934733740933134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48932092846089) (lf 13690830915) (lf 8707746009480191049784) (lf 48932092846089)) (node (lf 12953526455) (lf 7527046286976412385308) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254355) (lf 135247849324571) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443416757) (lf 6789068429939049660430) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1044916484390453268) (lf 1105927)) (node (lf 8412526040113556504708) (lf 918829992434565166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 900819989488533558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338079) (lf 1071964473856475204) (lf 6510338079) (lf 6510338079))) (node (node (lf 918828892453707914) (lf 3473723) (lf 1044931877552914464) (lf 918828892453707914)) (node (lf 130304007577765) (lf 95667980976156) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 1098963530357309448) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 3424627) (lf 1062939679261392932) (lf 47832447000599)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 936833944576983060) (lf 1712209) (lf 1712209)) (node (lf 16040935654) (lf 8707908112678497615880) (lf 16040935654) (lf 16040935654))) (node (node (lf 221203) (lf 1597566) (lf 7674737355146901635140) (lf 221203)) (node (lf 516157) (lf 774706005782396958) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 792724804284579878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 78071231414286) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 1071939182068498454) (lf 11208351879)) (node (lf 12416508069) (lf 900825483422752832) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943860034904130) (lf 1135012667670364224) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095056) (lf 1130537660177088582) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3342663) (lf 1062957271447273504) (lf 783713206178758790)) (node (lf 34637770711055) (lf 109961766567966) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249731208) (lf 1130512367516958732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911047) (lf 7674521149379438624776) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 3506557) (lf 1071947978161979430) (lf 118209782161559)) (node (lf 30239992635415) (lf 14228111444) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 1130511268676403222) (lf 5704933395) (lf 5704933395)) (node (lf 7315726385) (lf 675616915825278988) (lf 7315726385) (lf 7315726385))) (node (node (lf 846763051944411276) (lf 954870333587488792) (lf 9076861041537218084932) (lf 846763051944411276)) (node (lf 1400987) (lf 9298059819944828796958) (lf 1400987) (lf 1400987)) (node (lf 12691760790363645214744) (lf 1130534359494672422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007723) (lf 7305793436785970806798) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204363) (lf 8523620417) (lf 891794094777696276) (lf 1204363)) (node (lf 53328528793625) (lf 774708756708950046) (lf 8707908152260916215888) (lf 53328528793625)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1098975076504469552) (lf 2056395) (lf 2056395))) (node (node (lf 13490004101) (lf 3211559) (lf 8560172038198548529174) (lf 13490004101)) (node (lf 1044936280432230564) (lf 1008918479804039244) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127007083520135) (lf 1130480481410842632) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 134150821412952) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840616371656237074) (lf 3490135) (lf 1108015258624950304) (lf 83418980840616371656237074)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 747682759824424974) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 7231916385199915925512) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301641) (lf 13087637548) (lf 1062946276331159600) (lf 31337759301641)) (node (lf 1515577) (lf 7379562404179991855128) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 101165472088096) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798452) (lf 8560181039900245147660) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 9076626827968315326484) (lf 4630814725)) (node (lf 1351717) (lf 1134993975838007326) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 864790092957876276) (lf 12819292335) (lf 12819292335)) (node (lf 16980386013) (lf 1130534360702631992) (lf 16980386013) (lf 16980386013))) (node (node (lf 9887797112474035109892) (lf 3359031) (lf 891802890870751264) (lf 9887797112474035109892)) (node (lf 33538393350181) (lf 98966247473176) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933166964745) (lf 1130511267736879112) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1108015258624950299) (lf 7852564549) (lf 7852564549))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 891802892078989348) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 12080627764) (lf 16308953267) (lf 16308953267)) (node (lf 5436432399) (lf 1107970730014720014) (lf 5436432399) (lf 5436432399)) (node (lf 1135037413930598572) (lf 8560181037701221892104) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 14228676692) (lf 8560181064089500958776) (lf 84122774184073)) (node (lf 1515703) (lf 9298023790048298139676) (lf 1515703) (lf 1515703)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 6789077437138304417806) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3424531) (lf 8707908119275567382548) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 819754099167117364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115490054320) (lf 7527172407557188288576) (lf 106115490054320) (lf 106115490054320)) (node (lf 1040479) (lf 1107993270875504708) (lf 1040479) (lf 1040479))) (node (node (lf 25840603750411) (lf 3375425) (lf 882806686598234144) (lf 25840603750411)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 698136016963354636) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 5534689829625983565832) (lf 7047274567) (lf 7047274567))) (node (node (lf 84022336846697872777953286) (lf 3309941) (lf 9076861023945032040484) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 112163608428616) (lf 134702322458773) (lf 134702322458773)) (node (lf 663625) (lf 1044920335634071572) (lf 663625) (lf 663625)) (node (lf 16040902830) (lf 9076861008551869251592) (lf 16040902830) (lf 16040902830))) (node (node (lf 1269907) (lf 711652308504789016) (lf 8781541999571487998020) (lf 1269907)) (node (lf 1564861) (lf 7379508364282998194206) (lf 1564861) (lf 1564861)) (node (lf 1108007568553853078) (lf 1130511269750145062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 6493992582353198022670) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13356032135) (lf 3522845) (lf 738672808166719510) (lf 13356032135)) (node (lf 11879637129) (lf 963875884313002048) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 8265105225299742343240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101313232) (lf 138002668650576) (lf 15101313232) (lf 15101313232))) (node (node (lf 82814444134824463330082835) (lf 3440973) (lf 108857557303328) (lf 82814444134824463330082835)) (node (lf 97318524510351) (lf 123155906297886) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 137998105247756) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8781325793804024987656) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 3441023) (lf 7305739412282139934768) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 85222218203158) (lf 16309215443) (lf 16309215443)) (node (lf 860209) (lf 882782497342226444) (lf 860209) (lf 860209))) (node (node (lf 8117414155484147122316) (lf 734173611149213724) (lf 9076734941847163109446) (lf 8117414155484147122316)) (node (lf 1548349) (lf 963857190132301854) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 828759098861748272) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 8560181040999756775438) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p39645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x340c253b1846a09849a2808ea75f1b840338262a75b11ac25153ab846a03ec0ca837104c6058c9d4c8a3274f254c435436980f2129a1b3c36907c20d9a9d2c63b2747199433c53a1826a191c2d6539f8316406c0d690e4831706ac0db9022830f062c00c8186a73b4e7481190e5032a41c29ced39d2036068c809539d835e065c834539b820204fa9ccc63b0cf11d1e00f80c524b91d0e3a386930e8522b64aa88aca72f07e4080925ca72b1b7c383539385560bf29c8c6d704ad4e3e2d08622a71b1c5c3ac538b815603429c4c3e507be199c10a53658156035431e936526b94e1e220844304e54e1621f8392a7071aac0145381820206125c8c81b17214dfe21e8458a6fb23744a84247846600dc1648246a6f704040a25379815603c29bbc0ab01a94dd640d8ba4a6e710f49b3536b825a4daa9b8c2390a3b1bf413942e988761472157c0f1055e02ac174536f865e4db61e8845c8d0320845d1467f8d02182433f4985930a236e1ee88e311b5230e4b588c2a6d7191c91d536988d21b5c971812d092507f60ed81fca6cf0f4422a53658cce19e29b1c0ab01a54d860f081db01a54d7e4b7895aa6bb02ac077535b84760abc014535986e6098a9abc43b08a94d56176875aa6a7118c035849a92bb225c4a9895ca6a30cdc1fe534f87ca0fdc170534d80a205029a5c2390df21ab29a4c05d00be45ba9a3c263268b1d7c4205343811a224e449934192de210a45bc963116d4cfe3af8948a67b023499dc8ef12da210299cc019003e03ba99bc2ad062124464b58910a66b011c24853338d5a1fec3c88622a6630144248532f88c211ea996c96d11dd4cae30886210a694ca61198246a64f2ef45d8821d17154c9603780a2a64706940cc81b120294c8655c821915854c7e188875aa63b2b2c560815d15714c6e134875aa62b1fec98a531988c21ad4262847aa62f214c44a53158f1a188a989c34b0d6e00ec12453118d6a1324383530f87564c3644e896d118d1eee3dd8808a61704040a0530984264c1e221875c81b713e4314851681af035c00780daa4b7110492d4c8d8c86120429a4c7583aa10bc0a982068bff075421980e50411084e0ee82128a3b0ab419583168a3314642ff851c98e7171441d88849017202c63a881518e5202e40e88231919117e324880a82931fe4404880b0f161b343564143828600440a4445d88be0f7c22e530580a21232981c581004e00642ed85d90df6129a417c843105b002c417882c8e3b1c74280529b80fa4c0a941c32b250521ce4b5887280130024000929aa60711ac2ea86fb09554c06364848a8b471adc12340f5861e4aa437f846b01ea0604255459f8b3e168c31148338b0a1242415c8c7119a20ac4198961129a4bfe3e686850e0d4b26004800125914bf619f83fca5f71edc3f452f988d6137c37884a8a5ef0cdc1ca52f580a20512979c0510b4e0512978d2d111914bbe00f8184a5db25b44a44865906624942fb4007800e000443283aaa5d70adc19852c583b64b12974c10103114b9e4a988cca5cb17e4335856ea5c711a411b805300514b862bd862290cb048443288c8a5bf16142fb52dd89b64b2a297c6cf0a5e124a4afd2d70e0d21964b78864906f20dc4af52db8b96188a96ccd3d1a72188a96bd2d112954b5636b8053091d4b4e49b88eaa5a325bc44952cf8b6617da966c4df25971bc4960489b809e0d7c0a248399072226a05ac1e101694b2635a8707252611f294dc5f7253611f2963c95312494b1631183e703fd4b0e23584a4a58311ac25352bd8dfe0c4a95ac46b25794956126802891034ad444045518aa2221e41e88869213495448452bf8e2e1d5a95ec6ff094d4aee11c8272a57304040c152b78ad619e243ec64110f94ad64bd8938a56704ec096802883f7191c0fd52b18c8616aa957c6fb255b11ac25552ab88d61bfc25552a984721bfc139485392c6214a953c41908b54a7e0ed929e920725ec481486792a6219a952c63d0a694a8e3fc880aa54325bc473491792f6245a48fc877127520f641e8908915725c4455491b927e247a41dc83b1235231648f893f11894a3e0ed928ea53f105c0fe529d91d624dc44c529b91ce25bc491523d8c9648f294cc8bd12d621e2947c64d251d4a5e1e887130fd54a56383929391ce25bc4a5529183ba0784077528f884a07f2946c8bd12d625ca945c2ad06254a261568739049e0b8a943c69d0d461d5a942c6910d261d5a4bbc83f12ed4a0e20a8454a5030f3c22a527f819607f293ec23b047a0ff293dc2ad05cd49e63fc84230e76203293bc8e110ef25c443b527588360ab4194824b24e614b417152738496106c17048bb92e222ea938c46d08de188a937c9b1135a00a2936c5750b8949ae03e84a6a4d31ca4166526783a618e40f65265864a2c32931c41d026648ea930c0e515ed497e562822315bd49760fe81f9083a051292dc1dd02de084a92cc6d30921495e448875f92da22723aec75d0d361d7a079c0f3002e03d24a0c82b12821a3a92ac9551301494e04a925182e60732459c955116522be4bd88aea49f0404014524d83ba0852925c57b0b59492603680eea48f237c922c97b1101490e4c18889927e2222920c3e107290f0e1e1923f8826115291ec1db019e21f621081fc907f20fc43e41fb83b604d40fd523b83b607ea91cc0a1039d) (ReplayFast.packedGroup 6 0x16ec78a81b72806000c86093bd0ce221bca2685f8a80716ec0db808b109623744949402a8a71b14049545188c61bac9ac942586e2503a9ffc043014516c623193ff0935057ea12815e859f0b3c78a914b0b62513e23586f109c6129a9fbd3310f0e4cd63e69335114d259e3ec83988b630b3c78a914b05361c4c9fb45af8b5e182c2d849278b1e00f42fb8923124e25bc49b88e712ce11f434287cca7ef44f49fb9131289e452414c9443225644c4226845d173d50c60359430a89f44c40c781bf229240cc8608287224e513c8a987dd0cfe45441b38671069e2ceaa27c06b0b721b9c9ffc8ef12da24849ff542fa85e126aa26c8dd12514fde83e913d050e449c89883710dd601a423191490b764fdc24d544ba06606a48605449833a43029f3c5b30b724f9c0c4544788d21242a22d149288706d48605359a6b2126aa20c64703f150fe56f8b51082e07daa1ec45528770f8c18846898d121a0ca1cc37104c550de29884928f8f11a402687c6a86b1a1c34286830b7e4f241ba92cf91ea4b3c3e6543385fe0ff2a18c6e726b24cc2a17c8ef12da2484a015331846a4cc2a11c37306e2508c8a9542781f6058aa12c20126b9508634f86a10051502e17680f0a5df4bbc077540588c60dec9e493f7a81e4d669fb88f498c311ac362804d09b61f1e298848e8f0b172431142cfa2961f1c3c240b185fe0b3c05882b48f8f1a24342868326b2453463091532842449c02e940b22621f8c8a4940522a211ac37894250d7e212c424913711ba24dc26d8969114a12a413085b305da1f1c407938d229d502e02e837304c622744b6884128160242a10d42118c2509c89e9149036e024442588dd125225a48a9846b0de61a143418713095216cc2fc942d90361f1aa15c44d075950a62908622a84f31848a99149036e507ca00d33b012131868a487e1226206dc0488849126e22943419359229a5004893805d0d1209843778c60a8031bbc140912b0ede4afc8a753598d121a0c35c91510fba1f8c8a49153226206dc0488849126e2294a00912700ba4d62a0fc05f0dcd50762d984aaa66b23744b4494392de250c34752cf926e259a41bc83711d525864b6896091731f3c0454785a2961e1436288b92292507c89887e322a20a14893805d284a210c425896f11ba239c49493e30de24b3c26d913708c200cc99a52cf88d612a4a0e92cea83f45240db80911096237449486f108d61c4c25485b32807500c2fc541d8b0a5072a0dc3ad089e4302a06c23500ba4cc6374935881271c5c3a040918122000404952e988c200cc23e48b98f0a452c89e805f1172449c11a86eb2292501437787e1226206dc0488849126e22941308c6185da4e343a8914e92b7070497448b98f0a452ca1086f3047244f402f86c51b9a45240db80911096212446e893711ee233c45c86e722a61f744ad827305021c4c176912b089a0c9c15b876f229e1c5c3a0873f0c92202420c8c6092b70dac1d6844d050244aa3ced40d07591e168a5914d0f0a11ac8a4941f224e0174a0d9131284a210c4b7895b0fc21f8c8a991510f0e20043ce85850b1a164489b933120655096378846b1b9a372c048808d034206b40158033279a41f4819913709b61b24248848f095215ec2d285230ba2188aa0dc05d22921bc423581b70122210c424896f126e239c4ad88a5119e50941b8837320fa454c2ea941aa84b08d4235826307561a2c37491530fba4544400834f0f3a40cc2c2858d226e4cc626d86c92661508e2ea907ca8430a14898541fa8024532a0ec58d0b2244dc9989032a68321dc44147cfa682239a0f9c1f3028d1f2e3e7868b0f95506e3ee84a922a2136c89b941980664f72a0bc2350dd20dec13154159fca504e10190c08f0b1e148a55411a29e15347f2540f846a1bac131540d889643029a3c235033e0dc49a38090a81706c4860540985de09823c2c7850fc25012a03c2ed01ed501689e93e5a292017c8a986e711de25b442093e48f0b44f48a69401224e1bac11a914900be118c89881b70122210c425884912de237449b894311ee2294373849b04c609848a985b306d60bb43c254038ce243023c2c6ef227a118c3c287da98c34524860867f0ce2113c63047858d461e143ad868f0e2a453aa00c2810ef244aa9ffc6710bf11b9e23186e70b72126a9fec94f0e0d4fee1ae8144a7f308d40cd837102be4ea413153f7926e22929fac773229911ee16c80d50a0614c489b803308f54fc600680170d624fc29f9d3ef0e0e4fc68a686b505b244dc29880d4a7df1ac438353ed846a1bac25f84631fca43040d980911096212446e893711ee229424d82610a9a16e4176914f22a64fae37a87db0d461d829f4d32d12914f9e1c39152a7cb02449f1c1b321814f861788260a7bf08d4370868ea7bb118435f93358b1a11f22efc46b09ba4cd22eec5dd0c26177a9edc07f25694f662bd85daa7af1e2c36986aca7ab163c23e525988d249629e9c05b27a3058c001808ea79f0dec9dd53cd806200b47c453cb88c6126c0b093a711e52ea60d085bb17514f2637385bf09354f1e9ca805f278b253c9e1c08f278324dc424439b8df601cc254439987320fa41cd53bf80824dda9dec06104060582989c23326254eee11a93aea7730bb43ae53b7846a0bbc130885d81ce22844b1885ca76b00440068182a767)) (q (ReplayFast.packedGroup 6 0x142d98703227a13d423186df00be126c9e288f511de44dc49b896d129e210438393ef011e1abc8a687c7279900168a488cf22563c541678833000a128c8a986dd1752070408093f300fa09f44ad912706d608d402e8263114e23744a892f2a7e72ea416784a322a61b74002883322923c54381913d09ea017c37385b911ea2a4c49b83bf129e256c98887072296003489b86af283645425d4c0051e2a4524251915320662ea489e807d08d64fb61679467095521be16782d90a6221bc3a04ba980be1b9c99d945c8947001441991491e2a0e1c251903312b6015c03e807b00ea44f49f69126894720cc8a488cf22563c5416787df04fa454489386b30dc211ee02e870709465172002d1491e2a0b3c83e805b28e2449c00291530b7a0deca2f4005a0fa2ea478a9149034220cc02d9471224e51cc04793cd0056001416786e1278a44dc467912b0df64fcc4a5896f11ce11ec167907d17521beca3891270dc23c548a4805b03424f1489b8469095549de93b8452a7e711a416793f300424fc25d4c83322923c541678703227a13d41ea8ba8a8e70b3c370884b1092237449b8951114a1c1c9e786b322a61f7c8a85471906651be467827d22554f8623193e0a78b00cc9e29310800f37346e58585000e0d3c2cf9150a8c74c5431181090b0520ce167870310660a8a1bac5bd06e920ce419941180fe4aaaa00c1050c454e3e2d2938ea7e30b3c38393ef0d6645348a893d710df1c5ca084833a2923c5489881b7059e1c0c89e84f500be21bc83e883322a64fc48939463012120ce02f82cf0dbe06dc37385b911ea23bc549893712da253c42089210e0e4c4404785f70d5e44dc0158832a7e344f446793f1225521be78a913d229206dc2dd940086eb0dd40cf92ff11ba21ba97fc6dd25fd51b611a82f904c151ae2c9946988c211f2a33c6f72821519611a8262a87308d4370943881631c6c0585401859e1b7c2318f1500be500424d5437809a50daa31c235059e1b7c425884911ba24dc4a888a504c20bb49f7914d0ea2453ca30c6f527194fc69f893f4a8231da48a753f580f608e41c8851ca7e30c0c182941088f7233c8958f15059e005c9f8847b27e950de23482cf0dbe4e549f786af286e4532a2fc6e1046a098c45388dd25ff25444b492fe90df212c43793d290d7016ca2e886b02c54bce9888707226e1acc8a8835d25e5517601781ad011d4f862dd849aa6fb08d49f0526b8dc250228a5c6b32729233e3bf82ce8a434a4c9ca44a3a6fa212a167c521059e12b48a586f108d649ac251914b0fc645443f091530f0e233c3749149046a019c2de837b0f9a25944a988a304c5058e07d819702c5251e9a280888f0b173c3c2468f914e1a3c46e8946a8b71bc4a2cc4ad258149ae935907ca8ab11ac03e85d50951233e8a585210de211ac16784ad119e449a9f2c06727554c3698683aca7a31bc42e4c46b0b91128e290914b0de20b3c256846b0946172603984a689474f4489391310a423c549f2807d20fa0dc40cf84a30b92454aa0dc5a70921172602e9331113a25b4463941a89474f9400d800d1e2a452c29086f108d60b3c2568dcd1b96452426591370d9212442478643094617242e787d10c4613f435644a38a4211ac8a582cf095a128a9fbc05d0dd24fda9f2c521059e12b4965914aa7a3452c29086f108d60b3c25688cf80fe129a3cec937119d14868a5879d1e2a148414d91308a431e7478a914b2292148414c912a8f3b44f416784bf229114862908071224e01bc83e879d227930ee0d5834f261d148689e82cf229614848a484bf05363c52290d13d059e452c8a484bf1e2a0a648a5870b0a41174e22583ac8a4344ac1679149096244dc234914b0d9212b425f8f15008e12448988287224e01ac375852122a616e41b99331114e227446e896d12d2231c3e6878722a2169c819844d035e0eb2290d13122960b3c8a484b1226e1b242568469097e3c54023848f092244ac14391270f3a41f432187dd1876168425f8f15096244dc0df8101225611346e68dcb27a20dac0c485d30c4613f42908757229a1d9c8a753d180d6503c44e896d118e510c1d64c3ba25644c42269151229240cc2d68367069e184c33b90c108ba19c461d530f86e64c3c998485992da2162967c01f01ed1e7603583710346509444e896d118e1e72468c97b11a20f72435c86b12a6211a167d14b059e015c967807f00fa01cc893907d1e2a4f943f087e32292454c8a881a106f61ba42de87870f9a25944b4895311ba211c43793d0a7cb01fc893823500e63c5403e907d00ae44c40cf837128aa4f92a2bc89d12da2104048545580fa01cc03f91271e2a44c402b907d268e1b949dc914e89471bc42515403846a0bbc9f2c091268a0972967c2cf00ae452c89e940327ca01bc038907d224e1bac3f087e32292454c8a885bb0dce1e1c1bd92cea7cb452c1679403227a3c543f093e486030c041fe5451835a16442fb471f8e3e1d6aa04c2352811504e0ab849aa80744f423180572262500c037807100da41f48938fe506e21bac8a481a30b76126c479895310d6504c0b25403a26244f402b8f15229206dca019127289a41f403a913d0dd6452478a846300ae0244425884911ba24dc47b88a50936503c2d9836b27d951362dd9450a80744c402b807b00ee41f47f2913d2292) (q (ReplayFast.packedGroup 6 0x1bc81989270b664fb2131c6e1046a37341314215859e212426e9137229212b4235879d00de372c1b5874b224e08e437f92a90142027c94d84ab22a6174436e93c52066040495c8029270e03a410a47c382024fea3a5c4ad1092452426e9137059e1e7494d915310da0dcc89886e106d61ad4037874b2066010c080895b0b661c1c4a68953124a17dc2c2858d27511d2e3ce929b22a612b4424914909ba44dc16786b508c211ac037858f27e223ac473893712de251449185f70b661f0c25593df0dee1d2c8a7486d859e1b843ce8849037e4f14819479d859e2124467827f25e50bae101844b02ca0eb43ce886c85cb0b941f182eaa75f043c0e5492989ba4b02467c8cf12513e264248043059e1ad4230801f01563e2401c847d88fa4f742c293a9a7f6454283ec07325592ea630383dd27ce24ca0b1c067046a058c9d493ae89471324251495188d616cc2524929a0fa449c0338929095a449c4248067069e01cca0993ab229d24a68a4907d069e11ac42482cf2262068c5d49127046a1b841b893af114e2374494895126221c1c89b86af09ba177c2c285f70b6616f41cd9152a8271da416753f3a83a17da9f8c03d09454f8e03993ab8dee4b028a6c073256914be38b873c869f0d3c8a4944b10924fc483e82cf069e063c6e5804302024eac35786b30d621ad48a8914d226e169c2348141092614bc298925ca7574fc483e8101109201bc167913d229212f49f1834f031e4bb636f93ab25da4e529f8d14928920d3a3e3c6cf0f8d23be11a86df08c64e544a4896d113a23bca098262a7cf24fc46c53e3a24e51bc1a793d5a88a44c29acc2b70179248637c875690df0d0c0a245b191ba229a1a7c849069e21bc8609149227a06fc83e85bb059e12f436f85b090df0b3c89e9149097a1b7c231886f20fa16eca17486f90de0b3c89e9149097a21241a786df08c601bc08093e7285d21be49082cf227a452425e86df08c644c4437907d0b764d64a1c486fa27a452416784bd124221241a780430dbe372c037810127aa44ac9d5896d12924c449ca914b27de44dc3579151229a11a443785a70a5e497498553ab846a118c44e88ef2756098a9eac2cf12420964381831d053d4eae24d933f86d616cc0c449219092449c1418849227a45241a79131124241f49d582cf0dbe118c25e85bb093623d449b894f04724cfc3b69311272a009c8a79137286a1be49f89152924321248a4913d0202248447a8937129e4cfc9d5c27f22554cfe16784bd0dbe4c449ca914b27de1db489b86af22a245348a784690b4e1c5c97a87ab269524864248071059e12f436f846309361b9c2d9915307220622183c30728650d3e1a788cf9092233c14a912a869f0d3c89e4491888e0eba1a7c921059e44c48a484bd206648e4248915106ce0d3c5994491a182212416786df2066452425e93c5226e011c23486d3092216149d587c7229a4cfc9f753aba18245248198dcb1f1251040f2867f0ce22f2299fc2cf097a25344a9892527c524868a4913120660b3c36f8ba9224e248483e85bb275524868a482cf0dbe40cc25e91311752449c9e291372862454c86093d512da24844a4933f0b0a4f8e33885faa7ab21240378235059e1b7c231889d11de098c130849b06d60bb42d98189003e4f540788fe4a7ab15349f5914ea79b1c5c35653c5807a4c4494984a2a67f4304424804708d20b3c36f8dcb286e4fbc7c4914d03ca14bc9cb8ab697532ea442452f38efe44aa78ad3311b9b4cfc3834ba984fe233c895490f84ce4de2435d0c12066372c7c481e5287d21a646e874d12d21f2a3a3c64b0e8d212678a82cf000a13548a4451d903a0eb2139c93b02c325c448740059e2a21a4893805d059e21a489386e104e611ac00291491e2a2ea4819816120fa172c2e8886b226e14744a7893710924f8c048486b859e4f8c9e241619e2a45240b08869224e0b3c37088cf225606849e291371b9a1c1c9f786af0d6645348a8886f279a21ac0474dcd9e2a45240d0883297533c548a4800504e621a489382cf0dc216cc0d6945d10962374494895112d217e43838685175241f42ea942d22a52ea678a9149000a05844349127059e517442588dd0b6624a4a28915110d7212449b88a5279e1f7c8a94869a8de0582251c4610d6a4f52139c0050b66452478a82cf0e0644f427a84630dbe017c24d88f511de24dc4b6894f1082452ca2e915120664e5498886af226e11a4028941a82c300142d99149119e44ac78a82cf226206dc251816100ae017402d8059224e41f47f282390dfe1754181915304e60dac97f837591ba212c0484161a262128c23591491e2a06dc167800502c20dd42e585d50ba2454c36e93c5226e20cc28ec051059e37346e5870727de1abc359914d22a2169c249852f28510dd616791492262128c78a907d06ea454c28e86fb08d606dc467912b10d221ac36d86e1229e449c182875c90d70b3c9e293f1226d21a678a9149036e20ce4a789371092024228ec2cf0e0608e41514161a262128c8a48f15036e0b3c00285b32066517442588dd125225444b485f902c217548a986dd0e0e1a14a164161800a16cc8a48f15226206dc167903328ba21044b68869109224dc45284a3119e44ac83e8375287221ac07d9153224e0dac0b0823900fe147418194148947452478a81b7059e) (ReplayFast.packedGroup 6 0x1bc7da8f15069e011c89280069f6b3f84003834f008e01047da80431ecb3d9489c4fb580de3ed27f0c06f25853ed696190332282131489a434f80de001c1a792c31f6a0a6c7f04fb580de001c1a7912f25863ed2291c0af0a461c72897c06f25860a547f0cfe10a8644ba8a9c06324d545463708260a27b490422b434f800e0d3c89e514f8a164c628a4c7ed0f161faa89ec06f258644e67e591378a8642fa819c4b9095e44ea7efc6cf091d3ed67da8006869f01bc003834f04fe0a1c9618fb5a066150c7ef87811fd10d3e7f2834f000e01bc9618fb5073e44a4225903188ba2d427f2c55f000d223e333924c90ab029c0f28035017e08c44478854869f0a647f2806f2586028c0df80071eca0d3c7dac5431fce19bc33f8b62869f001c89f914120620d3c3e3877522853d9689c85431fce3ed489b8f64a27344fc7c39031226f19bc0f28b6315be44c632081f89fcb0a6403792c3000e3f9489f84b922a944ae30985aca24f23dc2d88260a24b449489f84af2271449626184b72269430635a9394a06744a43c091409fcb133c25b91409f131bfc2544f158de212a26e5c0df10590bae03082ea987749c4a31497b80d24f2a4b8c6e127f125be03193b692db01749d8496b89824f1a4b2c1db272d258e0ed925c92b31b8478a495780ba4c3a4aac06b2899254e0299368928b103c934400988d2002249fc4bd229524de02c926a926b0dcc9fb493380ba30ea498c05d28111a260338688925f11a49eb492d80d65012495c4632791249e03594248b4708cc2d1418b8362062a3ddc7f90f75036e2ad80da83db074c0f6420583aa0812104c1d504112496325927e90071fc4401424584660912121c23304850926119824883df074c0f741f183a607c20f4c1d303d107ae0e981ea88ef118423b447988c211e223fc46108fd082e0ea820a840f07541034265846a099212ec23504b9126e231849a84c308d4130425f846a097a409c7f31025238e194928891bb13249f840ff91c603fa445c8e3111521fe471887e91ab24fc46a484d927e2132425c8dd109520d649b883491eb24dc47a4857926e215a054c955015124064aa890091d725ac475483192d620c245ec96b1179234e4b888d290bf25c442f48fd92e223f246bc97b11ad22fe4bd88be9247254c4b2488f92a6223a446c963111921464b78850905325b4414478992b21e22475c9570f11181e49a860691cf24bc30348d99262181a46bc92b0c0d2356499860691a724b430343dd91b20f72431c8d507b9218646b83dc90bf234c1ee40ff90c603fa426c86101fd20c642f80fe81532134054400b9062002a414c829001520d641a800a919b076ca2048a78dee4eb244ec06b281d0e6e235839a90fb12fca0f436988d60da2436c2372721091e35e82468e3b11b438e445f8ff2117a2ffc6610bfd21ae234930490d310ec941484988d24c02415c1db10f904360ef810c8f2f1fec3cb42b584760ad2280c46d0a0107de0ed81f683f3076c0fc41ff83b607fa12bc23704ad1236234848c892711a424947218ffa1c82404c7f91011201e3fc8806900b1fe440244a988d612a21a0c23d0681160e237858284230774108420f83ba083a406c7f91019123e234848e891711a4245479d8df65152058c23b0161174603f92a8894f11a496a44a58c9249e21a7d125226a1b8425540098a52123a003d149000e44f41a7806b224e2124141913104fe44ac00490c1036a112c22e8ac2859f15ec2eb400990920284424879d038644c4860806f000e44f41a780651fca01ac89382cf037e40cc8a486df097a4f1489b804704fe44ac2258469047221ac00480ab08fb059c014400990921e740e191312182112c1678007227a452425e81bf069e01947f2806f26ba21aa003c0071092002414193d4842b0d0c9cd4009859e212400484dd226e452425691270dc208d4003818f0f3a01bc9e293112066252c4a4896f12da239c44e8215226211f4000826105da0a5489582ef1fca3e240784215a292510c0034009800e11ac424879d00de129c37b9149229e510c2529130800f0024424879d00de4ad4004846b10921e7403784a70dee001c8988849042a453a252c849042b0b3c14a876d2255001e3ce8009109201bc8a482cf224e1b844158869224e002423588490f3a01bc2529423059e452410a879d109206fc819800908d601bc252816b094e1a4435085d1008e177c247802909fe001a434d127001211ac424879d00de1294a1184a70dee453c2d9929b22a64cc443488a69057028c0238043226e40cc255c4c92789085689b84c910d90026424879d229200248938283226223340df810100861bfc10a82cf09ba44dc35a84ad08d601bc94d84ab22a616cc36e8707105625341d589530686249496f8144919b21248a48009224e1bfc16784dd226e12b4235879d00de40cc2c793f111ce25bc49193f28e971e2c3ed4009859e1b8410a884909ba44dc35a9149095a1e74436929b22a61d2c021810111d623342d980090b0a16340a2915106860d74898882b075523363ce81011092010c10a82cf09ba44dc35a84ad00de062438392c9129a16144a98145119a0d0c1d983ab226123ae16788cf8d6a098a23ec79d0202212402182cf0d6a118423e474b8f3a4a6c8a982cf0dc2085442484dd226e11848a484ad08d6)))) (q (q (ReplayFast.packedGroup 6 0x17a610880a10422029c85d8061245a17a490a85dd0b762b2c0ce911e8bd302dc26e84e309c247dc91992210a6e118401c850b227226cc57c8ac711ca0534414421180ca46b405b90bb245a08442f48fe30bba01cc05180450086457c17290610582065c55d4fe3a1763f9c7f18acb263a16ec90a80731f120efc1cc4fe3834617b48ea8afd077e054c7f14fe796c22b140aa8af68bd342ec91685e9261e2b140d18fe7077e4752987d0bb1fc2485425e930f24664b5e14d91d48bd342ec91685dd0cd201cc2ed80a30af6011c02191f720c2163c0cb8ac8842301948d680dd217648b496b9061038a447c8ea844b0406084422e8af48423083c10890c3087a19a45a88b590bd22d5a96bc065235a029c85d8061016e03ec01a93af223e0794147915f05ca08cc160899d017a002e429800a80cb0194a0748c18406447a432c86511e5047626e84e11181019608e806520c20a6414a828b246647548af86e126264b5c9fb5425a5e64852a0ec24922bd506e370895fa6261adc4af411d895a0474807806300ca41849168299246612f4370921500e60a5414591d522be4c4c448875f04c20be44bdd3ab24690196032922c92e3150c8074065808604748078971217601bc0df810112f6485403280a3095a0a6413f828b246645ec8af86b725d94bce2a1922092f701bc4bd52e5a5a209224bdc11d014612b426e84e309c209fc91988c122f525c688f941d12e248542dd814b0bba4bcc910811d201e080c0ce84bd0dbe4f544bd88f111e6000c95092c716c2139c8fb86b5265e140c9724971a5e6488408e900f0406018402184e1053209fc14a828b246645ec8ea915f28720dc44b886b7113e000c13192d1099209248fb834d206648da979d2f3246604748078543242a5016039944ea5e7133c337811d201e080c0ce814b25e607148ea827f014244bc8bd52aba55645ea96dd2cd2429047614c923325b647dc08e84c924590476a0d92db23ee0a2c8af8299246650147d880370d6e0a548ea811d0efa010c910906126262264969932f2847140c2b6541ba5b647dc256809f02394b6e145915f053248cc35b941b052a475413f917b00da4b6c25680a109ba48549fb806b04c625241b893e12176007c97652db808e0a2c8af8299246650147d880370d6e0a548ea827f22f601b405192db20c240cc0df923721760d34033824924ae50e296dc29523aa0a64919806d04fe45ec91680470146063c145915f28363b14760834b2626225c96892e712960eac9fb8371099e12f485d9221242a15b42b892c30a4a147c33292daa83f1df4910411d823a507614c9232823b0474916541b8dc2503e13f917a823b503ca028fb1007250740c780f92836418446e858f11d2219c08e81e5223d506ea0e81c523aa09fca0d917aa83b01b4051829904fe48cc8bd9405281e1b847d8801f27ee252c4a492a127c244e490a84e12441503ea028fb104fe45ec370940f244244e4950894b27ed503ea028fb104fe0a54145915f006e1adc8bd91d500da507427080a1242a01aca0793e725da42eaa0ec6b70dc2028ca0d906112be4c4aa0dc1bf2176019ca0ac371119d44be1cc912ea82704cc20e864b2475503e35a9278a80b01b405593f90ed248d29fdc4ab20c14fe618480f0a7ef0a2c8af93f38d6e1c1a9f8c06d09c248843c091ad0ed648d49f6c30926f1230604f922123ee48b48078781235a018c35a86e1052a475446784ab0e0e0dc4830894b217606fc95092d102020a2c8af886f807e51a4124858510dd0d1e421884125a21d7c124932904c251942038347055610b442f88c106fd14f602e945c8a6f14dc306853ca2b71d7c9f0889d003e456a9f3c6eb00d608d4231875f265a4f8444e849b014a056c4145369807a4da29f0c6eb00d61d7c9efd40b04c1449618786f92575420684085bb22494f5e0d183aca7ab01a49f053cb8f4e1ab29e4c3b908a94f1e1fe82d3056b1c6c15a53c58872115a987c5bb261d0ace15986aca77b16f43e653b78b4e124a9d8c69b0e794ea63c08006856b02b415a5147882e104c9cd507ba28e41ea9cbc7b70b514e46376938ca70f03ec9de53698b1e11e2987c1a315954c1694387daa60318fc40252f3959a430c55c52df8702062296ac06728714ad61ae85a8a55310ec22c4fe98dee4ab21a7c34f0e263fa285fc63b0b553fa600390bf0efa3fa28aec6b50e0d42fe85f834f01324572944c36b04c54576003877d22b94a0e96385faa4ff4cb493cc949272949ae38b892ea2bb151c95686f722b949a6950894b2621456e1b58188825f04bc086514f8d661c1a89cc039229d314e35f946897cb2f945fa815318a52f960ab815517c944de0ab849aa17f001c2a1877d22813f9e5b0815716853f9602386c9091d3f8e560815516912e361018b8c9f7b105c91d434f9fc242fc7f1834f1f7a3f9c2dd8fe5000e3f2c337867f18fd44962df915aa10341fc2dc9080a17f3f847f2834f000e44e489b8203224a430c57b5063a0c642fa92ec683265d490630a8678a28f16ec2de9146a273150c83d512f86e22d0a861c6670421418e86185bb20c544965b18543227e19bc85f50338b4e49627f0c073258513fe0398f14816b13fc05a4dc99b8e37243114fb5a8ca20d44524f658a164cba1a7cfe100de3ed478a834f008601047b280069fc3) (q (ReplayFast.packedGroup 6 0x90aa19c06126ca3d7aa17c6c127cd50b6372805d28530be4a07c08d28174d1413053fb80c23d7c9fbc4cb24594fc62dd922ca7cf1f8c91b53df89be0da29ebc06125ca3d7a9d7c0611ebe0a149c3d1d526cb06dc916533fa8d648da98ec0611ebe4bce25f922ca5cb06b491652db89b6123a96bc0611ebe12b425d84b525b54aae0308f5f24ff066488f514d80da02ac9f05127806e0b049945031807a0d2c1244fe380ce0dc4a324b978efe46b2560c91111cd14de01f84b30a6e09224b8d2e5129517a634892c08a6f4b444a5939485d719bc88f415f8c2619e208ec55723ee08fc8d68fb105ca14dc160850b172d019601f86c313660d2c4768839049101869168065235a047490a82eb22be01840158047008601048fb90611f6212c42c782c1261d01869168061023a485417585e92466457c0378065235a057c25684b70962028c91091f7037e1b24a239061223e00247d882e5119a0b04460c1e515a9057e9168061023a485417585e92466457c0378065235a057c34186af0d861b048fb923709d225c481980a3050e511c830818f22f6161401d911f00d623041218891112e1d7c43394090246403c4a6c1e527c202ac7d848c1a23e48b415b82c11f62002491085430cde403c9b28b6282bf17a4919915f02be3f8c46091f7020200fc83089b311da20e4124834b25ad057e2f4923322be01948d68343129a063c0df81c320c2475488f803b0896057c12449b38b1e51a24a6c06f01460a1c27584e922f648848fb806b0dd6150c01f900f0492253444848c180de2b0444f88f11fc647dc01f89b311da20e412488c1050e45ec03586eb113a4cfc24d48c1837e070c4604fe389d225c45994ac180de4a8496889b323ee13a44b880a3049206fc01d9060936700fca3485850b1e41840df814492e301bc27480a3053606fc460d1d5069641822f4d15f00de01948d687030dbe12f435b85e911824754383829f129608e495092d1262641840df8101014621bc8fb846909ce00a4910897106860d340a285a7246d25c612282c11f6202ac4b845e980ca46b40158047008601048fb90611f62163c16085e89183070c35b806f01460a0c8bd806b097a1b7c03788c125da47dc08093fa85d7047490a8061245a0a4c91982eb051e4752175c2eb04f245ea175c045097a01bc03582eb20c206fc08080a325da230435a91f685d7011436f839f097a01948d6810f095647dc36b88c1288e447c22582eb244200247d888cd03ca2b7a460c065118246b24a6d32d22b616cc24d48c189ce26ca2f4c4c9261d0bae2679030823b018403291ad1fc60472108c585028904760378065235a04744b7923282cb0d2c989815fa5e20eba08ec06f2595018603291ad217608447d8804102be403c03085e9242a01cc08e923309c60a1c78a80a322f616cc0c7829b05de47541b8825d11464e9c4608164823b17a490a8073023a1b6496085e9242a019456091ac823b17a490a807302be0bac2d992ab0b6604747f042eb8bd2485403990bb02be403c03082111f62010403291ad129a45ec177826111464e9c08e80a3031e4c740c78065235a07148ea911f06e20baa08ec4ad023925362f49215217648b489384dd23ee1ad42709221095a0a0c13c931123aa457c4a5894d034600fc95092c70bf2156c99751278bd2453490a45e9a176057c807806104223ec491685bb0bd2449c8bd8287246609e436f84bd22be126c35b927ea24f16ec030804100ca46b417786eb224e48cc97988f70b62502298ed11f270e4182979c5bb0936243c25892dba44247dc3648008a24f1bac25e9127093517a625690bb0b76403c03085e924661b7c24d88f5129e25c491084e7262247da2f4d00f09d64bca0afc2111f6242ec916815f22be17a425692db22f60a1c91986b727e2485403485bb0dbe49fc24d52db895a4b6c90a84e327e248ca96dc067015601b42dd86eb093623dc2d893de8bd348b485d82111f6201b403291ad0bd2475414d923312de48542ee84bd12f716ec5b0496f8eda25ea487c5bb096e126a2f4c06d2176057c05585e9118e1d7c4b7890f24660a1c8bd806728160972487c39f00da01948d68703053e243c96d496f80da01948d6836b06e245ec143912512de48ca2f4c5e906d64c741b89233050e45ea98ec39f00da01948d68703053e4b6e892896e8bd3019498e91ac82bf02ac036828f04f20a4c8ea917b2466068c03386e128720dc4451875f274e252498891f725c603e40af4211a17648b403291ad0422403c2f492db051e09e414991d522f648cc033943906e2228c973931da7ae112c88f52db80da02dc03291ad22be0b9401b82c1161a4b6c8fb804701464c741ea91d4a63b063c023915f00ca46b498e9033223e48dc225834d075e4bc4121531d873e457c83080fb06962c1c1218367112e1b4c43394470b0a0482987c6c326524a74a3452db89861324258922125b648ca7f1c4e309c226cc919496f8eda48d22f4c211201e48b405084ad00da42ec03291ad0bd245ec4b791d5051e0a6c8af9233006e0b042d1889127ce4854560c4e113671e04910496f873e068c1b88399158117a605b8065136646b2108c0b7217648b403291ad014e08442f48201014225bc8bd89b3850609e48ea915f05ca068c1608aba92df01948d6896f0dd61b8490a84e32465) (ReplayFast.packedGroup 6 0x372c8ea81f322f601847af9061005e403c02c81ab011221043af884325a24aec919942b05da09749508543242a48b44d991f709b62d4414683a1283950ae198828d056e4ca48af52bb80c23d7c830802f03e645ec6e591d5201e01640d580892782253c37084d30e0d372e0308f5f20c200bc95d923325ca46b40f9917b245a135429e884325a2403c02c88410ebe4544176911f285601847af802f257648cc0f9917b245a135429e8843201e0164420875f22a24f044a78847258e211444681ad0dc208d422386710e0e17ec118822f0d0e044c6e5542b86620a2415b85a322bd509638393f78d6e0a248af53e78dae5252972c1f322f601847af802f201e01648a988a527824b9404452bb80c23d7c97280611ebe0a448af802f201e016438f93e6972f26cc8fb471f8d820d4404485d3912609220f9cb97246607cc14291d483e707cc5cb923300c23d7c80794a5235a01642e9915f006251ac42188452542223495d90bb033e509438f91f706860d2c361906104824fdc0a152bb80c23d7c9b292ba90df1b0c43752bb8ba6457c807854b0df252948d6871f06964184080807b00c23d7c018805928d6211c97381f328560dac95d92b903120c34a59c6692499174e5cb827b246507ce5cb9233201e52948d6818f03e647dc14291d50ba65096364871f06960d3483092370b4e0144a23838989b61394a1241f3831e01847af900f00b200cc0f992370112210c950922d09964f720f9cb97246607cc1c453f783c6447c101844b04550e2603087e3039909060308f5f006616149fb946883e7063c5cb923300c23d7c80794a5235a152c37c823900b23b14760807b050a47541c492bb04f60bb4186830b22be00c40448843108a4a8496888b7289a48dc363871f06860d2c8308101223e48b4225832704820b047d894af23ee132ca34858503e60ff4a58c78f068152be02484690b4e00a424980c5028d1c7e0308f5f00620164044884725ce0e3622683ae87132e5c919828523aa063c807836b07120e342e9c27b22bd0e360308f5f00b200c4044884725ce0eaa1c4c389071a152c37c8ec51d82174c1fe830b0e3d174e0b4836b00c23d7ca5291ad172e48cc0c7900f00b252bc8fb80330112211c973828523aa063c2e954af87c60d0c5cb9233050a475403d823908d21b2413d915f069a0d2c91b906100a2169c0f98029016a124a0f9c04903e54cfe99f903122bd4cfe35786d70daa4cfc8fb54ad92321702a55c04d091925be4b7878109b248825cbd4a5172d52a635b91268e3b1b5c0298492815f02bc38e54a78066023aa52c54b060a528e3ae854aa9434f044a780611ebe527e2609394a93b4ff4a4dc02d29330164046549782020d640a2549580a6511a93fd27f011d524e02d802d2923253ca47d3c101195236281932ea7fb4f049fe548b89b20022a44c193011d48d6972808e8a9748d42a587692465521e2d3922d127e48daa42c28928664752a1ac6c31365213e36484e50011152e0308f5f109e48549799235109e485437180611ebe017ca1a91ad0a9647dc364948522f60bc42a082612442229427293c1001202340168fb0a90b152c8fb9235109e48540308f5f00be50d413d94850a824882a42c6c909ca00247d891ad00c23d7c8af8031011a210c96882c1224e090c3608285246e47541a59061290701448194009809a00222a5d235109e485437180611ebe017ca1a91ad1d7e3b0c019808d0a92152c2a0884310824a84968875f265a4df424d917b04f6457c3619127290351a4997862f0aea51fe28d947d92022362a3dd3d52459174e2e9911ea8ef0184a338f5ea8831b2496d53fb8b664ab29bec6e526f9213ea1a91ad246a213ca2a87712441213ea1a91ad246a01847af900f109e1d7ca38917b0a8e1534910921500fe4b32427d44123aa512c0308f5f286a46b402c8841109e023404493fb1f62029ca3b93d7a7ae4182a3bd3fb1f6212b40308f5f28ee51e69fb91f6a8ef512c36480510522123c8af850328eb0b0406053fb895a01847af93d720c201249fd91f7245a13443649476a89701847af80310522457aa20c0611ebe50d48d6923528963ec4a20802b006200cc8af91f70d9648b40db94751082024425684d128ef0024910547580c23d7c3af94710a9a45ec90a947380fe4b72a20d441246951c63728930a89b0d34a26544b80c23d7c91a802d2883151c2a6944b28824882a35c0611ebe4d94044544b80c23d7ca1a91ad00b248d42a6944b242a42ec965819f00fe02248bd88410dca1d7c498544b8a9a51bc90a5435a46a01847af9443286a3ec40168297050247548bd86e5289612b4a35900f05f2098445293c1011215340cf9215217651be03e92caa8d701847af931d242a5154910946789a248b2a25c28122f601847af94351f6200b4a21944aa8c7140ca2fc6c3265d512e91a86e500c23d7c04688410ebe512aa2ac6f127bd50a6372802d28515146227911ea89b1b041244f658d863d92a25c75104c1512627e8720a88b0cdc1cb52f1a5e20eaaa21c0611ebe0174140917aa883137c90a543f8dca0982a1bc1b3223d50d614b91d5286648d4140917b0dca01847af805d051a457c14b91d5286e09847f182ed05f242eca1a900ea86f01847af8031128d4b5e0308f5f25ae12d402691f6a86b01d49bc52eba5d6))) (q (ReplayFast.packedGroup 6 0xdc49dc825c9b974aec6e5854b260e1a1a95dc54b087e1d726e5c0611b960732819c5b32759372e0c791d50a0a01847af900f00b204448fb8033011a21144468843254202f4080911f245a4f7491b88310b4a09043388b97089e08c25cbc0bd03c62e5c0a3450d8a96143421d875c8d0f02f4080850500c23d7c8078059022247dc019808d10824cb40f9917b0306061c03e85b3242a1bac24d45a5906214140308f5f201e016408891f70066023442192d10b4a02f2286c0611ebe475488f81b1088e14148078059022247dc019808d108a223442192d1254202f42868687020219ac11881e3245a4f7491b883104822e5c0a385a5868616925cbc0611ebe04448fb80330a0a403c02c808d10864a8499792d1017a013c024915f1f6202ec9944863882e1162343c0bd0a1a04040a580611ebe475488f81b1088e14148078059022247dc019808d108e4b9c422888d10864a84916883128d24cbc1d685030d0e078c118866f0ade4882418c50500c23d7c8078059022247dc019808d10821d7c0f9917b0d061b0c35a940922be48cc14691ac8d0f07cc8bd836d06de04448fb85870b0a14140308f5f201e0164019808d108e4b9c42192d108c202f408782351d7e3b0c1d78343028e013c024915f1f624ca415d82c7014e17de431883110591696124835f22bd143688f91d503e645ec80790bb0732083c1b8820315e514160308f5f022251e21c4c0a704ba039c0ac882c8223044491643358d6e00c4370805910862104968875f0b46092449b915128ca0ccc20382f505ee079e46888a9059904460888fb1066a48cc427922128ee079a19ac0611ebe13540f3c1e700c23d7ca1b809083cf07cc8bd80611ebe403c02c884127821d7c4a7838924661b8426a893703ce51948d693f7066a47521c4c847258e04447d880bd00a2403c2a580611ebe1bb4364884f244251dc2a1921509b6511c2c292cb275a01f42d990bb034217da0f3d3c1129e07cc8bd80611ebe1b8426a8706822302f402881f322f6403c0308f5f022248cc37081e7206648dc359922d09aa52720f3c1f322f601847af811124661b8480784ad293621043af805928ca4f044a7833503ce475219ac1f322f61b8405e805106e242ec38381010d5e1adc359915f246e0d7c2d382570e3a48f40a341e783e645ec0308f5f201e044491986e1293621043af8931235a4f044a794248223403c1c480bd245a01847af8111242a12fc0f9917b0dd6118c364900f014e00b4028810f046a016475f8ec3091e140ca4d884310822144416875f265a030405f8261113a4f5424d840d05ea0bdc19a85b51062218a088c6c9017a152c376805109b6511c2d081110c2a4b2c9d6807d0bb5044605e86c900a2136ca2385a525b6152c37680b71d8a3b0429c938f275a19942b840fd805e132c4d940bda0c201847af8dcb23aa06ac0f9917b005e403c02c80bd088e03f428692210112210c42092a10ebe1a1ca0491ad0a0a48cc151811123ee44e40f38fb08a0b01847af802f00b206ac044884725ce0a34282915e8d0f403c0308f5f00b241840178dcb23aa06ac28692210112210c9508683245a13445cb8111246601847af90611b96475480781ab0a1a48842a1921509b6073c562411180c23d7c830802f1b96475480780590356022442392e710864b4407e80bd088e4c4c088915e8a1b4b948d6906101fa02f422380611ebe372c8ea81ab03e645ec017900f00b2022442393c125ce253c286915f022247dc14692330dc21516266915c8223014c088886c8a1b211c97380611ebe06ac282c34b075d079e42192d1254201847af802f03ce1abc365933f099a48ca0f3c04b108e4b9c22380611ebe06ac12b811186860eba07ec2b7017a111c83080611ebe372c8ea81ab03e645ec017900f00b2022442288b701fa46b4177832681fb0cbc05ed06100c23d7c6e591d5035607cc8bd802f201e016495d86830d0e0444910808910862104968875f28120984a3291ad05da0bd417b836d06620adc05e943922bd02f60308f5f20c200bc0f9917b1b9647548078059035602244218851046a3afc76182b705aa3ec405380c1017a20b4282850d03ce03f446d85450c0d044695d86870d0641840308f5f1b9647540d581f322f600bc11a900f00b24b948d692eb011e25b4421884705da214496892c706620adca1c915f05aa092c7d880a7017a20b40888113166248b441385faa8730d2c12152eba5ca46b483080611ebe372c8ea802f201e50e491994671086210414692d10ebe457ca0e834b05da4baaa1cc0611ebe135491652bba0c201847af8dcb23aa06ac017900f00b202240f9917b257648cc370906100c23d7c6e591d5035600bc807805910824f043af894f287242eca35896b242951ae2a586f700fa516438352bba576488497291ad20c201847af8dcb23aa00bc807946710862104968875f28560bb4a0e546780c23d7c02c946aa83b07cc8bd80611ebe403c02c941d04c14b9683080611ebe372c8ea81ab03e645ec017900f00b20bbc9728089246621043af9409283b09743758371242a42ec26f946ea57701847af9061005e07cc8bd8dcb23aa403c02c81ab011221043af884325424aec919941d235a0bbca04825d0dd6485491684d1136647dc26d8b51053a0e84932824b166550760308f5f28ce) (q (ReplayFast.packedGroup 6 0x4740308f5f2866023a163c30f0eb907ce9a19126823b152c07a86ed017a01847af805700b6017402f9443217645ec90a93af061e09ec2e885a509be136c8af92ad172e48840bb80ab023903d605e854b00c23d7c0f9805700b6017402f90bb22f603d490a41f383e64854919854b0dee02f403c945900c23d7c1d49061058e46b44b7850c858f0b1c8af81f3242a48cc2a586f7017a01e4a2c80611ebe0ea4830802f07064f044a78847258e4ab42d985a5051209d48ea917b28661b8438386b523ee48b426c85f905d648821d4c1f3242a152c37b80bd00f251640308f5f171a3ec401683a927820e0a1d4d233201e47dc35a81f3242a152c37b80bd00f251644a783a8a01f07cc90a92330a9602f42d284d9283d2e36919854b017a01e49f691ad171a25bc8fb4b8d858e457c027823708d602f403c80ab0052040485d854b24661bdca2c80611ebe00cc35a900f171944960818340a01f4f044a792330a961bdc05e807928b20ea638386e122f60c3ca5141f3858e457c91980611ebe12541d4802b006600bc01691f720c23ec436b81f3290e511c38e852909e907ce91986df00c23d7c26083a9005a3ec480782ed017a02ac4a780f100ea07cc85d500f817a01847af83a9005a3ec4055803323ee11a40179061005648cc26086df058e457c11b854b201e126c47988f7274e16c4425915122f601dc13b88cf005247541b581012176067c9e9500f817a01847af83a9005a3ec405582c722be00cc8fb8469005e41840158237224a00a4080900ea24b02f403a900fa7e242ea1d4c0611ebe48cc26086df07062104996947b0751233e03b9124875348cc0308f5f09820e0c42090bb0ebe0ea48bd88cf22a1143628691f69b9701d4967818c919f0bb4a5143a9817a01d4163915f00c23d7c91984c1070621043af86df265a126c46793c1129e211c9738845111a210c428854b224a0c3c13a8277235a47546e59061058e457c0308f5f2466130436f914f246e1b541b580bd00ea447c22583a90686403c9bc8fb0a01f112c0f2822b040203dc00780a526b2095a6e5c2c722be01847af923309821b7c9e0894f229e48dc36a8275017a01d411b804f06be0404a5082570d6a47dc23494af0b4e4d6c1738421028d233e2d982c722be01847af88cf1b9642ec8078277270d403e163915f00c252148bd82a5113a0dac4ad93d69b9701847af819f02ae475444e827722f5233e05e807700ea45ec85d815711390e0e030808d1ebd0b1e91980bd01ba152c3a480611ebe3afc761823f00620e0c90a805f09820b1c03b917b05420c7441888cf011d20c635b803110862104968875f0b4609248a88407055620c2467c0bd00ea4aac85d42c780c23d7c9198383242a130436f805f017a233c7d88c531b9645ec163889111321d7c99693c1113a126c04885b3031e055c8ad90ba9b9701847af805f0982314c8d6827d23aa372c9b280909b971adca504c5380624d0ca5448cf80c208fc05e854b01564fb4150830f01e10e0e11f80bd0a96018437b8079255a233c7d880ab27da0a9c1509125061e2e5c1c180f70cd2084a5cbd125061e060407b4b8d80c23d7c02d927e919f48cc2a586f7017a01e4a2c80611ebe00c411f88cf063a52a415382a1113244949e08385011a016c85d48cfa35a02f42a5830929450b1e91980611ebe00c42d182bb058e1adc124854b017a03743a48ebf1d86017441888b3a91e2292418c6e100ba4544a328333085a1a1e17e88b310c117de02480d48b171bac018805d011a210c42092a125a21d7c996932f28d24ca4124889d04c2126c27c85750b16101c199842d055619645d445a580f24eaa286d22d094700bca2e87cf094508c60c982308a0b164c6294449806625aa120c83d11b108c60478841265a51ea0f9c8f528f504469e0894f01bf1b8438340bd8a0a01847af900f00b204448fb8033011a4f044a781f3017a457491940bd80c23d7c80780590a0a04448fb8033011a02f442192a101bd07ce05e850500c23d7c8078059022247dc019808d10864a840f9917b0dc248cc06fc0611ebe00cc3f1922d27ba48da05ec50500c23d7c8078059022247dc019808d10821d7c42192d103e645ec28680bd06d6519412e86830dc20bb417792ba817b372c5c680df0d0e493434380bd020214140308f5f201e016408891f700660234420875f03e645ec2a58669031201f490a86eb045b4ee413040df817a2e34080814b23aa14140308f5f201e016408891f70066023442192a103e645ec0c7911f245a4f7491b88310b4a09045cb88cf06de0db406f850500c23d7c8078059022247dc019808d108a223442192a127ba48dc41880bd020209042d28b9703e645ec9e0894f25ca48cc42392c710821d7c375825b242a507403e92210cde08b42fc82010b66063206fc1f322f604448fb850500c23d7c80780590066023442192a1106251a42c38845111a21043af8461017a043c11a8ebf1d86098417a8671045a08c406f84490bed4b963709310919f14140308f5f201e016408891f7006602344218831031e1434420875f25a207cc8bd825d2806233c17692bba35a50ac9194b8d80c207348ea81f322f642ec1b880611ebe067c6e5900f223e083c5c64dcba3aa14140308f5f201e016408891f700660234420875f03e645ec2a58dcb2176) (ReplayFast.packedGroup 6 0x20545b2947788320d1a5b0cb430e9a0b2c5b0881516422d9421d946b88324a32a33c4192545516621d9451882e4a325f5c41727ad2d8657b8beb24c22e7c5b04beb8cca19ec31f8bea973f198c21b87c5173d512e20983c508b1510e15580e505f94cfe99f8972a85f03947f8542b8556079a921c38500f64ae25cfc15d1026490c10542cba856105c57b8b9f223e2b1410f8b0d16c62d0c1e8864107063afc217845d08b202dca178b61063a0cb41f4865d16422d9c155874f0f8a204c4be88ab275e0b2c4a28407047e2d9459987b306c550de45a82fca8670f1c22c542f8e461ca49518b64a8572bdc562821715bd50963f987f1190522d644488b4a83f105c88f497788260d1a0f8d38712ee07c2a0ec63b1d7d2fe65fc8bf6a8071b54368880ca7ef0f4c95453f187a211629f6c41927af10ec196845aa793191420c8eeea75f0aac19082cca70f1cb431a8802a70310949515365884a07ea9adc6d50fd14d6627c851aa67f24442cc533b88724f225fcc81517f12e7e5cf8af6a64f105493f922ca63b092c19c8360a60f092c1b053058f624bca927c22116c52e7e5cf822116c62e7c10c882315be2d94210924e973f2e7c5a852d7a5ae318a979c42325d718fc40452d7902a319295dc64125754b3e3938514a57720ac91d80490186049401452ab8c8248ea086c57d0219245643f8914a42b198490a528d87a6116293fd28f0c9a0b649514ec5882a0cac762525b8af617625cfd23f173d493e31f92a30e76488291fc3d3246f0cbc22e52358c7e3afa919c4f90aa548b61e9845ca44315b433f4b9f973e2b1290ac0e504152fae40a8b64973f085c56f821f16c6063c5cf8641247a08745a88beb0ada19f2855c8870aa52fae3328fe717d647540c38b6116ce2d0c3e28b5f0ada1d342ae90ad215647de37a9304a3ab10e48d6c3bb08a92fae5b38b5f06561d742b6874d01e62c842ae926120092e7e20a8421264e2e7c1118219171d2e7e5cf821717d545ee333925a930b1fcc3e283331309447e21c911ea2bf10e420c911f8776116285dc6fb27591546330815d092e154410549099212153a842c11503d941869468354a01f15ec2d449099212204a7efc13d24753ec61e3845c9ebf1ecc40448d591aa260a777c7b1101126164c288129d8b10ec22d4ec38c823ef275fc6650cf5246e48d8518972f51f428a496f823607c24a6c63b0cf5246e0f888e9920221ea446c91b130521c637d85c890c31404311484592ea240428d45f990ee21c22a5c0511fbd148e21c83b1247d13fe1dd845c89f7099c18843838c824a7a1bcc64103f90dde03e92c2868f10e41dc845885d70bac1a3806b00d23bba1a3c2eb1e36019c77a42eb80b6017402f9084858f017425f86eb011e4cec24d42bf8d86449a15cc58f0bf64b1c01e88e9136508c60df9380845f2af40728ab88457138c27f41f58d8e1b248fa415b80b2022208ec1ab206203d64498090817b01240a381db03ea188a030c54b017a03d41d485a5242a0184375917b05020a148d6822f058d01861a3884504562e5c2a580bd0752169490a811d01ea03740308f5f1d7e3b0c11890bb057646b40f982c7050a45ec93f80a98466118c421884125a21d7c9969329113a126c15f82b906f20ddc0ad8861105a13ec05442c7817a018411590bb057608fc2a582c705390aee2a580bd0752169490a80f505020a5c175917b23aa21043af892684630d1c1158b970a9602f41d485a5242a047407a80dd0e923afc76180750462210c42092d10ebe4ca4124822f080e46b4140829727da45ec8ea8fb1113a09841a282bb06de1a1a117c54b017a0ea42d29215046221043af85f910864b44950822f20c2040403a8347108a08ac11f8b97023a03d40308f5f1d8a3b0418e81f31f6202ac02480f7041a0e0c8fb886f038205bc467829c87070124364852312dd0d1e117906104560ea436186c123ee520c91b4231908a08c2175c845172e03d414b82eb23a908c65cb811d070508be1158b970a9602f41d485a5242a047407a80611ebe3afc7618845045e4754142917b0dd608c444683472469223611791d5045650bc07a42318a9602f41d485a5242a03d411791d5050a45ec3758845172e047403082311ebd08be422822b172e04740308f5f069606ac047822f108d21162a580bd0752169498e9214845f4b9ca2883ae8457152c05e83a90b4a48540308f5f25e603d48af829123aa01847af822f20c206ac2a580bd0752169490a827b22f61bac14691ad172e04741c1896d10822114176875f265a223444e892709360dac85d85b31b9601d4100911f08962534115422f8a9602f41d485a5242a03d413d917b0dd60a348d6829123aa2e5c08e80611ebe403c8fb84b507062104422875f265a22342fc889d124e126c1b590bb0b66372ca198201223e48b42258671045d403e027854b017a0ea42d2921501ea09ec8bd86eb052247543658b97023a01847af8ec51d82511c91684bf036e0e0c4aa896d108242ec176875f265a01d4080889d09364b8c1b585b30166372c106938e972f152c05e83a90b4a485407a80611ebe00ac0188033005e00b4a25915f23ee41847d891d5046e09ec23480ab25ae45ec916895521762e3603a924e92df4e3ca2345f9823a02f42a582ed061e45ec286c6eb04c10ea638980f485d7))))) (q (q (q (ReplayFast.packedGroup 6 0x24c70d4c0f808e32d402886110c3a303c29388490e861ec42d64c0f9c1e382c2688a0383ba23061658d9a9173280c4608e1719de22e47018047196a383c60984ad097e1354607489391260222609c047196a01446a48e0f035a014c6e080f581ea091a45cc8c119de385c50186bb11720b246e08045009e32d46a48e0f099606b407e837586ea23b2607cc0f1c2522e6308862108e214ec4608cef1c2e144c50183e507ee0b9c45c804f1a9211c4308861d1826383a5dbc4cb1c1d22e6308862108e214ec4608cef1c2e144c501802b07ca0fdc1738dc1176e32d402a94c711720d744068e1f10023052a63ccb51b82144c35d824711320a9c969932f095a12d4607d2cb1c0d22e628986bb181e063c0e08e0f1ade132c02d88b9265d303e28986bb03b6050c2c2847f11da20e41234bb783b62edc0218d4903ca366a460ca0307ca0fdc17387791a0a303c6678045298e2302a70c50b161d537e9488d369183010c6b181db118236d2a6ec2cb1b69303e3bc83e507ee0b9c50194dd1ca600ac68294e11ba6013c607877f1d4d303e7298c0f095a12d49658e6e981f394ca708dd31ac6537c421884125421d7ca728c0f1cde538ca68c1e103ba1bac49894d0981f358c72981db0c22187474b85ab26d2163c2858e8509be303c05d8bc4a9cb0174a71c27b1be1538615f88992782538c75394e11cde017c25a808ca9c70afc44c93c1099a526c046876d1a6e017475b94cd061e37c2a70c2bf11324b4c9e0945b29363d9469b94551d0953760158053008e0144a638dd3199e358ca6e94df9d2e06b4048815b097e134426a8d371cde3a14a2a8ea6a9bb341442192d1265252a4a1c86c11d4e38e43f18ebaa9b7029c06054d79b4e12cc6d84c138b56163c60954cb8a26133499754c9a992398c2688e66a99312ec25f8e7ca84f4cbc3e7808ca63f07840ee8a4d861e03da524c1e51b6128861c293b4943f016c0c99426940f03dc96c4a0383be078450f8a4d046e4b8ca6d80291406281c16294de940f1844310853b07ee076c1f68d051d6e28841898df105e2296405d8a06944309ec3b68ea694070f941fb82e7149a07840ef823700521a5c12b81db07da07745108a03263e36d41e1821914914c7e1f283f705ce184431081e103be2934971853b046e00a4a6d823f143e0fb4a65831329ad293650f83e507ee0b9c0ef83ed03c2293498f94c9062608e4a6e8028a9bf1d9c68454dda98e267aa64d4c703c20774a6494d71d6e0bcc0768d36a9af53240f081dd01ee077c0f094d3047200a423494d6a98f5374a638d04a63f293450f83e507ee0b9c31081df07da18440f0853b08d200a411c8313299a534ca6494dd263e3412a6ec2c1058a374aa69d4d305e60bbc6fa54d38c421864308861d1a3e0bc496c54cd83c2077407b4a4d943e0f941fb82e70c42077c1f6861103c2077470b8cef1c36370452682c90a7611a401482390626375ca6482f9148f03dc6914a1f87ca0fdc173862103be18440f081dd148e385c67794db1b820b24526853b08d200a411c86a1143e375ca6682471c0e2244375806b0ebe098417680f701ca348a526cdc10592077c0f08a4d0a1e144c7058e0308d200a411c869929a6123aa6dccef1c2e18840ef861103c208dc97180290a76380c28989b8a9b337741778d28a63f33ac66f8ce905de0b0ca644a4f87ee0fb498f4a4d83be07845268a4f0051535e0ee8a4f14420394694851319bd291e3bc81df03c2291c01494d58d421a9c3ab54d389ca139c15054cda582137426d82a0948f0f941fb82e7299a37c4682874903c20774234846b1ca639bc01c86eb00d6291c6e982c10d864ca4a698890948f37c42358e6f00d61bac2348e53007207840ee8a471d4e0a4c66784b5011a2104a69c75f28125342523cdf108d639bc03586eb08d2394c01c8c9707ee07440ed83ed09661ad4a6992d311ea51a49979139093618bc28385750cb2234c482855301ba0bbc1888a070176291aa69c06b0dd607840ee88a522a6534613094071a6d53360ef81e1047200a4234846b0ef234147298e6f007253346e9827904f6333c75384cd299f017c36f86b527fa0232a66c2c1133d532e23494cb058a293c2898dc504f61ddc72754cb99d209ec3bb8d00a993077c0f08a47148a00a2a63c2c319d11eee322841f0f7521962dc88650dcd531605d81eea987099c1de82a491d311bc23585d88f73156c31480bb03de23a43dc54c1847608e418854bf8c8e02cc055862307ce07f2a5ec62d210952ee9478049290d05fe1138229156d05ee0bd817f005152e62bd85aaa96f0d7c18c47b98c524d623d6c7ad0f721ab20c0c4410cd2060410954b589ee13bc37892ac82e319a40b88212a95f2b7410d8af4a947478c7a584b523f54e1e32387b129454b5e320867aa49f15d42f38598908b18d4422938685970b2c57b92d7249e2d429c0c64d2701521e3269486a94b1934a51c42510110c6636a825682671934099431586320fac18a54a1826a233296bc2cb15ee527496b547d8aea235a96bd2d728fa19faa4ec81d16cd525609a85aaa91f190475f52638c82498a099c133290f109491d547da8fa4884a42c425251e14b422f42fd8eaa0bf2a3ecadf04322d42a3dc63f254551e63cd835485970b2c5b1cb6310362d9a5b0c63d0ad90b2e5b382cb16c2) (ReplayFast.packedGroup 6 0x9ec01494d31345542618994ccaa0f00b40198cf2aa0b0f941fb936705c237ec0f083f707da077407b827b06254d9e6fd83f707da4d9c9488316a4cb49945a85367aa0a0f941f69366aa0b0154a81d50306460c845855503960a0c9458f54ff8d8607caa7ec6190c2219ec2b854f58a9a4b3466054ef99a61dbc02a5317a62e0302a76c76f19a54d263f188089bf722e438b94ef1bf533a6018802d19d137ee45c8dfb141e27dc02a8d011996393c01693491ba20afc3618899278253b40f9949b00ba34cc98f8deca9db12b425a93ab1cd54d2666594ed29ea1b6437b86f9269237b40468841252253caa7ac71729ea53f402c931f1a6553f636880930a06283c727808d10864a8499786bf1d5e52dc6af93691d2552de02794b6a9e71d7c4988d329bf722e44fb83f707ca0b846fd94f31a021c5ca76802d29fe53f2a80c2cb1b6153fe37a8756a9fb3a4c38b8eb3267a39aca7dc6f70ead4cf602f933d10f953e62d989e8a9ef1c5ca7754f587ee0fb40f081dd0eb603bc18854f38dda4afc45c54ef8dda1d5a6fdc9f707ca0fdc17094ed19961c4c0ee8dfaa9db07840ef92e3095a4eaca748cc1197a12c466354e9a9d212d42658e66a9d3391425f8e4aa9cf1db472b52bd87ee0fb40f081dd01ee4af41b454078a9a34a29e6c76d1d354bfe02c8d2ea56b1db47394fb5a782253c8ae4a0f8d9e283a764c2ed2999387e3c0876d1d1137ee1658cac953f1db46694a4b80a24e6a507c527012527de3bf805493d727ac37c86f51bf527ae76486fd1be927a602f849a93c3077c0ed804f0281276e1af814691df1c5c9a54055917233bc02a8e131c1e23bc6ff89db196a00b426a81b70122210c9e092a125a2253c4f0846908d6380c70386df262127864f08e030d6a4f7497293112706387c6eb86d90db6388c366878b04724f3470d49e183be07849718a9f1b8200a435b82390e0e1b846eb49db80aa23bc4ed823704720a7a4edce0f11de27846ff83e507da366c22a89da93c301547098e0f1172280c26494ed29e5276e0da81df03c202844ed809f0051276e0ed81dd13b6278410c89e891df0f5470780551c2622e40ef81dd11de06140c1836b070a0e1c6eb8e2313d653bca638263270601744a58cb52542539a4f5c61d0c32175c2358e230dc216cc0ef81e103ba53cc01482371b821adc13192ff00c616c4691940704bd23be70781df03c235bca7489eb08d223bc01482391bad27ae0ef86110c3a078470189871a9216ac2c7819713ee27cc014498783be076c308861d02824ad409f48ef9ade019c02a8e130dc222e470794e929e633bc1fb81df07ca078423492e300520b846e080370d6e261c4c481a1196a13744778e06930f019c11a81db03ba27ac4c38a0f149628bc05c814d02a63ed2a79c4ad0992133ca78ce031c1653ae36788c0a9d335bc70780551c2653a46eb94eb29df13542648cb529db011c70154eb8dc2531c383894b129e4a849e094e7196a068404854e9850653a470386ff1c2600ac6b786190c3a32d426a81a129d6380ca7685db255953b6048884325424f743ef8e1ea9d7016c26a94c70056014c0288dc11a92517442193c125a2253c12483511c3e4e0c3ef8e22a9d300ac6b78e130dbe12f49ea806911e223dc950884b29ce32d40d0808aa9cf011c0218e0311ba3522a72c69b0e81531e35a86b71c06014c6e053838dba1c1a54fc05300a237049898d4894bf077c0f086a927052306293848e80ab33bc31081df0c22078402a8a5f005211a470188c11c1614d42858e0f1c16186430886770cda2a7a460ccef03c2077c02a8a5f005211a4701803908d6381c35288b90d8a0fdc1f28e0f0962531c1708dc10e821b0c281932f11ca23b4996884b118232d443e94e31c461f846ff48c183ba13ac46054e380be5082a63c46b1c0e11a47018e0f007212c413d82910526375c6ff8cb500d63054a10c1b7011d4f7e29a874094bf015445c82391bae08dc6e083e507ee0b8435386c503be076c1f6861107e61cfc40487e30fba1ec43d98dff072a388c0a383731a920d2c52f524383be0784a104c158996210c42092a1265a506443e8e1f0fba388a609cd230a9a386a607c54d1a45291e34d874480ab303c701802b11721b141fb83e51c1e291c38b8055196a011402182e11b8235243a086c30b1e140c23f88ed10720a6c8188dfe80ab291c37688b90d8a004c00a87170d5a383c6078e03099601549668e07182a017c265884310824a8499694190dce387c3c58e2280ab020c7078e0319de382c99592430e82093402a4a479c1e303c7018cef182632d42658a471c16142c9218d49035a0dd49b45243899600ac0ee804f1b823d94476884b012202340c781b7034201746ff8d6f2486375a523cc0f1c06383c6098cb50996386c0158cef03b6291c0278dc10d86305442192a125a2506499793291c3e02ec3ee8e23101e1c4c5e64c159c1e02440d98d9a948f22e46078e031c1e304c65a84cb1c3600ac3628cef07ee0fb46a48055035a024442192a101fa4da4341850304f609346eb83130e8225b4523869b05f2381c9ef8d229827383c6078e030c2218740218d490b56163c1438e1b07ee0fb46eb8313299a348c17c8b24948f01ac0f081dd096a50a45234c0f91720fdc1f2805305c2303c362848309ca136c7058e070a82)) (q (ReplayFast.packedGroup 6 0x2e411c8ae10a6a01541fb81df07ca076c1f981e1146a0a1c141827905c22a3c23580290086027c04d836115be2d7c2628a151aa22b5455d8115160d2d7e7278d0d1ba12a3e3c08e4f1ba239ac285803905821b0c99484af14b34a749974a35801602e402a828714b1267602a8a35133a3404524c76d1a11267602a800b017228d413c8a4916be26745478112933b188402a800b0172184411c8ae10a6a28d41f283f704f20b84524899d16bf08e40ef81e108d61bfc014809f25812926744876d1d01267652494e1133a3912547c2c10a82375252bccf90582001a50aca1519e529161e081770fb20e5a51ac0b9050e002a502c451089a367a4fbca8f19cd02e694880b8925313742d241138c421864308861d19ea0b046e440b987ca0fdc4fb82e10172002c02a88b907da0c4451a811329a64e440e282c10ab252a444c92d3125244e4a6c492993362b822accd3305de37b20e2cdbf05de3472089c055146a0fb41fb8311038a0f944fb82e10016076c08986a1148a281416080bb1b8e295c494932a822702e41f683f706220714005862103be18440f08ae10a6a044c2ac802895c3077c0f08469008e00a251ac3ed07ee0c440e280b90016015467a8ceb19be0bbc23581df03c215644d080288ab3188430880470a6a2c8c2ac809f1641071605c9291038a0fdc9488621146a0f944fb82e10172002c02a861116be14d44f88ae11a1b0b04a704b5f87da0fdc18881df03c2011c92180290d4e26843ad94d295c3150c68e4adf96be2b7c05d8b0c951f0b046ca4a7b87ee0fb4a844a598f02340251ac3e507ee27dc17088b90c42184423486970d4a4f7a50ac2c11b8927de05c800b00aa22e431083f703be0fb430881e1046e4b8c0228535248600a40899291062207144fb938d29a527de52c850b13e3150c69441c58a86337a089c46b00160f940ed83ed03ba33d4722850b142a28d46d381e5042e08646a989f114f6071422a40b9a522379467c800b00aa0fdc0ef83e507da07841888d2d05de268c4d08029008a0b8400382c11609002e1fb83ed03c207746fd800b151e398c0898e8901720c4c07b854d1a5902e66fd8a8f198a002c731805f15c2015467c89f70172077c0f082391a1a001c16082851c5e53bc9a4802908d2392425a94fea693017c9a48051096a3922a77ce2f1aae54344499438a6930b0404681f310861b0c9688e4928725452686c0551bf627dc005827b0171044e45c871700aa27dc6fd800b01721bb43ad83f707da044c5e1d2910621044e45c805513ee37ec00580b907ee0f94089827b05c1044e38b86c528a61cfc089932a9493292467a4ae183be078467492e32a0d2a3e3c1805495170f943089349053929262a08d08940f18841fb861907da184430e81e103ba0c4c503499d8a82395a089c46907ca1844a89934a817318840ef81db0c2207846808ccb1d0239ac01684bb08c6017c2ae899d0582374411b92e30a6a13c47278bc315162a3c05c8029009e357c089847990860232089d2a1105a044c23c499d9a02332c7408e6b0aba017c25d802d011a210c42894db252234ca005cdfb13ee0154a778e8100161dc4755400b80aa37ec4fb94ef19963a0468081e103be11ac6868239005200ac31081db0c22002c29a8e4f0a16121c6e8804f1abe29245704487898e543a005c8b90e2e27dca778d0103c2077c2358d0d047200a402a83f707ca1b3c97182e11ba208cc160874100a2357c6658d010056076c2818483090e16946998b1115aa267402c80a729b6044c00554ef83c2077c2358d0d047200a46fd88b907ee0f941f9861d0d8a53bc38b934b04f60b843a0873f2656120c7c487d10f4e1e5aa8bd5171c96131c73e55178996134472454ef80aa37ec3c1876f1d11499671381b71c953b261658da29a1b3b24a2d8dfb1d9222e4362846b0c42077c30881e11a1a1c5c932823725c600a429a824d0e81499645c8ec91a1a1c5c02a8dfb0d8a18841fb83e50c220b8493293de9a1b3434a7753678d8a0fcc30e87170d5a1f8c3f087969a1b01546fd8ec90de222e4362846b0c420fdc1f2861126ce33ac02e95192a2e14d4a838cf3011a210c42092a10ebe4df468487170e821cf41708cfd046e4f7435687a71a19545ea8c936719d6017402a8ec903be078497184db2a2e33a4684951b811a4d149be5519a6ce37ec67c84d119f94d9e764945b26cd545e1f283f703c2077c97182e100aa0fb42d28311053a0f44a81551580a2355aa86cd57035638ba4a3c05d128e4df29b3c0551bf63b2437888b90d8a11ac31083f707ca18449b385352a1a1c5c3a0873d05c208dc35695138f4e2022a86c02d08d6077c0f0950d046e00a4027951300ba0234421884125421d7c9be8e891cae359428593691d35544ea8681e103be11ac11b8029009e37946ee8d450a16544442192a126d237a2a88c091035a37a2a86c02d2a1a37946ee8dbf2a1f0afc94e8f64aa1b00b402e808d10862104968875f26fa375415f8e56a6cf4b74764526589b60a741e892649d9337ec4fb805503be07846808ccb1d0237b47648e4f25c60a82764c05d005a142c263808d10862104950875f265e1a0c49882611d9234ca6fdc9f726ce01546fd876f1d55542e6fa8de12a0b153468f53679bf6541402a83f707da0c5c0f081df07ca4d9c1708237049a) (q (ReplayFast.packedGroup 6 0x1e40398ccf00ae361c6fd87ad1be23adc75386e1268e38e414487811c2d3ade6c38d371be20fdc1f683f309b60a341488e17062238e41c982ef06e2306a6fdcae11bf601cc73784b71d2d37ee07b8d05009608dc0ef81e125c600a42358e53095e39ba3d6c7ad00ee01fc4dac25b1a6d22e62a18d368f5b03dc68281e10096155c308862103be121e97182bb8a664d820fac5411d6d03de05b81f51a6e37ec15d80f71be10aee24382bb199e07d469b8557016e26d475387ad051a22e23d6c05d04b201e403a82910f5926d615d8ccf005a017404688432542121c0fa8d370aae188430880b70a72077c0f087032272394c97184a700f213d2243c2bb199e00b40fa8c9703a2374c2438ea709a626d46f8805d0ed602346298830936b07d469b80b701ef01dc45c830301ed121e0fa8d37016e121c6f8828100ee002a243cdd3090e394c4da8dfb85762b864148cce936b0aec667805d005a07d469b81dd011a21043af932d29ba1a360ee84db1cde3a5c375889d121e126c130836b1b0e16cc1768dca890f0aec667802d098e121c7b28e1711da0a044258df10753017404642bb83ea34dc0f081dd249107d62ab86210c2202dc29c81df03c207d466785470a863adc737846b0dee01cc15d92c11ca6142c04f89b500510aee039804715c2137434c848e83eb02dc0fa82bb001601fc12d42bb857638e40fa802d03be076c41482750502526c6e98ea710861adc95092d104923d94a2693130686394c75d8d6300a2169c0a342bb84fa07d212dc5431cdd07d6414949b268a029c02c8df10752361c11a802d2936210c42093c125424b440ac894f0a860bbc7378e1704b651949dd868d0dd23a9c41682bb01f61f846b18e3903ea0a346e941f58aae188430880b70a723d94a268e5303ea014496d425b86e2096c1bd8e3905761f84753828927e6374a1d4c3a91be120a62688e9687530ea42ab86190c2207740728e971b6a19e43378afe875301642a38eb70a8639bc03e929b0dee4b041d484ad0dd2502ca4d4159846a21643af826104ba039c346815910512d7e92192c081ef07840ee807701ed22560ed81dd112a076c0ee8b5e9b632bfc10b8ae69b3f382c744937d1bc9365e7398d1b9b1637d402a8e9a9a1b06644a34cf39c2613047034c9d899a13547254b0994be2b7e2a38aa78a8639ca52fc6210c32184430e8d2d25b2150469549f79a3e37d42a38de4933b17b40aa8d7e912b2254569822115cd2256113821915fd1eb66f88d871cde38e474286eb09764d1a1d2c00b074a328403b8cb100ea32a44ce8895052232e41b88c9d196a1eb466782c507ca0fdc17383f307da0e4c584489580160e946508077133a1eb46678c9d00f233046588075195232bc14e824711221d7c44e837b0fc2336a3d6ccb529da267400583a5194227dc38b86ed0d8a01dc65a875b053a1eb415b8075195201e46608077196232e449388a1116e0dc41f983ed0726076c0ee82ed064e2b6c44a8af28f5b007400d8717001a0f94308873f04ae1eb440449f7803600743769366933b32d43bf8cca912b086465643a580160e94660807d195232d403f8cb105de0fb406e83f7062222524cac6f72719264e28388d6912b0774656820315dd0e96663800b195a225403d83a51961225624a86190c3a077465485d9040616ec57e43a581ba09641f683f7062215343ae8cd2817312fc4aa4055834216ec163400b80162254050809f00aa0fdc0ef83e503b607840ee80b9005208dc4ca898f13120b8410b89f7133502e605c800b112a138445c88c1014213ac256805507ee0f940ed81dd131a264c4cc821719ce368c6d88da70d6a0e941708d0d0176267a1d2c1db132607744cc821707ca0fb413c828f1b2e11546cf806b13560e9413148959172002c05c88c107ee0f941f68aa7112a0b84127824d0e6608dc149828f2486297c356846b08aa2b7c50a899c95bf077c0f0926e912b22e400580b903be078444a82370da201141498257005211ac46081df03c22b7c4ce926e95bf0fb41e18a1583b607744c98999043226aa44acaa7001601541f281db07da077456f8895142a33cc1608d1b0086026c6a181e515a62adc10e845b15b9346e0ee82cb00aa0b0492192c1022612c46e74cf383be076c0f081dd13362bb456a899f0052085c04d8aba942b015428188b9001602e44608dc5142a4a4401b83f707da34a4a6d8857113252a47278287062237741778b04912b22e400580b91182368c02a8aa715be140c01c8d9505820afc44a885329b633ca686cd951b46296601f86c314b20afa679d2911a352b7e67381dd059633cc45c800b017223041fb83ed1a1a0c5c18992bd15bd343645c800b017223041fb83ed25224eac1888adf850e2b7a679c00b00aa0f941f694cd19be33cc1778ceb05061154a814cf383be076c0f081dd13462b5c57789a1042e00a404d8abc96bf52bc5ac4adf99e634042598cf4954f15b405c4535954e14d425984c91ccd2a9e7228e4f097a392a29ac5351cd52a3e2268a7894af37542a68d1c91831b3c02384e7118128d62dd8aa6933b535c6d1453589623a4a05cc00b017208e45708a351172267438b86210c2214d402a83f703be0f940f0828304f20b8452b8a8f00521a5c3a04a8f800e38bc1f283f30086355c1b0834b160d28d631086110016) (ReplayFast.packedGroup 6 0x283c95a4dd3898212fc7494c139826381a3d6c00b010601fc3d682a09b6b1364a754d058dca4df413082f91a451eb61f6800b00f20fdc03f831100fa015c04587ad132a34dc6828e1b1c06375c6918e1319de1334a144d059a0a36d469c876d1a6536d656f88410ebe361c49b94711d55361e6f68d638eda37d269bc4d9199d341604584ad199e3274673ce4f09963a4a3d6c00b19ce1eb468284d309aa39f2682ce8109a23a4a3d6c07900fa01fc02b8d051a02360c6998ded0ab21eb2682c05700fe01f403c878102b334b46be8cf91bca2b7c01680a705de056256fc09129362b7a673ce130efa382a667c527094d325e6f282ef1a590f361da83cd030d2c1e2a18ca093c3278471e4ae18df20c149c64adf99ce06646724a358df24e324f0c54d1a4d276e37792be936b297c56f854d1d1120a66a4858f1c051a3629693608b171d5c18d4521a6422ada10ac3e50c221d0c3a086cd101107d60ef81e10d4a1a9c01440f78dea1d6a045cae101ee3a140fa8ccf09c239bc2758ea7042a394c0458dd30d8612b42908ae101ee3a140fa8ccf09c239bc2758ea71d2e0854729808b1ba61b0c01f84ad03be076ca3489b30b0a358c0218147068614da0face970d1a39bc02f82151ca6022c6e9803f15c212b40fa8d870342023c57080830d1a08542798e6f1ca612b4421884125424cb4a0c887d105107d657080830d1a08542798e6f00be394c0458dd30d8600fc2568c9703a2162c0468dfb1be2210c15b807b25420a040fa800a8d1b0854729808b1ba600fc57084ad1d2e1a344da808f036636d24dac9b51ac6022c6e980f71d0a2b8426f8ea71d2e020c10a8e530d8600fc25681db10864f0495092d1129e5064a34824927063aec2c283431d82050c94d87df039926d607b8e8515c2137c7538e97042a394c25684a30d1b015c02c94de811708547298ae1095a03dc742868d008a013c6678d63011639bc26f8e971d4e06b41ba88dc81173a5c3468045199e017c0278d6300562b8425681ad01161a345708045092a08542798e53009e358c2c78ccf035a017c01584ad10864a8428289db1d751a3610a8e5315c212b407b8e85136a3a9c27584df199e3a5c737803300be0a4471c828d04f606dc0478e171be22104346875f29a1276e3ee886500c126d611b82151ca62b8407b8e8503be1864308861d03c226d466784e11d2e39bc4ed8ebb0b52163458389e1012e06fc0148d8711d228d2583c0f71d0a2b844da8ccf1d2e085472984e11cde1b7c58349db95c203dc74289b5199e138473786df1d2e085472989db160f12ac6b149db83be076c1af80a1027d26d610a8e530d6a08dc57084ad03be076c0f08033136a39bc23580291d2e015c03e84a31b0e358c0d0808f10864a84a3494190b0a276c75d49b5842a020c3818ae1092a13ca12dc2ed1369085607b8e85042a096c682421581ee3a1457084e7199e3a5c5838d63035a08546e981e103be4b8c01684d91cde017c2728ea70dbe12b40ee808f10821d7c99689e927aa16cc6c3807500f634dc6f89153113a385c1b58289039e061a583c2151ba6014c07b8e8515c2139c667802d09b239bc02f8e9709ca3a9c25681df03b62c1c04793c1129e24fc75d8b5f8b4e276a583c05301ee3a1457084e7199e3a5c0ef81db031e06dc09f83591c71085607b8e8515c2139c667802d160e358c02880f71d0a2b842738ccf005a2c1c6b184e51d4e1adc26c8e6f1d2e12b40ed8b5f1d7624fc4a5949312d64b446c3818f042a09225afcb071ac603dc7428ae109ce333c2728ea70d6e136473781df03b6169c0a0818f12d52c1e07b8e8515c2139c66784e51d4e1adc26c8e6f1d2e06b44b54ae181ee53f474249b58ebe09823d6c02d2936029c0acc15910811a3602b86eb00aa361c03a8d37116624c2243c2ef033e0dc40ad934504b90aee58380bb1669096e026852926c107d607b8e85109e394c36181db03c20344024868d1ac503de0fa8d3704b6121c07b8d05009a0aec26e807316bd0aee07b8d05090e013423481f51a6e0aec6e98c9703a2333c0188059136a44e46f887ad1c722b84046884310820cd4968875f1d4e513499888299d761f7476047ad999e20a4243846901ee341402689b5227237c466787ad03ea34dc02c82bb1ba600c464b81d1011a0cd414b8ea6936b07d44da47ad857603dc682855707ee0f943d6513983be078411c807f0051121e2ab86110c4214cc72981f51a6e0aec6e980f71a0a121c9b082b70082333c26380591bf71b0c01f88b9a6864ca20facdfb1172385c0ee81f51d6f0c2407941f583ea39ba6fdc0f71a0a155c45c8e17090e07840ee8079065203b245cc2bb01ee34142ab83f707ca0c743d6c2e3090d1a3607e8e96890f18840ed861103c2035c068804d0a650aee07b8d050aae18840ef861103c2012c2438eb71cde0aec89c8d8685773adc73788b901ee341402581db03c20aec70b82d501a10aee0368ccf1bf6077434682bb29b91a3604881991b690aee3d68df11bf60aec02b88410ebe4cb434687811d4d0aee07b8d050096155c3108611057544e603a88b89d6f015c6fd87ad1be203dc682804b0aae18840ed861103c201cc03c807d199e34dc6c38eb71ca614cc01980d905aa385c1778781011a3a9c420875f04c2097437483711d821f8471c4eb780fa)))) (q (q (ReplayFast.packedGroup 6 0x13c42359139009637443618049126e357a278c3350106022c0ed81e103ba39ac5038dd105be012c06c852d09e25402503c05f066a393c23c80491abe1b0c02f89378066023442192a10f5b26cc7494479866a393c361803303b607840468dfb10860adc950948d01b10cd6045804d042b14c49b041d184b6020c04581db03c207442358479042a00ac0198031005e44e4609833501b2292416f8004842b11e40e8825b042a1eb449b8bc30f5a022c609846b22724c7c0268049009634a46a88dc500b2392c04681ad10861c7c9688a4d1cb524de12d81d1042a11ac49b9139009a539c701493784b6074423c82150f5a022c49b8a491d121db470549379c063774503805d126e0232524c6cf291524de70194d314911eb60458c13001a4d8210ac47903a2096c04582150f5a003402b80790d1a382c49b8de48f5b08540e88bc30f5924de69688b3126d2f0e04587f787ee0fb45e189948f5b085423c825b0f5a375c705805d15be01243fb8d4895bf1a3404547ad940e534c3d68059011a2926420875f22a2361a503c0dd0f5b1db43d647f78946383a10ac25b03a211ac89c804b009201fc23c808b0fee35246a18d570eda14b46b28717263e345402c8dfb056e08523fbc1d108d644e412d804b08f2022c503884325424b443fb850511ba29240458dcf1d3e29362d186cd056e024a524d3cd1c1d281e03f808d012201640d681a525fe4c7c3d6876d1b351eb631086190c22187494892d888f31e0423c825b009a155c04181dd1b3613dc165447984b611e43d681d108d644e45248a0701192926045884325421e045244a0780ba2b7a3d6d36104b511e612d808b0f0220e219acdc51aa21b4416f825706b20a920e8c25b0106022c0ee8335140e0744015803300621eb42ab8a4d0a6211e2526c1db03c2036416f8dc509ea1f1a3d6cc5301150746041808b03b607840e8878101a61a3406887f7056e0b7c47687ad00091fde2818e3d182511e62788ec883a3022c00681d10fee140c23c92a11c7a1e0460941d18096013400680b70c421864308861d056e11e495092d10b4637240e88dc488f311e40f081dd00be017402c8de1149a34aa3fbc1db01ad074635a846103a2017c36f808d10824cb424d8cdf0fea1fdc64982331281281e04581db03c2381c02f8839011a210c9e092a125a2253c5038a4901b2531c9ca4a498a0614b42988e0b2632380a503c08b056e0b7c2d18dc09073076c0f08a488f5b20e42d1433584b60cd450392b5016e022c0e881db03c2017c36f808d1086210495092d1265a126c3b68c9919ca337c72b87ad0a62168c675c2b701b1337e32c86b50f02337c9974ce59932196405b81d1009a012c72b8dd50d6a517c3c08cdf89f25202629d361182714b42988e48940f022c015803300621db43d6c1db03c2395c5038dd4866b0cd43d68c12949300ac52447ad80ee4a4219ac3f707da0c4c19a8e071c3615343d68d22949300cc0188e031b82281e29889eb85be03623d6c1dd01e51be60069290866b1be402e825b016e07443b68c990f5a0034015804b011a375419a8a068f5b022c3468e1e8df3358c6eb425b80161be403b825b0f5a361c6eb47ad80161be403b825b01161eb44f58c5319be00b45248cee99bf002c02b808d10821d7c8a88751001601dc03a8d9698a7002c02b8e131a0237b4755802d2a35096e3d6808b04b627ae6798dd313d639aa12dc6f901161c5c005807500ee1eb402b825b18a633d46f08d79005a0234420875f22a24f3c17680f71cf1314e00580570f5a1be403b807501161c5c12d8c530efe33ba629c08b0e2e00b404688410ebe4cb46298d6b22a20bb407b8d91267a35fa629c6df01161c5c49593d518a6454417680f71d45314e3bf8dd684b739ac6808ded1b0600b4375892d011a3acc420825b01ed2b7e3c08dd68df31eb437c8e6b0efe381a4f5c4d31cc612b42668ccf1c891be662987ad0016015c37c84c119d601ec56f802d011a21049e0932d129e337c69189eb0eda34e24f5c07b1a32348c3a4878113d5337e005807b0a8615344f5877f1add27ae36f805704b2022c368801b003a0f94308892b27aa27ac8608cdf1d36392c75187170a4e37c266fc25913d6022c7248e891d221c5c497914b1d192b7e36f84c119be339456f8841265a4f5467e4ceb8dbe1304005805701160fdc1f683111a7e00b46778cdf19d624dc2a688a51a1223d438b849b01ee33f42dc8d109a7f0fb41fb83110016130402b808b0c421864308861d011a21043af8e531a46347c9be92d90e2e39bc07b8d3e9cdf4cf46974e538982002c02b808d10821d7c1f683f70622022c2a68e531c361c5c07b8e23267a383a729d1530eba542a71ec6b5265d1be600580571c263404699802d1ba60234420875f0df2360c03d8ded1c731bac49846f99a66002c3d6808302960204045854d1d561be438b931a9be3052439e4c538f5a002c02b808b07ee0fb46748cf3011a210c9688df118a6385e13483109be339ac70381130b46371a629c00b01060a84137805701161eb46798df11c2e295c6098c531491385e9c6808a9be3002c04182a104de01ec02b8ce901161eb4679808d10824cb442192d10036384c6e88d011a66360c15f81f30a9a24ac72786c11d563acc9358eae99e74d3c6798dd31cd6134c2668e631c8a) (q (ReplayFast.packedGroup 6 0xe36378938c82b305643b88e491b3e00cc459415983b607846ea8e57006237ec04682b7108603649509462800f096c10a80050016001c02b801d1cc644e403e807902b1001e3c18214800b085412d81d103be076c002802d005e001c6748ce1052233f467881b70122211c97385fb028e0d0c1c645fb83a2001c002802d19fa33a41488cf1036e024442392c70116096c19a8cf90b0a19b42fd40078116074412d8005066a00c401986c51052001c6e285311b9e124c2c28d95036619bc0489283108d20a604581d104b6001419a8033092a020c0ed81e103ba0b7c06c85311072368a19ac0310066076c0f087ad2a0e371429689ea800b096c04588290d1a00144148495042a0cd44da81dd00ee4d7241cc4ef05950cd61fb83ed03ba0c4c079849514be2c2419a8de4800b20a404581d10d8a1c5c37688390e7a1cfc29682b705be001404585310a5a1bb438b805f0eb60bb4498830f1bf6261e4f88e489263022c298805f011a37ec4208ddd0ebe1432002c05f0106001404688410ebe150c3ad8d1d05da0c3c2868dbe9073022c414825b03b60784069873b01a120a604581d129ee017c04688410ebe002c10a81d1107220a403d89310d061b8c68481f304f6295a498c05f011a2104996849b1262362c2dd8e9a9263153468c85bb1a5d20e602f808d10824cb43af800b00ee01d441c849b12624df46b585bb1bd124c6005807700ea346a41cc6e30dd637d2414c4952a16534c28642158116085441446f98116076c0f080d301a2140c15b82df1b821b0c33cd32f253a4ca210ac8391c16022c12d86791c0e1be40e880831c1e13bc10a8cef005a150499e8e1b13b6388a10ac08b04b6085241cc08b04b619e470386f903a21eb47018e0f0066381c02f8c15011920a612d86791c0e1be450147ad89ca53aa37cc4ad096a12eca78467984b6022c33c8e0f09a2132c7058db51c0519e6707867900f2348c1f6846b04b644e41fb83111bae01740e886f101161eb467794290df11eb633c807d1ade06841f6846b04b644e41fb80790622375c02e81d10de2022c41c808f10821d7c68286f9a71a386a33cc46b04b644e46eb805d03a2022c0ef81db03c2002c014883918c208dc7018dc10d862edc56f8e0f0cf235bc0d0808f10864a84968945f2652140c6754679846e020c14e8e0f1c161864308861d0df207042d588291b3619e43378aa88df3383c0ef861103ba06144c394b91a9220a40d689f284b70034005804d04b6380c5db800d0016012412d8d49009637040268e0303a21be41428dff00ca383a37cc25b0df2381c006802b03a2022c6eb87ad1c3650b49488d228f5b1bc495f46f9801a002c024825b1a92012c6e0804d1c0600ac04581d100be2a9c6ff828529ee386c53d8c0e84b70034005804b0092013401581d104b61be43d6893114920a14526805f13c22f0c6098aa714ad304ea038e569787003400580491aca153468a4aa7940e06ac9e18898949b39146a98dc7023a38aa524c00d001628860ee935c92630034005804d29d11eb60e886f90de64afc04546f98df2096c04581d129ee00346f08df514f6541237cc25b001a002c02681d10116096402e94e929ee29eca6986f910821d7c9be82610dd639ca37cc02b01190cd602e8259011a21043af937d154e367a12dc00d00160744041825b04b211e402e86f100960124026802b0026003400a808b0d8a545c19a86f91a8602346fd884310820adc950875f28be4df428194531ac91be6026951700ba012c015808b011a210c42092a10ebe4df437c80fd265e373c74d85031bf60adca2946f98096022c34186c304c23754278c2ed27190cd6a8b805d011635446e28e4b066a51744a3871f1082395c72d875f0e2e1ab43c58e5f0dd224c49488d2884b7074400692cd03a20034005804b04b613c4026802b0f5a0a1451081ad0122210c42392a125ce1be471394351b851be6006800b009a012402586f90c3a18442d58a491b8a163c1f2861907da184422b8677089a19b46344a4986960e32510ce4b1b9e38c408ec6c30239281e3619030926f24dc55f811715b124de08d8119156d1eb60e8800d0016096c27880491ab61eb41428d4c8f5b0034005804b0092350c0268d510d86355c01581d1011606dc048884325424b44a2f93290a060adca29800d001601243b88d648df339246ab80071c5e019473e44f184b60034005804b009201340158ddd1a8a36fc361951110864a844d98de888f30034005804b03be186430e81dd25f20a741ea87e1077e060c2ed4335835a392a12dc00d28b60746045825b03a212b43e38c9d03a2096c04584ad0f8e339a0e8c25b03a2384c19a8e4f006613c46f687ad1cd611e4375805d011a1be4a79884088f307442788ded00ba096c19a8e4f0066020c0458479011a374442186d105be095c95082a506b20d6c6af85051d5d1eb60e884f11bda017412d8e13066a393c019808b03b607843d6800d00f211e4699808d1ba2210c42082df25421d7c06c94090a0649723d6c46b03a2096c0ef81e10f5a374411b804b00511eb612d84f103a237b402e83351c9e00cc046884325421b0c23c80490f5a357a278c1d104b60cd472781dd09e211ac89c80490096357c6e886c3023a24dc71a805b1b0628840c780911d26210c95080fc926f074412d83351c9e) (ReplayFast.packedGroup 6 0x140038cc7017a331406c83a5011605646608c61197a130c235913904f601246578ca500ca0a1465c4159800e001405e8cc502262c1a06cc005000e0e2205ec005000e0e24045811307ee0fb40ac83170e2e0c4406c8005000e0e942968cc707f618840ef86190c3a1b1413d884f259a514c39e8caf197a330415b803f09624c3c2c2858d0b1e335c65287b30179056606c8113000a001c0458159038a1bcc9c68ca129ea334a0e2c005000e32d46658a9f02b228d4045415981b2001400381131942331c65a808b19620bbc03181591982143445288f5038a332c25e854d0dce334ca308cda838b0014003808b01b2044c6508159198215349c88cd282b30e942968cb50fee334c3b68ccb08d6077c0f086c508f207d4014873d046e2a2a06cc005000e0e94045852d0226331c65a83f703b60fb40f0801d001a015c06c82b705be32bc0ac84ad0f8e32f425884c903a23304665889122721d7c658831126fa0e346694159800e00141d2808b001a32b40f0852d03b6036416f801d03ba0b2c0ac8cc12272137c150415982260fdc1f68e17011600140038cb5022632840ac8057198e071403d8cb10a9a143466988a50e2e23d407b86e719b5071624a8cc70c3218740ee8ca90bb216ec1018bd882b30bb417982ef19a628d46584113800a001c1d2808b022600343468005000e044c03c8cc1198e01d465485bb00ee32c437586190c3a176402b8611198a12dc487892d11ee23d466d85b1129e249c65c87df0cee335c336893f18fe1c4c6654113800a001c51083a4800f20e404581df03c2044c005868d26c214c40038239005211ac14386f8800f044c00581dd26ba044c0058839011620a400384ad26c214c41f981e107ee077c1f6831102b207144d089a30051056600384ad011620e4089800b0d1a20a49b085030a6207840ed80d1056e0fcc3ad85fb09c619e472741138132001e04583f70c320fb430e8159001601cc038806d00de0c442ec800702260cd47098e071ade383c10a897a866b056400583ed00e20fdc03683110226001c03986190c3a01bc2ec808b03ba156410a8335012a3f9a19acd6b05de346210ac53511820cd425c84cf1ccd044e03986190c3a01bc2ec81dd16422c9c5778095133a2af2003c159001601cc30c861d00de176404594f7000e0a4c089400780e6001a089c00b00e601b41f6807107ee0c44a69821516422c9c24b811282b320e404586190c3a1a3441487c70b92490c039807100da01bc2ec834f0eb614d437681588eb707840ed80d1056e4d8428185fb0eb5172604588390f8e20a434685c9112a028c37c846b22720f5414f46f9a6c2022c0f081db01a20adc28188290a6a0fcc37c8dd11c9e17ee36185fa912b20e49b0808b03c2076c06887330d1a01cc038806d1261172641c808b0d1a0a1c2e4889529ee01b40ac4895811620e434681e10b920a6c0ef889500520f941f68457142a369c6cd8dad1b56281425b8a78912b0f9430c83ed0c2219dc22b889507ca0fb422b8da71b3636b46d58a05096e29d2498ca4f02b122ce00692ca90b349845904839801a0104005482983b6078416f80d08eb7261c72246f983b60784069850301a20adc33c86b50bf64ea233cc7811c9117ee01f867887e73704701803f0df10e2666580050efe32d219acc971c15096e61f8815187908561fb83e5160a0a4c170415982b2188430c86110c3a3a24739854325b105661fb83ed062605620e8c03f0d864ca2003ce071c3601b460740058116096c002800703a253a43d694c882b307740798b0914be15347314007800a12b410a825b03a2022c1fb861907da187423586f12272001c005807d00f20c441c694d302b24eb44fb85db066a3a242688e9a866b0fb41fb831107e61f841c98b1d066a151c6be83711c5d0cd668c83711a4d0566235825b2272022c0e880050f5a05646ee84cb1bd105660e88215000a11ac12d9139000e002c03e807901160fb41fb8311071a1eb419a86f1095a056402b86190c3a0e243f085db27590e261c484cb1cae49944a343899afe121c71841599a52132c6974007800a12b404587c703a2001ca2a9516800f022c235825b227207441fb83ed06220e3412d8005095a022c3e381d102b251bc0034159811600cc19a8e491a52151c72b4007800a12b404587c708d6096c89c821502b2132c00341599bba368c72b8d0d1ae9001e3b78e9a800b085412d808b03a20fdc0ef83ed03c2001c19a800508d644e426f945506222654a698a530052015c03e868d07da0fdc18894d314a22954046884310821d7c42c876f0c421864308861d1a1237d496c83891b15001604581d104b6001c19a8005042a2b7c0058057011a21043af815900ee37849be94f71ce5056630c80050c22188430e808b03a2096c00387ad1c8a2b7c67a8215066a002c02b808d10864b4415f8dc910821d7ca7b8e731a0a09ec6f04007842a001400387831cc5001e2fd929108d6096c89c800700ba016468f400787da11ac12d913907ee0c4410a81e103be17ec014823703ea001c0e8808b18c21bc43ad81588bf7001c0e8808b18c211ac12d9139042a0fdc0ed83ed03c2015c03e807906220e34a69815905be0a4406c85030bf600cc046884310824a843af932f1b3e1a0c1308d1f0a8e37d22fdcd751bba395c71386e5268d))) (q (ReplayFast.packedGroup 6 0x380e00f801901d937fe39b87af100d1e4e3c983409beb0f4c699427182e60f046cb87d30d5a09c41cc4df19ad6369a4b7c4090c6625ba6f6c6450b5137a6203833303cd379636687bc9bbb192c0988ddc930b05a44c2442d855610b26e1c99d1b8533be2188cee9a3f1e6468f4de1883247521aac40106a9377606581f89baf0cf46e0468f846a1a3c12f4dd585b20cc26e9c04d26ed374683088029b9f1f442bf85d69b93344463f4dc78df64cca6e2c119249d217e155840710bd370e20b9372976f0ccc1d18bb69007102c4014dc1877e18726dfc70b012a09bc1514db587460d526d6c00f003e05126d5c75d0e01369ea4394bb0289368e38587ea856b4e04a5284250ff2076c21e937f251e521c22d83b7062e0cb419782b49b3f4a142974d9b882e10f49f84d978846544a6cac3a114a1364621183fc82df099c1de816e9b170b8438b86d10e79347e2048d1f1a51361e9a089868f93248c3e4437f87460dfa6c1d299130d34b62048d29253234b219fc33f072935fe1948267087e4a2a6bec4e101451d2e3f5874b0fd935e600f801101a535d600f80d286a70e8c1a94cef8cb633ba6b7c3bf082a0cbc9e2438d88460e326b5c6451ddd30c63a687511861347e08d8d1e819b093406682e49acb01040694d638d221d626afc43d2501356e19e83969aaf105422d4d53897e1bac4b647358c921cd269cc29f1a720a926a8c7b10fcd353620c88088e6b1cd43d788049a93192422f88090e5e1cd49e54d458de21ab2456c7b110091d6e9d788ad0eb5350e38982a487e313ec1f8861c9a7f0edc69941bb837621e24c2c33d0c3910b6216874f0cb6261269cc0450631251615589449a670cb422e4d2f8d960b92696c11b28f134ae3da87ec9a531024319811b03d9349e021813e940b10bc5024d23917a221268fd29906a934763da86ac9a3713842ec47a588761e8620f94328d0b1e9434287a09a3300340a04d1586ca013c1b14d11802e003406a4d0d804600540684d098cc610dc1034d05a57248ea680c43b289533f624092b099f31b3439f4cf580da4d72679c6d10e7d33c6135831499df1f14409417d8c8612042d4417982fa05e40144ceb8092012c1b34ce98c922c12673c64325c1339600680f099bf19244044a578b02188a3a3c885037721cc0dd4389921e10740ed864b28260e243a38a5713ed336e3d994a494bf0aac52f45598cba179c2ac4cd78c6a1c9c4014cd39306204a15ac2b507f933160218140859b22b41664cbd80ea060a65cc50912550bf621a82fc996b190c2994a5f8ea2297a417c82f011d17e6156832905c506f62fc81bc996318cc08b81ec995f01b40388310995b045c9274ca98d3e1a943ab47ab8822499a19dc57f0fa21eac19d45598aea1562652c6fd0fd532862598f3a993b084c03a924c9933431c7e782f921b5325e1789120992701bc0c14c7f8082028a639c00f01d931a645f887485731b0c15c4c618e260a8a629c06f031130f68d0919d0ec6467a60ac4ad0e0d304e153829f181f01c49b84bd981920b825e1c5e724d92ede0a9837e9613198c63a41e9821e07a2583c95d0f450d8619c810106c12c1620f8f5e83d302dc0f44adf8dea1f6a554d27102912a7e30585d88247099c1ca411f8e261fb2001c1230006047a23ec513236105b60b6847c94eb03ac53a48ad915a21ea545d24d0156294a53dc66118e929e601180ee87ef0fc41f183f7056529d607480288f2f18c4401433b86761e5a52fc5ff086650da52bc12b005117de91d85f703f90ace93e82b307f9295603c84f294a7084c926807501e129469238452949f01342494a4d803e0622524c52d0add28d62f39070944313dc83e84ec841319741044a158842033c173490f883a243a502c15d0cba081a501c4810b5d1f4e3e987d70d5927de20e923a8aa310bc2a8471f80761c7a1a7c4b3069d121e02e848693e7076ca5f47b9881a1ee24f8c05d284127ae25f94e293c312fc99e44a38992128a29bc6c30a6d1d1e00787468bf7191c2fd49db8d664e0a4dac57b292926ce11294bc933b108c93f49878812421229ec4d50a7925ee01d9438928f00dc7b2403d807a26ca083c10725bd23ae031940881ff075c07f484d83ae21323fac7f511d51e263fa8788926310343ad43f3883e0fca495c03f28bd1436035850c924b132ca0c4505807a1412118c06f0461243e3238fde912b01a4495486f887a223a1c4c1db124907ee20b81fa86af1b441c4431786ae0c5a0fac6d303e921b620c947a907313a47f2482980fe3e223fbc05310d905c621e81708eb718dca6246f98c6e49dca6246f38cce19ea346c4a70f8e0b8233cc1fd29760352336c631022e10440f6461d84ce4e122fdc13d0f6e16b22e4c4212575156663982068a8f19740aa820689f710fc27d447989f218bc303416f82de11041c943f38f66201a1f6c419087a4a321d2c5b91f850e3639d845e8713012c16f8256869f00cc35a896b0dbe1ad49ca803312962524950932d28d2179c4f4433580621adc4b54317820652c210ac05d22a1080e95092d110dd07d602893b683c313a49e841c5807e1b0ca34415980de04040df81888227085c10f8ae681b3003496040bd86e2098a003c5270e79001604583f707da00140038113194202f466280d902b2330437881c50622151c9c68cd2838b) (q (ReplayFast.packedGroup 6 0x1f6a373c36b01ee1d7c9be932d051e24bc7218e3f11ba38b43738e32925f03dc3af937d265a0a3c14583e70c2e0fbc30793311a823b2c46e84551b7a39ec22590c10b6605646e58d69247624bc0508bbd15160794689492fa65a43042d98e9e92531db46fb48dd851e11ac14987fd0ff608dc37b935b0d5911de13c828f051603dc3bf875f07de0fd46ec8e010dc24b546b8892f12964a8423b83951c4a0dcc998889d04be018c7048d251c22237470284dd1252315c3aa8e1c91bb000402284ab25924f746a585851c420d7c0df937a88ef1d7c700892f12964a8496a8d71265a1ff430f83fb0c2e183c11b8e1111ba382423586fb0f3a371c34784e10da21b547028e0d1c3211dc71048dd9c024b546b8850d113a4304176836b0b664fac0ac8e1d1a961d542a088dd1c1a38142738b66925f08dc49740f7851e0a2c13c8293046e252407b8e151bb23804497cc1b1c4a3844370914f1c421ff49728e0527de24bc70c86f5118238743b58e0c98371b8438393ef0d6a3864702868f118238447069431093b1dac70486f71c3903de472828f04f20a4c3bf8e371bde127473680f728623a5235cc7fd0ff608dc34786ad1ca21b542828eb081ef0a4c13c828b051e1dfc6f788e5093a39b4375806b1d6a03dc13088a511ea43042d98c1b0dea1ae260dc3f907de0c4c5ccce3707ce0fbc22a8db308962c7a35cc8c70ff61f6c1b58e951c6e11341d681b51b6503de1498eb504f237bc3fe82ed05e203dc756468f8ffa1fec11b84690dae1ab223bc6b90b1a142423b449d852609e46f7828f05161ff41fc861f07f6185c1f7860f0c3608dc23592831ca2127475a8dc70d5e1b4436a824f1d2a16a47548eb10b1a4f7423b80390a0614246818e83277e13841888d3505de309a24ec29304f20a2c14792831ca211842358def1c6e1ff43fd83ef07ea08dc3df86e906e60e5424e86ad0d5e1b4436a8ea91d621e1c3478ead26aa37bc1b986e900e6097c451892327f61f32347c2f10e2a1a3a24ecdef06e60fe41f786f706263ab41788c1b093a028460f8b991d2a16f40d78d8502b23582941c46b1bde38dc3fe83f90c3e1fec1fd861707de183c1fa82370dae13746e386ad1d6a0e5437b837306263ab41788c1aa5031db472c527f8eee37ca93bc6df0dc2378a937c7811bcd49b63b68e74a4d71e0474552679d32230473f52659cda394425a8ccca4c31ad43598e5ca4bb4f9c2b5871ca49b0b0c9944f8b85863e2a924c6d31ddd491e3968a52a4870504a258146a35b1cac3948b6ca2ef1ad4259939494bf039452f4f5f883e18fc7af515b8cce10f4109515182a631d41d18746914300cc35d94688d170dc41d588c70d161d7c344468b9192231c9af875f0d15173e2e790ba90a723aca6d8853114144e63af889ca1b701b405150cb805a0232863c0310119430637593528f472004342468b8f461a2c7f15085807e5132342c03f0b1a0d34342944ca0fb1d349024573a44215ca830cf2b20630674779500fa37a46bc2658f289e3718f475f4f199e4e12c47944f139e3612c478c4f119e2212c47894fefa23e1f6a7f5c66524b53f9e0da8f0a8c87190c2d44d19803234627f2c4131cf211627c0c63b201d257631d8f808d0b25743424fdf83d63e2648f86749f0316a47b2c6130cf5201e20c880684e7189c328924f04e619d2777c63b24953b463d58ec9a682081a760c9872682151a75dc32f082a4cea72dc62d0c4e2b8c72d93c9104e2b72759c6f127593abe1ea811e93d700c44f54c0b880a302a746c21d1d1937fe2118dfe841710bc1054985877a2612755c41726fd3a9e31d86f2936710244d940a980d602a2751c06b25d93a7e03a915a8df3103437c4d1d9e6613147a74a4d949a3fac80582f11fdd293668e8a4d22c1302e2068c0a9d37195432b865117fd3a5e36984929d23195432b8b029d1b10ac2a34e89888a0ff2742c07d09513a0637f86ac9cfb01342474a4f8a62293a729ce4f1e66394c7a74e7987d20f7c1b14e73803e004406a4e6f8a263e02082c1050281398e326880c9cbf104c9ab4e5b8c5618b45744c0b8822302a089c66b022504be2be812e9caf13348f04e4f9c9e479c25a92009ca712cc79e4e4f898213348ec4ceb99d64dda725c64d251e02ac33c4e498d92511a722c62b0c4e31aa55cc71d06c5044e0898ab9044a2b4a089c11304362ada718cb03043e2b424d0c4331845266e7688f4d0a263cc209cc3c9027248e219cc2371c610c7e4d0831f133504be19c812e948f1a445234e35801e0034076447d88fa472a718c239053938be8fc921909823d22715c6cf0915293e3678a4e910322041034e2780ce02f2711c17f044f2b741128ac2844352bc113822115a50bce17982ef2195347617982ef22ed293617c91a0908b3e3c164912c8e5b005c526440f8e5a103c42248d19a524d0450248ad803200340a342f58866075417a420b8cba057410547a98f523472322c64511591d6e05d872b0eb50bd692288bf11a2081417a837c85f71d3c33181d5066610c43f9832110be0aac4be88831162204c103837b05f5387e20b91ac936b191c4da4aa780662a9a639c06d18e6028a70dc0750309385e36a87bc9c271b4412b45338fee095c36885329c1f380c65e4bd9849a2f62705c0c9026207da672c00f19c9381e007800d01dd) (ReplayFast.packedGroup 6 0x1ba4a06819f114a4f0462a8e510066023c256926512ae0d0c4a88c230632095c7588691206624d24a8c00d009e35844a893e498ab0a346f7940d114a4f040cf8c230fee0d0c4ab4c23851a37bc02e82d51842340a603c4550056301c4748c230ec637ca611c8e9017a0174a0688a527821d8c6c4819f12ae0d0c61182eb1ca9308e47487f705aa341c610c02d0111307e6f38ddf1bc634dc6f94c078056115405e86dd11d2301c6f98d6d1bee1ac4610870712924cb444a8c1e9843130460fcc031bc5301e47486dd00ba4cc43af8949180e36346c493ef0982300c6bd48e98ffa1fe44744c0780ba4cc445293c1033e02440cf805d266222949e082eb09aa13045cc4c038ffa53ea5ccce691c9a3a7437b868e817b0a3407b8ccd196632ac05e8a9319aa1bdc661892d097a3322549c7fd0ff21d8c66888e985ae33ca05ed3cf0ebe252407b87fd0ff608dc3478cbf22ee330c23586ad0da233443b1875719a900ae22a828d01ee00ac05e8ccd196632ac66e86e125aa1bec3af868f129232fc9888cc8817b11ac3fe861f07f6185c3078237017a37bc6b68dfd00b6067c37d8dc70d1e1b546ef8df905d637ac4748842817b02f437d8eb51b264b540cf88a52782024426a8ea485d71334a5340bd80ba11ac3fe87fb046e1a3c35686af0daa0bac54986e100ba02f43838d771b1e3604474894a95270bac6c28e511d62067c019808f14df210c74a88e9a5422492175c2eb1ca217862658e9485d713542668e4c8057115414683f507de0e4c07b802b0d1e11dc1758a6f0bc233346599415197d178653788e90bc129be3fd8d851b2635ec6bb92770fb616cc24d93e922ed23a61b8819f11d2249c96a8e6c91d31fec45188a5274e4f049e9808f0b6600cc3ed8e608bc337bc6b68de31bbe067c224c6b5089100ae07b8455051a1b640158def196635b46f184c111d2178442048e9833e130404845e1a65a4f546f5402b81ee1154146802b0dea3ad466e8d931cf6130496a819f28ad00ae07b82eb08aa0a341fa83ef072600ac1b888e880571b64a32875f1292228c9738691051a03dc3fe87f9152623a42f082ed06521cfc0158a6f199a33543b18cd080571b6407b802b199a4fbc668402b8d221b640cf896d00560eaa549ce6d0ed239d22f0c6d928ca228c973828d01ee17844744a6f81ee067c26083ab24ca0d0c3fb402b868600ac12b48e99b0a1da46c645e18ff223a425689550bc21d4474e48e98ff223a45378cd51d5a067c26083ad18aa206462b4a6f8ff21d3c62e8769104633340cf83ac91d31fe42f0cc21102a308a22ac0f7054a1c2c11b83f507de0e4c07b82a50d9611543fe87fb0d1e178435648719bb635cc716892d1c85178623584770e26185c30d846b0bc20fd41f7839314de2a4c54d87c51c8637f41b88d9288ef11dc6648e69096a393223bc477197e12fc72344778962132c66144558ffa1fec30b86ef0fb623a435640f784f20a2c14780f7095a11dc22a8b9910e20fd41f783930ff6185c30d85d90fb61bd4601926d1c11300e25e8c069733115423b80f7051e0a2c13c8293183e49dc2568b99180639a49f38e2d1bc635ec73d85bd27ca35542d387e8983f115407b84ad0c2e186c2ed8fe08443088457f8b5904322b9a2efc7691c3911562ef80f7095a11543ce846b08ee0a3c14582930ffa1fec11b87e90daa1ab437b8c1f0992301a60fd2811c09177e22a847705161a3c37b85df180f38443b68e9c8bbf0fe414584550d1e1bdc07b84ad008a1b5c2ef828f0f3a11dc14983e7099e307c460800905ce301a60fce0d18331db47454c07a5f6095a22ac28b04f20a3c07b847708aa2e6434786170c3623763ea85d688ab23741fa83ef072a12b41fc83e717321b5c6018e2d1c12378c73d8e6906e6133c73288c1001211546d48e7105ce33dc22582c5180d300e25e84b91c221ddc93348dd97321a3c46e8e09097a38425cccb99096612f47264b999cd2132472348dd895a01141fc83e70c1e186c34886f511ba39a426484cf0fae391c732815927ce230400485ad05ce1edc12b48dd87f20fbc18984ad07ce12cc25e84b91bd638cc73f8e9d1c9a0bc4460800924ce11546d782e719fe112c1628c028dcf1dfc702447781ee0a3c145827905260fe41f78e371bde385423b8e6d0dce0dcc75a88dd0dea0c4c75682f117323852373c6e71c6d23763478e5109623a52373cdef1cda227445192e71c2a36cc22583ad036a3a5223bc28b0526385413c8def01ee12b414784770dce0bc41778ead0b4a34d2373cdef1c6e36141b883f507de0e4c25683f911ba169418986e691bb37bc71b8d8506e20fd41f7839307f20c44373ce151c6e0f9c1f786e688ef11dc14982791bde0a3c71b80f7095a1e7475a837307ea0fbc1ca828b1c2a0fe41f388dd06261b9e22a8db30896306223bc28b0526385413c8def05e2237475640f7852611dc07b8d131cd903de23b829301ee1d7c1478e3704f237bc1458e15183e3614996806b0dd6143444e90c126fa23ac176836b0dce16cc9f58eac9a270a4c13c828b051e11dc70a846b01ee1d7c71b8def183e36143fe861f07f6185c307823711ba3ab437282f104be344c1b98dc71d69344e7568e150da2309e3b38ea891bb4a6c46e4c1f8ffa019c7f1837126fa1b6412e8c1ba6aa3ab2497c6fb0baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1156000826301ee08dc666828d0d961c2c34781d70ffa1fec3568477196e09461f383ef0e26076622b8a8e83af1ff43fd846b1a890006131802b01ee1c0c152854503ae32cc65f86b503b2330c128800100c6328c94d8cdd06e6115406f84ad1526169466a445581ee337435a86e10ff61fe44a589492542258422a85b30f9a33243c384c909563364a348ca70daa297222ac07d01ee21c4956425181ee076466186e10ff609444a4875f2662519466e836b125d094607b92e51991076607b91770d6a12cc035895919ba11843708235191e052c3f7894b1292253c950875f265a0984a32849b05da0dac1b685b30cb24fac66a854d0a921d4c651894300ea4de49f08579193e029401c883528d24cbc317847911ce03fc28287f483af151407b8703054a098c015814b0fde094423186df00be130422a80330d6a0d3c8bb896b129625244a781b125421d7c99692e9265e126c317857509f219640eb88e710761714a068d9883af075c0ec8c95046a20d222ac4c10dbe20cc260894f278236940d8809084a3151407b8703054a098c015823704a2377c02e8455281a1d7c4a4893509aa393249ac6e110674fbc4748e5488ab391c3fd8e611066175437d879d0d5e1f6c256928884a3098c01586b5099a09444ed84552542252c38380df24ee4a6c6fe445584c6094426686b508aa4f044a780df126911561318251099a11545238df90a0a351a523c05d18060baa22ac6b50066133497485850056098c12889db046e013c080893500ba1154175818f036205141298da90ffa187c1fd86170c1e11ac6e38ea493b7133435a86dd0e0e252c4a492a10ebe503449acdf9124a37aa128c4cd0d6a00cc3fe87fb0ff21b544ed86dd0e0e252c4a4894f25421d7c9e092e9265e50342c285030f7a0944125835f0e8a351c6f981ab126a023c676805926ee34824edc6d5099a1ad43fe861f0ff60fec30b860f0ff208dc523846b0d5a371c36c87071296253c95093c125d2276c52ec58506be1ef2523c4cd0d6a00cc6f180df129e4f0422a8e6893b737f46b4805d03560baa419c7fd0c3e0fec30b860f1cc2391c2358dc68e1b06c46d2454584c603dc38182a50a8a1c34523802b13b6040452e883316be1ac435988e91d792d7e01684c101be25ac4a7818f036e4f04751949b00ea34c2523c9db0b4e2d7a419c26301ee1c0c152870d148e20cc0db81b11b5d291e34787f90d621acc6878ebd05aa14c4523483384c603dc38182a50a8a1c344ed8a5d098220cc06f4a5d8d1e37ac52e802d19da0b543fb94b71bf224fc4a4932d10fa37f437a8df70a9a15046908de70a5233aa52ecdeb036e29744b582d70d6652dc6fc49db93b6351c01788e914b9276e60184c10d1e1b644ed8c07098200bc6ae8d59286235a437a85411acd276e60184c10d1e1b640298c1f005e276c6ae82d50a5250c49bb8d691a2e1bd42a68d66983f1304603c96b12da1ac43a882ed0eba23a475c4b5f8982017c24a868f0db21b5c029870301ee1fec3fc849327ce1ef427a834304960d7c294852713b629745af8c03836e06ac6ae4b5f811e25b442382ed25ce1246248833094bb37ac6f981b70d6225aa4edc02d005e338a386c54501ee1c0c1528263196603dc3478cc9097a50c466e86f50e1925460298b5e8a8b1a3c07b8703054a151466188718dee1c365498cd48a8b098c07b8703054a1a3c23888e90a8a378c738805d0d621d8c73a86f50e1a39ea2a2c68f0dae11a43fe861f07f6185c30782371b8e1bdc2a28ecb0ec601822a2c68f0dee11c42a28eb91bee1ac402e870d92b213545cc45458dae11c43b1876b183e3a1ca06948b114a341c9e0802d1d32115626a89f084c703dc1318e290d1e115471686f10dee0a942a28e3688ab098c714868f08aa1c2c71b445584c638a434780f71976376c02e870309820a9436c88e91c761d8c71f93ef129208b63af822c84c703dc13182a51c6e23a43b98e3a84c703dc65d82631c5a12d46ed83f907de08dc14686cb1c02115438686ed062638fc17887158e9a30aa22ace011bb61ff41fc87fb07de1ab465483131c7e0bc43a68a5c84c71ff43fd823708d6098c71b86cb1a89098e6ed8237005603dc65d805d04c6390c2358703054a115437b85459c7e1d8c4748e3a88ab1ad437480f71976118402e82350ffa1fec11b86ad0da21b5471d8e410a8a1e1c4a5894912861d7c38a826126aa38fa131c46b0ffa187c3fd83fb0c2e183c3ce85d50df6371c25687db0d5e1c441b582631c6d00ae07b8455051a00ac65d8ddb1c6e35cc02e86e110e2390c4a889db1c5245744a793c105d6068471949db81ee32ec1468e3712a21b843fe861f07f6185c307823708d21b5c6e38e2d13b6252499693d51c65276e30b823708d2183c3fe861f07f61b5c6e38e2d01ee32ec1468e3712a21b846018e4113b60b5c9f78e3a980724fc71949db8c2e08dc234860f0ffa187c1fd86d71b8e38b4a5b8d4f005e01547194951899a13047148e2d0df61a3a438c0f7005632ec6ed805d1ae611541468e37279e22943af93c1129221c44a884d51c6525464ed8e41296e353c017948890e31154146802b1c6e03dc65d82d71c7621c426089511c5921c63df887112a3300c3b18e3e926b00b435894ca817b144c997402b88aa0a3407b802b017a301c6f78d8500ba) (ReplayFast.packedGroup 6 0x2b02125c6d50ff61fe43de858522ee4a4c127421186be0d5a07ec0091cba1b5400082751c0a1fec3bb8e550eda3964015cca911dd002626086df000209dc004914f129e4f04048870d1c510026260805f006652448a5400181ee0004144802b0012376465980fd1bbe08446f1834f1bd508b60279496842337ac23587fd0c3e0fec30b860f046e08446fe8dc70da249fa108c4cd0d6a00cc3fd87f90dba4e0c255894b1a8e4a841ac824f27ba161470b8df881fb002400082891bb200ac07e8de30d1e1bdc49440fd801200041448dd9005649bc004800100560a2407b8cb31bd6130434786d907f2185c1f780fd005a00bc6768d470a5207d46fc893f12924cb44f4887d27aa16cc6fe8d6d0dea0e1c0e08313248e061a07ec009000200ac1448dd901ee32cc6f5868f13c237f437a89288013002407b8001051232dc3bf802a801300ac00082890422227c95080fd04c600ac07e9261005608443af8949293e002207ec02b00121304108875f129222949e08001051203f4116914b1c4108b600082890056084445293c10ebe252400484c101fa01748658777045a24fc687824b06ae3af2116c02b272a1acc750400984221d7c4a488a52782227c950802b00020a2400482d5045a1a3a004c00905ab098c16a8e051c22249471042d5a4c2037c26a84cd0eda2e62131c7fb0ff20d6c36a87bd0b0a1b9c127c6b5099a4ba2004c557001203f41314009801203f63bf824e80131b8416a800901fa136470442d5982a333a07ec00909b21ddc73840098dae0fe41f3860f0c364f9c00485ad05ce03f2116c22d0f021272116ce0d1cca1bdc60c421180ba00ac00082890422135426684c10459098e35886b31d7a3a3c69b8e76845b38449be8b98842300ac000828904221dfc370805d1c0a00cc35a822d1c421c1c35a894b129e4a849e092e90a0a0bac2c28d4b031e013c1ac8145020235c40cc8d9c845b1ad43fd87f906b61b543de858528d24a4c06f42118056000414882890d1e084411686f70bbd08b6116868f042a0bb4704914b1c421f7c6d5424f8dae1fec3fc835b0f7a169c6a5853d1c2108b64a793c1012238440d98d9c84230174015937d042208b4935424b8dae1ff43fc835b04963af468785310e8908b6127802a842300ac370915300ba4df41088949129e4f04865822d049f4ee410a422da65a1b5c69e8d0b291602ac74e8e7527c24f5403a8d8c842301749be868f0dae11a4015800105221ff430f83fb0c2e183c11b82110dea371c73a8e9d127e1f7c76342118eee01749be868f045a1bdc108422d8d1e1c0469b8eb884231a3c10a82ed1b5503f61ac87f6805700041488def01ee333414483cb01fa3614108822d1ca21fdc01584571cd908b62f08ccc84230f2c14880f7199a01741448e150ffa1fec11b82111ca200cc046884310824a843af937d1d5a08b4736846b0dee1ab435786d525d23ac42c68e94845b015474a42119c2a1a3c3fb802b1cda24b41168eb481fb00041df83cb07aa0a446f780f7199a0a2470a80fd1ca200cc12785e1075211ac07b8ccd00ba1ff43fd823710862104950875f26fa3ab437b86ad0d721abc12a8d6125d20404108424f999a39446f78e6d24ca093c375803300ba0ea4420875f265a098486082ed0b664fac128ceb510fa3a52127cdef00ba38541fc83ef06263ab49be854d114a34d49e0807521964de468140fd9c2a1a3c3fb80fd045b1bd43b78eac81fb37bc0158e6d0d1e3ad438080fd1a0600b44f08e9481fb00ac736868f0db21b5c029846900ba08dc07e80090a523a54256871d0b0a21940d98db281fb017474184bb0a8634d403a80ab005204046b0802f011a08b4420402b8d1e385437b8ead0056340c16f8c2680571a3c37b8ead1c2a0fe41f380b705ce34dc3b88e82800303dc1f783f50056098c000845504a20a946f780fd072a3ad42bc8e6d049e014c16a86cb0baa358216aceb5281a22949e0805d05aa340c0168e95036e0222127c46b01fa3ad41b987fd0c3e1fec30782371ca21d4c12782d705aa0ca43568ea90a76340c37b8513183a3ab43a78c588ea700cc75a940d114a4f0402e86cb1ac206ac2f0808e8d9752dc3f445d5835624cc4ab8eb106860c622bcc263000209446f78455005603dc15280fd1d6a503445293c100ba12542bc8e5124ca00cc2ea457984a2000422a802b04c603dc1528def01fa125434787010af20ca43ae45799d6a1fdc1a1857912ad03f63fa80fd1ca21a3c37a87651d5915260e78e9e81fb152407b847100661f343658e9513e2210c95088331d521aec3a980fd296e3582419c7fd0ff20b5c3a294b70a064da46b046cb81ee11c43e686ca8feb23a475447cd895a1e7493246cb9d6200cc36589251d291b2e02e86ca8ea700cc02e82d51a06144c99786cb91da212c2eac08f0af306c46d9454980ba03dc3fd86910da21b5412a86d704a63aa47588e51006615e473692650dd61524a32836b0fb616cc74a81b7058d15e67288eb100ba1ff43fd879d0baa12b43ed836b0a92519412e86e518351526019889f114a4a849e085051142023c6b08585031e4dea2a2ce6d011a115e25f8e9484a31c2c11b86cb03ae0a3422a826301ee1ff43fd868f0d5a115c23b82511c11115e22b84b50ff21c4c54b88151535115e70283e707de1c4c22b8477151d)) (q (ReplayFast.packedGroup 6 0x480414c8783231d1b2e23580f70d96480414c918f0ede32a490246cb88d60074011877f231e1b2c9fc876924091b2e00a84ad003a03dc235877f231e028c14a91bd08d24764365913f0d8600fc34b86a900461b4436e889f25a2168c124944d140e0adc1a1920720961b9e68680d5026a14b49c087bc8dbb063c23586cb227e03dc96a90a5037e43fc82586d5889e0592368c46b1ffa018c37086cb227e1a9434f86d1113e098417682f90eb24812368c46b1f3a11a48ec86c3007e1a9434b8027002a4a8496885a30492091c50382b70686480c825873f0e824a3c28181470b0a11fa365c46b01ee0a4c900828b0efe463a35cd199095e4622358c2c11f551abe35791e109664862357c4b9095e479a342c7c91145178672784bf09aa132c8ed45df896212f479a44ab8f6211a42378dec81ef03dc25684ab0ae21782255c4ad01ee15c4255425f8ce22a0a07bc5df08d203dc12f84bf09623c0c3428f1f08a226aa342c5df01ee097c25884bf08d212f479a8f03052e3c9c22789aa8bbf03dc12f84b1097e11a425684ab1e060f4422e8f27065e06d43528697004e00544c681cf0bbe488439f852d1ebe4a3c9e481468bbf11a479b886d0c3d11de2648f3e84bf03dc234846b08ee177c12f8f2108d61a9434f87570ede3d0a12fc46b09563c142348f2f09923cfc3578281051a3c4c788846b1e0a0a5c79481b508d23cbc33586a50d2e009c00a825f1e821ac476c86b90e7e1d043ff8f5f0a0614b43428ecf251e3d1442a87b1028e3b9235cc32f13551ac62358cc1003a008c358832901e11ac63528697003a11b423780230e7e18fc311866701dd097e234846b1e5e007401187a31e8a1f747a386e906e60eb4463875f04be4cc4176806301e23b62357c46b08d23cbc2648f3f089e114478c82971e41177e07b846908d6135426590ef23b606cc2ef844f08a2403c14b91848bbf177c4d5846908d6477443683d108ba0cbc30fc9d10e52267a2efc6a50d2e009c00e898d13560f540e6923f0e7e0fb431f94771d7e063207ec52d05b2035207bc46908d611dc2ef861f01ee03f2347c63f0e7903f6352869f08d61d5c902874d13ad03de23486a50d2e12d407e863d0c7e1cf407b91e881fb12d423486a50d3e11b423786230cca1d5c8f5849701f9187e2358f3d0bc212b424b86a50d3e15b431e8ebf15661d5c3a68f528c37186c24b89c48c37507433289bf24e211cc31e89b88bc311ac23485e11e663cf42578f488bc311ac23485e10976131c8ec45e188d611a48f084b523f1177e235846929d2331a2eac541224115e692b944c895712ac23584690af116362668ca08af315e479784b71e6115e626184b11e7512ae26584aa8a8b0cdc20d93068a63110c10945058a1e43da255c46b08d2134425f91d6800707940d38002893b46942df908a88af1a44a7243fb80b2134c046405b80b60fea22ac75f265a44dca32444980be00c445c43fb8062067c04741c38386314a1fac34b0076092450386bd23b6230490443ef8a16296205ec6bb01790b5616a910f220e12e487f43a9875241b42de9104875316ec2dc907886eb0dd480e858d20550dd62c8858f21f10d6e2a18fdc869f1af492642d585aa442425e90fc85ab133c25b910084df3f5c2a1910684c71c5c6b1873c84ab18fc6a6425389ba3f82128c1b712ad092e02e940e83b349a49ee40bd807202f20acc36b0b660562089c05f005e06ac04740fd8e9a2aca07bc9d10e4e26e2004c1131b622b32003ce23159a2d641118ae68003000400484ad27b60024003800104f603dc6618e6d09aa39a2004c00104f6001c07e8e6d04ea3824004926c81fb08dc00081d90da21bfc13a827b01fa385470c87fd0ec61d5c70e40fd846e00040ec86d10dfe1ff4137800104f609dc07e823703b21b4436a824b04a21bfc12a825304c600cc7588d8500b629bc04642638ffa183c30d85a904c609be3bb876d0eae3ae2131c0331c6e3ac474a826306ea4f72131c18f26f6300a128c24b000e000413a827b046e391c7288e0503b21b443bb8e548497001c000827504f61ff43fd823708d21b5c9a581d91cea39b43b68e0883b31ff43fd846b1d0103f6003800104ea09ec07b87fd0ff608dc6668cb7198611ac37f80fd0d59001e07b8007000209ec6668275196e1ff43b6892119a903f6368877719a1001e000827b000e115c000827b000e09dc71b80fd11ee212c1318e9481fb001c000827b01fa1a3c37e825081fb125402f8007000209ec728803301fa21049968843254209d413b8e151c6e03dc3fe87fb07ce0fbc11b8e9509e6249443e8eb11d6a1b5437e81d90d5903f6000827b0a8900263fe8920800f000413a87fd0ff61b7c260800908d21b5c9a580fd0ffa1fe49f7824b04de1db474580071d7109be3fe87f91c32001c706424b8f021dac70e40fd81fa0004004868f0dfa09bc13684c10dbe252499689e90b66253c9e0824b04c706dc048424b849602440c781890202300a125cd81112a3a9207ec00100121ff43fd86d708d24d2c13b82751c021db471f40098982017c0008277001238a48bb80332921002600484c10dbe1fbc07e8033069e092c64d84490356098a125c6b50066092c1af896b069e00cc26086df0fde06ac6488263a2ee252c4a492a1265a093c71e89e90c5e15d42cc84f90cb2) (q (ReplayFast.packedGroup 6 0xec4a22469f886e151a083c10707f9001600289cb1036275a2c7c3f90b1d1a5e5288e8c8d1f47248d884b32375002e2f8800a8cdf142c2848f828c3f1cf42fc461ba1e239bc885458f80020b8a2b9c40d0eb514d639587b88a5706ac80c44698c5a11a2255c4251be112762608f30837b32c408b81bc88df240449e446d88464a8a234c22508d111ae08c915088d319d448f89b288a3099c20fc3bf053d0fd669489150b310f962ae935886cb0dd4811401d882600720ffc42503fd008e209802285d31ecc20f8364848b10f4a254023866e0ec41b2401d887a50ca005c225022e3f7a002c0050cfe0914255863f0d4a1a5c00e83e500164a8c3a0832f08d10076002867f048a008c00e84ab093a03bc31f87f90d4a1a7c236846f0c461d5c4eb866508a227144eb874d093a26641fa86a50d2e11ac43682550e821f7417489a301ca400480585b92021127631f87f908da11bc24e40158de60b2a005c01d002a4d8400542b9a07e46e415c91d289570fd400284ab0e262a6a255c3f5000a20543898a96893b077430d43f587ea11a64eb8451903a26aa1fac3f50c7e274440a89d687eb0f4434f86a90cf619944eb881513a210647f787ea848b15ac4d84165875241c207bc49d231d009e33285d8800b007400a84ad01ee028c1fa80f7000a0a64916400588a211a42358535048a001401384b1097a39441fa923f09561994938863f02ca187c8f844ab800a009c2588469097a03dc22883f5079e1174145913b0d5e1a7c35489c50bca16e42dd91f3213e06fc35c904706963fbc2098a6488a309142568570875f10f4a5941658d4a1a5c295868e81db464c89482c91f19009e013857301ee0a6422883ae804f114400280f7095a11ac00e801508d2009c8ed80a3031e03b414a828b04fe1abc89a916502ca41040df909b25aa0dc498640ed88d211ac013918508d211ac013877f23b5009e07b84ad003a0054051846b000a13240139141000a132422880f70d2e005413c828b0956095c4d5846b232245bc2098d5f27ee11ac00e802301da3ffc17789a2895711ac00284c9232245bc1fa84151abe12ac7ff82ef134610ec99b44ab803a29e21fac4511355009e22889ab08d6001426480f707aa46fc013916f04fe117212fc50308fd009e01f86c3000a114407b846b004e225c44c92e725a6097c23f85030da2091212fc18f0992163c1d6904d06e206fc8534027807e1b0c23580050992091407b86a5004e00540e883f5289a092415b904d241a0d0c12f8f9f048e482467c928f0956051a12fc2450d2e005435480230dcd0916002846b04be091425884c9098647ea12fc451000a03dc235866f0962130c14d829904be43f2337c6dd000a11a423591d721de19bc33f89ca8dbb001423484b701ee0a6c14c845121e2097e33f845d04bd15ce14d80f688a3001407b846b0ae60a5414d86dd096213248c8845122011b7623584690dba12f48c2845121dd1b768c5845121e91b2e33392d68d7311a423790be8ae7001407b846b0ae61abc14c86b922fe114487046b98d5e0a6423484b122fa114486f46af88d21abc25884bd23691abe2358469237e13248d74573889a113c2b986af08d61ae426491008d7311ac23490ee8d5f11a425884bd21e915ce23482990ae612c4867457388d64342122c46b08d209148ed84cf23ad091625e84b723c5001623486cb000a03dc357829b048a0a6435c844d05360a641d7c45d135509168d984af238d001636580f708d200142b98293050e0a6c37e82452366458c8e791330dba01ac448875f26fa1c32122c6fd0ef21bf422686cb075e01ac12280f70ae60014256801d002a1f74030933106e6228c97383ad031e028a1d7c6fd01ee15cc1438005075d091637e80f70ae60a1c0028245075f1de48ba42458dfa03dc2b98005048a227c1d7424585360a4c23492d10e9e1cfc3a286c105861b74122834d23651d3e3bc91568e8b47a484291ce875f1b2c37e806b26fa03dc2b9829b075e1c3665491d0875f1b2c37e806b26fa03dc2b98293000a12b400e801508d2113449380a3075e32a48ac43af831e1c341d788c925a21cfc360944d048a00fc16191e88e7f47b436e922a8e1b0d2c1a6905d037e42d237ec0f70ae60a6c1438293053200143659181225a45848cf806b0dfa22443af9331234a435422e844f0fba468c400834d150e0fcc53046fd88d203dc2b9829923120a4c896803f000a467c35d829b230212b434b801d002a1aa40e88a07048e513412482b7206a3e3c8d18343014634349c081350f791b7616181d08ae715cc36e8ca924491b762b980050eca488a30dc6670c4515ce36584b308d215cc65491ea8ae7001423486cb09661d8c8f44005895a00142968572800b1b74368852b0a061c8c00280f7095a0074236846908de008c38686230c3632a49128fad05320a4c14391a122b21bf480580ef0cce15c237ec0370582536c42b889926520744341885322cd186e23686d10a5611bc391800501ee1b7438686230dfa12b430d85708e1b1a9434b87f907ce0fe40008e950e7e0a64170461b8c2e186c36546fd81ee11a48f382990ede462236ec6cb096611a4654876923d51b462568572800b03dc23584690a6a0a6400246cb81ee11ac365916d04fe463c143877f24011b2e235846923b203dc36591f9098a) (ReplayFast.packedGroup 6 0x23c4a328159218126ae14d907904b244bc87643f78b1e4d141fb49a7a6ee1d0ca5d80d68ec71d8c89049a58eea01824d1d3d520f1267e35a8295051609fc87690c5219a389c03292e520f240b4101894a83d318543098c8d03d233f24ccc633023616624c7c7111a55181e31a84f90c0d26262b58cb492e310947314189802200340c442d180020b420f5c63303d507c631b81f08bbf12fc2ef458d898a16324b0c32114bd21f602e90ca87ef01749be4177878205da1d8c96110f908b621c83b08383070411643eb87d60fda138c4e127c5006e00d8270926b1fe4554442d880e10b20f9c03703e5237e21c8e1e87f310bc5db43f787f20fda3b0c7f91b210bce01b931726510bc61798c991fb60bc47e647478856365450240138026271c40d89d2894b1ecc25240139ebe004a355c0e50ea2157480246a78aea0fd2350c9351ef60b0c7be46998cae31d233cc14b0b8507fe32681fe8b5f1d540728b9e8b17086c694418b831606a40d981b51dc5062e0c58f2b034e3ba20c5c18b034a40e219cc3390b1606640d290188b170ce477481911df10ce60d481b3033a3b7a18fc1b10332424a15cc74d2051004e009823d939a20544e9423b8f8a0dfa012c7130fd1008632e81550e8d004e31f8013084a4e04012867f03fa14b4212863f004219e44ce922d134500960099387004a369a077c1d50cc2267a009c9a500260094077813f047a08ec4c789bb0236262410b90230bce18fc75f89c0847718fc3d885ad0476057a11ec63f05721bcc4ff423b847a08ea15cc025002603bc09f89a50c7e3afc33d89990cce277451b8a3b148204542f394d50e9a416a11ec6450f62149c2d7423b8d4e1a646b5864508461d02077c58b28ee269c15c89b1057210ac4d284010c7e1bcc19c858b078251dc355801b1d7e1a8433d92ad0c9e18643fc823b047a008487290e10b7616e4834820721da49141c788df07fa114c0778423063a530418f46ab8c7e3afc3b0458b8c7e3afc379858b07a61aac3b0ca7f103a2ac2355c63f1d7e1bcc2c583d30d421aac3ed80250036063415c92ad0ec225c44dc91170b7e41c24b8d0a521fe0574534821914111d8600d863f1d7e1a8495689b907510e4e840907b227d0ae631f86f30cd6269419c8ebf0cfe006c35092ad072628ec4ff818f0026009411b83df1ad64a8c51b814702361d841e081cb039e40dc8179039071e23042dc849705711d861ea858a86730e7c4d282390026009419c89ff07260f7c6b58a37028e046c4b88a2b0742289c21f81771476288c52086a70d42006c91c8a2f09521d8424b875520a125c631f84391d7e162a1c9d46b145620745204339873e26ac4df89a50c7e1fe43508239002608ec00d823d00423afc33d946b0c320ff407792ad08460ce4050858b072606fc4c789c1135a25c424b89bb0236407a2c5c6a10026006c01286ab031a1f6c0e58d51028d0ce635386a1047208ec19c858b066126fea3589b893570e7c009801b004a0f7c6b58147246a072c4d5818c9373269c4d8c219131d26ae1ef911f1347269c40e89d282ef05dc4b3499f89f251fa4ccc63f002600943d89387027e20324c6c63f0de525c631f86450f6216bc3f685ad0f5a057a4b5c56b0cfd25860ed87f9084a49f24acc34b262606bc9784947814231824a1ceed127b068c783493585920b1485e492f87be0e4a1bfc33306fd24b62ae9232925346b45878727162d041e2ef8f2e81a7005c00680d2816310f43338c9d22b621bc0ee87f9083221b495384590162041a39dc73b142924863f8863111a5223e221888e923f040491d48c9888623221e1c43b065a0f0a48ac4170c820de491d915b110221ba16ed24f05ba151a477c4970b8523a62d68a4b0b512326333888f000a084a3a3c21d08561d1c10348c798e63f0a1fac63302360fd22acc1550ab10b76488888485a30b4416e83fc813b027404b802882231ad402e811105d522e601984c700ba509a44ac2c5018122060558049000921f631f8667084a48ec1bc94bb111e084c055800490e3108c6cb8dff25461cc435641498dea4a8c38b814890cb0ab494583df05c5215603c92c290674c542cf87bc9063016461042cf8cca0b3a406d12b1299200632b88810ce91ff60268a4f09261b4c40647f589760242002c00517191ea600287a884e300141384179800a05e20b6c00502d91fbe0028d48871300141c447d3800a29d2159c00505650fde00283f68b9300142e447cf800a1f4a0bdc00502f51f3600292b2829300140a446ad800a1ab2014c00500511f262638cb88f731b8402e86b700621ee4a3287c9011e0e8c4b880de8f931adc9fe47b98dc21adc6e647a385b24dda3add2c10d3614023acc05d1062163a1dac3b525ed1d5e92f8b508ea7011c2464203820206fc02182028a97149c2a5474f836e354a3a2c9470f9e432a2c7c05d218d0f9e00083f907ce0b843e3858e84bf161412f473f8ea21d3461747158ea21c52386c04300de06fc05141eb822e07aa173c00505ce0b8c055925483e3104405d81f08dfb1bf48348f010326406a37ed3231dc6064477946e780224eca36ec6dd0dce3e8c2848f988dcf143c28991e08dbb486c7d5850b23d11ae62df90fe8d5f244447f42f381ba0bca352c4390d490ec61d892f68d53433489082f91fb90bce1798c988d4b)))) (q (q (ReplayFast.packedGroup 6 0xbc88d911704963c3c26a824321ba40b429e90c50f72257c4ac90cd0db60dac89083050ba114f6017911b222e092c78784e3220a135412190dd205a09d486686e10a7a4f044a793ef00c234dc2a4c77d2219138e816911704963c3c017911b09aa090c86e86df09c643b4089895f108243143af8275219a143417687510eba4482271c02f223640b488b824b1e1e090c86e84e30a830a2486244e3835a0cd2125d11704964314271824321ba00bc88d902d04fe0a54866941b21d913c69ed90cc89c700bc88d84bd099e441488688c104e21d8c030424b84860a2c86e4243805e00d63bf911a805f40b41258fdd0486437401a910503c23c3c0179473219a02a486292dd00fa41e4243829121d900d612190dd04963f7481684f1221a213c2728f85006a144441c84a71e1e431427191168a231444866884f1f0a029c281852700c2225442b889904f6091c8624511909e3e1427286eb0152431466784a700c2140c162885289e3092c1ad424384860a647874243a22e092c7ee902d010600bc0d68297051a0a0487681cf218a0d2c044910d09a2150c88284db158902268668fdd00b2213c7c2808910862104968875f0486092412382b70d0601841308a0f0d510fde2a69120849740b4125807500da01e403b90791e1e4414866802f07ed092e88b92dd04964412179c28d21b9092e12590c505263c3c13d90cd205a06b40178055058e12fc83c85b300ba023c42082910a91092e816824b219a0a0486e82f3221a213ca2a8f85220a445c27884e3858200ec0d6805f0e3e0224891884325a225ec3f190ec85e7445c816824b219a0bcc27184f1850e3c3a271c08309a206b45628285039d0bce816828121ba13a426d8f0f220a06b43fa854110864484968830f050a48e48768abd064225ea125c0a921ba0a64787824b220a136c78a9455221a0a5c876851105e5092e05490dd05323c3c01d82bf221a213c7c284e30496017404780f5108201849f0800f0f59138e0d69116892302a486e82991e1e00c403a807920f244141fbc055222d0afe05490dd02b2446c14c8f0f0a22056488d80a921ba0a64787829721da0bbc018805d011e210c42092d10ebe513489183f7205a520c26d910527c2143405582be87ef056488d80a921ba0a5c87682991e1e00c402e82ef011e211c973884325a20d2c4bd8249056e1a0c4b682ed09210bce05490dd05323c3c018805d05de023c420932d0b66430496e910485df06dc88b42bf85da15047c2912101ea4e44030415981ba02a46db8dbb02b23c3c269876b0eb1056637086b70152437403682bf220a12e40ac911701420a54876895512be41e481681011d45056602380a921ba028c14a90ed222e1b844aa895f02b10afe02380a921ba01b437086b709ba028c14a90ed222e133c4af8e2702b340b40df9078815302a488281591e1e0afc87d81e122361f1c0ac8f0f0152441415f90fb03c20bba15fc2bf05e6443215fc2bf1fba056478780a9220a1dc489085a509c623c2179c2bf1fba056478780a9220a5154177c27122361db489042bf82b23c3c01f80a9220a01cc15f910d0f02513c88d42bf82b23c3c15f8f8500c60bbc06e847101524414039831d04b213841388c7f22420c549be8b21113e4b441a781d100c20adc2968b2301ae11cc59289b51fc10afe03186c302b23c3c054910505820afc053889105e61d7c285937d221a09c4890415982b243ec22a85712236056487d86c300620174054910503e63e142788fdd28aa44341fb88b91bf644842818509056e514c030457182b243ec05491050eee1a843b6806105da2654890415980ba02a48828159223615c49be915322423f742d284d90f8f1e0488645718062227c3af92d1137252a41a784ad1f0a1f1c030415980620174054910509b605642b88fdd05de5264421884125a21d7c1a7826100c21a0c3e391271f0915c605491050b4a0fdc890451189a2445a0acd11709a2056488644f185de1b0c278834f03a2018415b85110d4215c488d46a180ba133410a875f137115c6a29912108aa0fda288c5030a5a22e488644f191324f04a4c84558996445a0acc0a9220a137c37886c9259a00342b893ad283a511a054c15901523c3c125c4bf222d02a60ac80a921f612c488b40a982b202a488684b7222d02a605486eb00d6230442780611f0a091c22a889082b302a418e823f04963c3c3c1910d09d6056487d88c1109e018417286a116190566054824b1e1e1e0c88684eb1356056414d90ec849702a4375806b006213c488685111f0a07cc12586bd07ee0bb40309391224113c601880a90dd601ac2a091210b1e1bb4421884125a21d7c1a7826109e20182288c0310152213c87d86c30a22210444888e529320d3c994892b1fba018415b8503134d1446375806b08ab1d7c9be826127724482054c06b22361adc22a85111e1e07cc0544511a23611543b68db71b761e0c88689b12952224444c87770ebe4cb4969806122a64304460865921f629640e285110a0e24b42ba824088ab115488d49b1a23602a422ac4bd222d02a67c286b70dd601ac6db8dbb13623c3c01889b90ebe38e410a8fdd05da02ac078807520f21154054808e937300c4420808c93631adc93c89ad8ebe45348a98fdc91e31e0488d415982b240b4032911682b31bac0358203113e) (q (ReplayFast.packedGroup 6 0x212c1684005805a433444e836d0a1a0bb4493805f218a4304002806127221d4489040058cb2017401590fb006608d46db8dbb0d76228499785750c5e13e400288e7108620ec4f885c481130bb401690cd051a4e4464b90dc800b13e432c9079046e00ac87d84611b6e36ec2ba84750c5e239c41d85c5007a40b4047804f105a029407080051fb9017e01690cd00ba00ac87d80331b6e36ec361805b154e40b402f884310824a84968875f265a24ac0e281d10492513431782b7068a0d24044910d011a5154882850d113a4304155836f0aea196427c8ba8811b448c36382b7005643ec4958503038a4cb43af802d219a1b0c11a84611b6e36ec7ee808d0126018405e82bd0e4a3e1468892cd220a1bac28690c112820bdc2ba88db0f11023e2bb80ff08f1023686691210d5250fa044c02b21f624ac281802d219a02a486e805d00661d143e48f8500c20124a2987a3224250b47ee405f805a433401590fb00b600cc168405b8056115487d402d805643ec1438f0f08aa0224816802b21f609ec86286c3050e3c3c019828521da0a0486e8239011e441402f81f31f0a016c42192a125a224ac1a781d1005a140c03082b7221a514c2ea405b805643ec019949900b60232016c02b21f609ec86286c3050243741438f0f011e441402f81f31f0a00cc1a781d100c20adc2969453134e00b2047c02b21f60a1c78780330502437413d90c5011e210c95092d112560d3c0e8850300c20adca29876f2241023e044902d005643ec1438f0f00660a14876828121ba09ec86282392932016c7ee907928aa220488683ef1f09022601590fb050e3c3c019828521da09ec86281ab140e22649e0815b1fba02248829455221a131c08e4089896a044a016c3f71fb900ae0158f0f005a446c044828721990226016911b00563c3c017c2990526437405490c4805b00bc862802b1e1e092c273910d005a44142a18fdd02b2433413f84e280ab4e54882402f849600ac787802f00aa448c2d381f5296e0d7c91e80a10285015612584ad005a441436f911700aa41e49ea88f5129e24fa02ac02b1e1e015413c90cc80ab00ac787824b005e04040df805522461acc03784ad005a3a8c88240558b4e226a016c02b1e1e078426e824b223500ae015911b011241e4016910500fa4b72016c02f0056446c02a90c5052243b46dc8051011241e413d90cd00ba08d40809117036e08dc0878db71b7a36ec23184bf011e3f7403a8881000a3e1405280b3005a0244417874f058e210c42085b30b6a21443af889d06d60dbc1b6818d109a08349c7871d0a0602fc060840d05560f72047c055218a00ac88d827b219a445c25f829121da06dc17994571c710226015911b222e0154862829121da022488280b904f64332044c02f0056446c02a90c50522020c0a581cd222e43b40db86c900a2136c96e94732882520ca238019219a448c2c2868b06861fdc91e813e80ab00ac88d911700aa441426d9473219a51bc83c81a1011212449654089805e00ac88d8055220a51cc86680a921ba136ca4191230062023c8868089052e0d34876408f805e00ac88d8055220a51cc86680a921ba017426d9483224600c488b84d1011e210c968944d052e43b202ac02b2236445c25f805f01ea00c402a90cd01be41e40d0808f10862104968932d27aa1b8c89081c11fba150c8868511050243720e0c281061e43749c8834f00c1037e02a90cd047200bc015911b222e03d4281803100a20404142807b21da00a44f580df014a210c891885129061394886835b04720a0444090dd28ea3e1202ac02f0056446c88b84bf00a20154886884f0f5a3e1403086bd0592112202ac03100aa445a07ac031005e00ac88d91170d920144a20848f220a139488680f5219a015602a90790a863f7403a82be81eb00bc015911b222e0144a20910503ea448c06f828521d9037e360803113d60d342e9402b805e092c25680df219a11ec88286df01ea07d489191170056431419a893f036e06844a490ed20f24cb403d838529f2256a07ac0f5221a037c866854109c503d612584ad005e14a429391171f0a018401590c501ea063c0d0830d20f100ae06f802b2199037e12584ad005e1b84177828910862104968932d01be12042a484d90a52149c88b91051f0a01849ea824720f2070486240df85124f044a7824b095a00bc0fa91230d66037a144c24b095a0a242c790c4861b040402884810a5214944b1930a8513092c256887d1f0a00bc177835906ae0184144877721b90bbe12584ad21da1ee4862830d095a0bbc048430d8dc2092c256802f10824f043af894f25aa453c83c9123020207d4a5b923d12a10b464f89116811b41e44408fdc8057150486e847b220a017c36f824b095a00bc6dc86d704ee43b43b691210ae23e140168777011a01849e0802b129e453c89194b70f1e0b44186875c8ae3445c88286df0106092c2568703005e06dc27a80910a524f040fa894f229e448a2a0c47b220a445c2b881b7066a09d4862447b84961364886847b0485138e3c090dc88f7092c26c910d0f02437457089a4849700bca4187030fc9090e3b59120805f090c86e84e321da1504017911b0486437427190ed0a9a445c1258f0f09aa40b435b86a108f64332350c24321ba138c2b8c27d21d91536370853d84fa4332271c4e3220a) (ReplayFast.packedGroup 6 0x196c21b829f06b50af60e987f304960844233846308ca4f244a6867f0c9e199c2ab82bd147a28c44ef8a3f0bda18e446989051232153c40785c0857b0e1410b82bc870b0e1431c89ce870b074c4cb87f30496119c2328663086e234c44189c30a8e262a1bfc2eb14fa092c1758a810cb6084453b846308ca3a9c5168437102a2a143d8874d0abe153c485883d111626041ad8cef1026279c53587bf07821f9a1b7c81515090db621b835b842e151a1acc7f30cb608f213ec27d14350d463b9910282c70dec0b142bd93fa20544fd424b8cca4b5c17582bd1512199478d82bd04962a8c50e835105ce2ad21a8c1d304222a642b2846108ce11943f887270822145447d8901283a235c4ba8aad0cc2335c521879b003a299a15ec66504960af40e988150cf618fc50d42bd8e9a197c3f9846308ca015448282bc847b119c231823c869b19949ec43498c7a1bca1a2d3ad25861a44006848e866b123c7c0430f861e17cc2f68aa4861f27d42f289f881eb108441580c32476032407a430d891a122c00685e8860b0154a5642fd891638ac369880485ef011c179c07301450bbe2328a7114b603942a88ebf15490bae40e89d485cf18fc33d421193aa08444c682d1902a273a164c6390c662aaa11ec0551232170a108c211132d08de31f867c84232754108867f0ad626da108c67f046e198c3ff846108ca155c164886d047a084439189050c5e23f428a42c9903a26a2144c65d03aa119c23285e712420a22163c46708c61f142e342bf9116081a15ec2150a9d0a7e442883b04710a2648c823884fb205450e4237939e19fc4b585570cc208dc3f881d504e3118423384650c6a235c47d92ce849f18f495b424b8c4a19ea121c46708ca236441e823d88c611942a7874d13a908e6233846302aa170a11bc815154508562ab867e8423273c9e489bc841b104c9a842038b3617f42ce41f38a3e500497a41d9930e31a41bf405588ca119c4694045808a01520a0c0491aea05020ebc32909f502f633380bd042507162938e2a83830e8c1998d1e83031094725417b8b7a16e48474179884207f20b6d08f213216e4849415b82b605b45c5811b174d05b608a81191789056e5dc8b9b022e31020a4c351029105663c393bc82932c1c124402f8d9a1c640334013802600ba016c013005904760098880813b004c04e41138026052207fc01310e103d600988c881e3004c48a40e180260b9a06fc01303ad030600987a8817b004c0bc40b9802605b2059c0130fdd02a60098388814b004c3e94091802624d2047c0130f9d0236009817a8113004c3e6407980261722033c0130d5900a6009802880cb019ca0b405f81ca016e15582fc80b310043a340558cde3dfa022c61b0cde1412009c013047900f60d1819f1e0d00ce40f8b82805f10643f7402d81d603a401481791bad00ae1528045053d0016002911b005643ec01684c9222d00b6016802f00560014279805a805f00bc86e802b21f600b47878033000a446c88b803d0db21b8436d854d219a4484876830500fe2b840db85d1255a09d40308181218a3adc7ee805905d6017c421403d805643ec002911b0d6a373488b8005223600ac87d802d1e1e00cc0ec9123005e437401e8fdd00f20154048818f036e06840d690ed20f240b4032835d04fa0404866821528ca0bb41b580f101e6256c007820d0b9605144f9939a80ab00ac87d80051f6a446a01ed117000a446c01590fb005a3c3c01981d922461ad401e824f0b0a4ff40168f0f000a446c01590fb00b2128c816949b05d63e140c781b70342012487687c320f100f6002911b005643ec35a9294806b39cc6d3402f800a00d2016c005223600ac87d8055219a445c972805b005a44342709105000a446c02a90cd0dc200bc86e802b21f6252401e89ad00723e12016c02f0059015601790dd00b6001488d80550dbe441427087c680ab00bc86e802b21f6001488d86b501121db43c09121221a09c402a803d805643ec002911b0d6a252c95094690b0a2524996805b09c2445c88281d9007a4f54891902d20f206fc101810111364312044c02b21f600fc13c90c480b702240479105005643ec02d8f0f0066001488d894f27820294046910c814b001488d802b21f6016c787803312964a84a118e3c811f00ac87d805b1e1e00cc00294cf223502361fd8fdd0b4a090a044c02b21f6001488d86b5272a1c1c882800522361b84278406580ba14f202dc0052236022488286df00b6433401590fb222e09e414190c521da01948bb902d12962524101932d13450226278805b800a446c02d90c505161dfc86e402f805643ec002802f2235017e96885a325421cac71e405b800a446c05490dd005643ec017c99f222d00b63c190dc800b0014787802d005e4332002c00521da016c14890c480b700b4866800521da02a414b90dc800b00b4866802b21f600cc02d8005114a4f041684005805a433401590fb0066001404688ec800b017c862802d219a017401590fb00660014882808f20f201f488b92cd124a443489180a50d061aec130808900c1029601590fb265e00f4284850b205a01841088f84811f0014882805f218a00b4866805d005643ec01983711fc61a2412e86e5265e0bb4890939100c21424886828d28aa43742438fdc800b00b4866802b21f600cc00288f7011b))) (q (ReplayFast.packedGroup 6 0x21822b2c42117b1115606184548aa30cf43b0454d80e635f22a4c81b16050f161e287a10f660fcc91682d71cf1150e40d8bf08a832074581453d903638c228bc81b10422e0a28ac81b10422eba019c515104a00ca28acb5d102e2d6a288c81b1781141640d8b5c89e3135c11284e390362b4226bc81b15d511be21e846e894719fc248d2970ad9121e1e99487024a193494f80131b7e031216cc64d253e0b64a33448384d60a8223dc019001a051223ac81b190d11be19792a6857b1c2415e44679f4a203c7d344658fbe1c02231c6451aa21cbc0474443884635aa1d8c4430761118631485ef08e619d4237851888ab032401444498f2204242c143fb8e6e1cc4033429f904e0a7a1fbc75112590fbe037818c875f1084705438987a621a21c2c7fb25f903d632080f4858f0b1ca234023804620d21bfc02310590dbe1db91d507c218721adc1af20150116022861a86b310bc0a9832b822e3b42187c32f11bd0c1627686fb14410b4631c8986853f206c63842139036208464541e790362ffa02fcb7d05a2017c4c6830e80bf084c182832f16260c3c20c81e715fa0754182831d053e51ac88f842908762d245be8b2700be1fcc1558b7904362b94099928f27022ce405b87231bd1017e18781e716fa1fcca35843b164e2bf421781d5060a0c747af8b390666217c458805e861f0c3c5bd41e795fa0754182829f1596087410b821f16ae2b945bc8383082e02dc5be87f3086e0c3c5bd899d162621b43918305063a3d7c88f8b3916920ccc20381e705560cb4593430f902a2df2182d36d04272d5c40e8b7c82cf110c447821302ce0292175c66106090a7e1878b7d102a2dec31f82eb08464a8c40e8b57053e2b941c182d985b24db214fcb7d102a2dec18782eb103a2d5c9e48b711ebe2ce46948875248a0cbc5be881516f60c3c40e8b57131a2bf43318de1245a0a7a175cb7d16260bac40e8b5685d72df440a8b7b061e3d7c59c898d15fa106488f8b4905f60baa187c2d116f90c163a880e50bfe221c49642eba7ae2c9a168c81b16f10b2632a855b09f217fc072875521550b1e0088582853f0a7c5a442bd893e13ca14fcc7515950a2615683290e7509f619583c71cbd09c624194b484971b4c24542438faa1f44033423d8122188c11cc719254508563a88433288508460b980c4819714a405840c5818a032c014411d8cd20ebc21e928f290e047410941c781122332058c4250c9a1ff40ff805103ea124c3678970804702c401189c88163206c4ea40238046275202acb610cf5008e13e80b108c2119c3f9823d0cb6090c0e98633053e24340e380550bca0d6411c85970b2a052c3e2810f02361e648ad8a290046289202ac65b0fe6015448c827d01620844518915b02960d6416385e714da45ec4f641c7847a196c3f980b1048618cc0e9805511060a7c43a827d0422080421b835b038e0b2c4f68a051a5229b44bb8a62838f090c21b823d0cb61fcc058863303a60154441835b053e243447c81e3042a09f4230846708c6179426b83590472165c041814b02ba1efc08782bd07a6071a121c99104fa03c44cb827d049618f47de810f048608f4058821108c2119c0ea829f121a165c2f289ae8497090c11e865b042a09f4058821104960b241388a8d1426179432080f105a228cc14489ee84e3090c11e865b04fa02c4108846108ce09c40ea82eb11f623fc48b8911060a19040788fbd1462043c2f28596860b09f4058821108ce118c5088a010bca19e48ad42eb842a118423292ce84e308f432d87f3042a09c2164c27d08c211945508a1b070603c405b8a3f0a2e075414f88fa849708f432d87f3042a09f405885850422118423384650c7e21b43918e2b0496179400a8a8d1b422e5a125c27d04aa1e6443687230cb602c4230846708c611942ca890d1226245c14f89010b86075428a814b22b628ca121c23d0cb6085423184650486243448182c8848708f4125865b042a118c2328243123a20f4164424b816218c431782110bca19fc54a8a11290a2a32121c0b10c62189411e865b04fa118423384630b821f14121841904aa1e64101810f1f7a447c50542439436507c539423d8fe609f4058824b05d6286411e82430c5e18c454e8aaf05df521433f4243849609f40788a3d03aa085412142eb8fe60854058846308ca074c319865f00aa241416442d184fa02c4230846708c63ef420b810f068e165c4868917053e17040ea87c514510af613e80b113b2279408d86a513c50a7e23384650fe6196c46b427d85d626a211cc46708c60c12058c9d501620bac11c8a7d141a0bac9c3836e847302c411c866701e2253450b4239853e02c411e821108ce118c11c8a3114722804487841703f6289488f89df145217b40ab8431047623142e14239842208e433f855704fa190420b81fb28a2447c15e8a9084fb02c450b93c904f90b263a6854e847319fc2ab829f016208f4108843708c611943a6854f102a08e44fa93c913f508e6485888b120e20ec11c85470bda0b2a14fc0b1049628645529387102a2aba11ec24b0cb6198c50c80f1147902c6058837f0cfe155c11e8211053e2a4451c82d10c7e51aca3b82bd88760bba14fd3c905a108f6333894d137902c61bf81d30fe6092c10882bd154a2a444fa830f0cb60a7c51c915b0162052c164823c853f) (q (ReplayFast.packedGroup 6 0xfda093c127026e00a214fcacd09e20a7c5688665102a0b9c567429f853e09f2233c815159d0b665c2815d170d0a7e563936f0832447c16c82550f4e2b4443686cd08ae1d0406b829f0fb61c5c2ae849108cd0b6616c87008acf15d407742038d5e080a2adc65928f90cfe21f8267077e023c19f45518c7616b229ec7371409137644584dc8a370f8c15885f68a0b381c86d423b8c6e1cac11d44f1958620745684475864a2aea237d1e32432132c7a54469a672160a1ebc2ad087e1542083ce530bc2041a1c0c70b05063292179cabd06462b0a14fcab701762aea13ecacf102a2b4211dc931017621ec48083e4844b08945d28823175d089640a881d174506ee1d181bb130d05263608148842739cc68881848017002c107c81b16dd07762b088008017209c005850482ff1584234400b82fe077421e82130ff210640058eab1b864e04a529487251e52ec36693770e82083c38d83fd07020c5a005c669042608949e485671036181c0054225842611bc0bf421382fe366c0bf811d042619442f5855b103620843018469003a31320f3c6b3126105fe08e851702fe193421294a50f32017c40d81e70a7a087c6b58b050ace08ea0f3ce310ace047428b805f294a1e6421281e71d3618a433a8939127649140b08cdb279209f4314854708664f5c112423b98da08ec61f427d97c237145fe4225985a371460b417f823a145c0f38e9b02fe159c314881b09e219d449d887705e6186c20c911f0a3505fe08e851703ce156c0bf41bb822a06ea0f3c5eb0be20a7c9e4847482ff3a6c31481e702fe14f49e4881b09e22ed45fe8675127224ec43b81610e1d05fe314821f02aa19d4400893912760f5c21b842f248a21dc1128c5102fe09f43924225884635ac6b78c6d19622f020f3ce9b053e08946b78675127249143a7869903cd1d3e40d8c5a8e8f104c88f417f843e200421b817e8e8b055c0aa8be28e77055c3e28bc28e7323145e147379112260c677417f89e219d4400817f085e2eea392cc751342151a390c7b70fd91c7e0ab815515e51c3e0e98575196207ac08b870e8e33159401681d68e1f165c1ec89928477046411d45078a0e165a0bfc93b10ee261c0bf8be0844b089410f8bb28e0f52ec9bd94868b3b209c9ba400b8c522bac5bb859d00151c06212864d251e52eca438d6b0e0104761fd811d27da145a35ec81b1631194e13382a28a872b4c05d8aec8a7b209c2a142f385e62f02235c21f0cae11aa28dc9391276491443b8c750ca513c6112821f176905fe49c893b248a21dc63a8987186904760bf84f10a36047428b451b8a7a146a278c4f10a3519a611284d68c0720845e7451b8d7a1b1a005c117001607ac301860110f621e448089110a3619a42cc46bd90362dbc40d85170d1205fc2f4811d0d7919a63918668859b24c405d82cc8d67156c7c4446b8be211aa334c799100d1956393872b17a9194e5dd89311811186e5eb89311769181e57580bb163117a65758573163114463a68bda89bb1fc4303418b83161952240c4210d651106204861a8837106c98e443187aa48e202dc32100b5083621c820c817b110405e433b8902262201ec19b007908a6218822885ef00cc40542c989ba0bda0ebc2ad03ad09ce3698832803737fc00d423b8bd609ca114c1570475089e31d880c83ff085c760417f8ac2209c114882703fe05fc11382c905d6319a179c9311819089e2a18827044e00ca11ccc6d102e31aa113c2f303fe089c114c81b1849089e288817f044e15cc40d8c0c844f108c9ba817f1ad6089c2f8881b18d9089e3a884231ad6194c3148675127224ec43b8227103617a2113c33b160a08e4305890309f2194c334854f092a23720bfc17f044e08a4179881f104a2eba0bfc17f044d1c0658286e39ce6051236dc82117dd089e11380328daf2f0440b8bbe844f089c179d28f084a19345828d6b0d1200d20ffc81b18cd013e2c782f28097095c027804b03fd163e020858e8223133408846cf965a03945814435886210d22ffcb2d0bfe2c0a21ac43516391af6363881b0d791b1e40d8b2c8d7b2c0c1758b6e8d1b1f5438042e3894e1a34171400b8c5a002a35dc6c51a5d1ace9b584548d5b15ec35986ad01451ace02380430b551ab6037807324b51a2e9da80d30d151aa629482e48d4319bc2ed468987f61a24350845c8d4b46648cd84c9230d1a861e883fa8d1735d40c14689865e0fea341c1cf03ea13ca33ec4ed09ea19e60238e968cdf51bc2eb407780ee01b41524655a73e3b8478081af1e0d164e34893b086cb0d9488a859321e5190e1e88da28c57414c7a481932151189612187ea8c370ccc08a8db48bfb13542648f3087f7209c28242e98f660ba468a930a84730fec1f94091847202422f7c62b0c5a2efa060c7d5018117a66368c3f1a522f022eac81b16ed174e0ef8a568b93011c02881c88b8f24dc5718ac9022a2cda2d3c7bd0fd113be27784f50e1e124a03ac075257105d6210923a82d705d40b585a68b8b0a8c38e84f28b4f115494745a38c9a1f5407f459d95a217c45bb417988aa05e22cdc72100cd163639c873300cd0b86156832905c11276a51858d093a475a2cac7090e1e019a2bfc57f0bb503062bd80c1048612143214565855a0ca42b2458f808607fa2c1c1450052030c0ff4577877e0a722b8c01f0b02) (ReplayFast.packedGroup 6 0x2d4c2ba862f0cfe155c0774203a24a3a220eec1dd17060bbc09141ef96322c0c596839d169d077610181ef03ba080a0bfd32702fd077699381dc841f002c5ac41ef83f603cc32c8c01186632140f78c88840731dc9b280f30cb22fc46128c6d18ce07be367875d03aa1d442ba862f09f20fdc69d824083bb07ec1a1812302ff1374910412380162e0208ec7d90245044619683b707e1036e2d8946480970c94588403381ca2b5a005c00b07f5004e0ea81dc8017004c28b803319d2002c00e852a8017145c00983c500260f0c28b8013078e002c08e81108067004c1e180130a2e336c26b821b006633a410786c7078a336c2f440138eb2002e1fd804b0a2e004c2ff800a8097036c2714013868605fc28b82b7009652943cc93c90832036c2ea84e30232002c00983d1056a4f5c385854908d6087c40d8b4f165a10e43eb826d08660e5c151851900de163c02f845f014505fe28b93c90832036c1a185d509ae396c2e384e3001617c44d9864910f2202448887990b3218040bf41778486190a06dc51706864f241f685490baa036c3388673043648b426b899d294a4e04a43928f009613743cc8723021e02dc24382cb041e11cc10140db8a2e4f242ea83ed1d220d0c06d922d270252ec947899d0e46384c05b84dd090e206c23040db8a2e4f242ea83ed1d220f4c26b81ef10d21af40bb820f01ae02ec33585610ade33ec06d41778a2e10641f681ef0876116c2a484d7279217542c58875248a0f4c009864910121e642c3805f0faa1fac14086f102ee17740a585731a1210bc5a741ef89ae07bc34486bc8bff0e3435e41ef8a2e0fb42a493c90baa162c43a92451d2207bc2ff8605041d07be28b84190c9220243cc801307da15249e481ef0b0e017c3ea86428c0b1fcc06d45ef8782023c3f5446188c22dba2f1c5af168911e60728b2a888b0cc4a818fce881b1c4c27941ef92c22c920f3c06f0309036e2068629017607bc43d890110fe074c0f380db08f10c5e222831683cf18b40f345878bc61a9a1cbc39707320f8413680b2826f04dc44387248a57002c5c845198c4e0b72101c2030a31106e302854e879314aca5040db8b0e036a093c01f0792049c20d4359842e0d622f5c3390d31024630a80908a4b18cc656433f8d2a0cfa1ebc1df07ad042e08587608017063c00541f38a4a07ca048c60d012115c60ef8570829300ec0a445e1813a494401445dfa50a095a22fc41900261cd422f872f0e12189226ec3d30832012c94794512702447c21d8a4f09b9174602881ce8b3b167442282c51f1516768ab86b1233d0d068b391e725aa4272159c341056515ce32b821b1d92162a2b4c3d30399151e1de86528a231d44288410d82d2043229ac799133114ae09a8647274216ac3da8e7c8a2b181c5b744dd81421c4c15185d109e50836856921d0b7647fa088cb050c2233a41f987b30ff21f9c3f6871108ae1d04351871b041a1f6a019c4dd00660d0c0888ec50b391376005874f00660d0c7628110806713741a18111078600ca26ec34302221ecc3d28ce9294a002c4138ba1172a14d45c44477a672386a1f2c72707c9041e72981070bc2177c23b43e989764802174cf551df216fc79e42d9a15216fc8fc4275987a09d43b3876d244509d69148777244909168f785bf213908e642e826483bb137439241118ee21b1c12281dd047214545c8876b27920fcc66d87b3078e104c3d0845d07d210e473c82e905ae0a3438e828b05b241cc13a8eed20ca044483544a58d2a1a443ed42cd881a0b3211cc7630a2d07b62958ef883bb1dc4363824503da1a0436d8433104e1b6c0aa85eb047217bc0ee42398db6243c3c441ed8b3a07b4252800a83db1dc436382450ae61a043c785eb0db610cc0aa8547110621dc41386db00161b5c2f78c0b03da2004658810f04721edc50188210ad2318a3c7c78f0d03209c340478f8db6243c41381550bd610cc3c4ce4503b91b6e41386da8ae71b1c66d8ce90016209c5c48ba10ae62e5216cc15d05b22e742b98b928ee3017c08ec2450ee21e242a4821b0a06047426b81330a2d11862308b668f131dc436386890a2e140c08e81330bd3206c2f44771841e33a428b476b99d214522b1cb2b27922c92230c56308c11d8e674800a8ec31e541a04245848a1d6640d8b3e8e730f8ca2442458e7209141fd474f806619243a747398eb2007458286490e711d6600e80328e9f2c14019473b87961fa239cc00b0b391cde020938a8d2f10ac34b472588664852387c1cf296e1fb237ac1691ab518c6205879b0c621bd42ba85e5267d1c063ba90e68d2f087434b46f58f361e5a33ac5fd0ce91b06008800d03191ace79690e9034a40ea2fec6b30bfa11ba359c4c3099e134479a46afa2223c2c0d690268d33408c80981a11dc11a1e7a58e2f097a3cea33acd1d1e9119a6028848e8ca301f40c2455b8ab62234677461b8dea019a301c189273504fe006813e8bef361c584455b8cb61cea18bc317278d0cf61f0892e821b0cf4094810c8aab196c11487c502ae1ce22a9c0e50d0d0c86190942a88c715ec47443fd87821cd4231439d81ca1d4410588b527250c2e1fe830b0739012e212864d2806012a278c4f90fe618dc0e9811b0aea156c4698875121a25f4482896f1026154c2aa850b0b72165a248c7f30aea2354677413781ca))))) (q (q (q (ReplayFast.packedGroup 6 0xaf408683331b3609b421781d526de096c20394670e460c843f98122864f0e8c199879b1ba10c5e40a821083571acc0d58f0b034e3baa0d5c1ab0362409a187c333022a0d4a17bc4eb0ad90bbe2748047288d0b6e88785bb22010b5632e81550655002e0058c30853f002c14f42bd80162d2a158c00b16d50a9600585f4853b002c5b9426d80162bfa12dc00b162909360058bc8837b002c573411d80162b32070c63b0cca4e942bd8eef0b560f9c28f827280ef10442058ad8808b01b452a40079afe0ca4070800704b60f8419481d704ce0efc3898077054a00ac050802d0239001e19480e1000e15b46bf824d043606f435d848f0016011433f8b6a849b35fc6cf80e11afe0ca412d80070ada075c2d2841505ca129c16a804518f2207462f41bd9afe0384194824d05ca099c29786c5077e00aa0b7c5e70379001e0708d7f0652096c20a80070e26488417b40078652099c20f800703ae35fc070832904b6105421083e10da205bc3ab856f049a0a72003c0e11afe0ca412d8421082a0f84156927303ae099c15b82ed06d609b41268007095a157c2d284a7093a0a3c9c2868f0562063c352844b075a232c45b83268563002c14f939b034e410c82a84b32091001e1f0816f000e1d5c14ec29d017b03a405e429d87c2099c14e83bf05490a7604c828f023b099c9c2843f023a4bba0b7c16f29860284165426d86521142070c0e10e320efc19481d704ce4d740368d430ada0c3c33f82f681c3075c194826701c20b6c2bb80ab1ac903861948d7f03ae099c15680ab01a635e49b18d6501c2093429786c50541096e1568d8b24f5090632c881312fe260441d883d0836170209bc661026d087e444866319a507ae10b81ea84371b1429741fb902a2fba0e4c81518dd060631f80fe82e319642ba85e511dd05ae27c82411259059e32089f682670ddc9618fe1115a0722098c3a90d720012065c4f5019613ca092c5292955025e33a85fd012e11bc26391e6812f134c72b407b8036017ca47807b0712006c02f923d02e201e6079807880f7006c02f948f0016006c02f807b0b46202a03dc00b0036017c405816b290e4a3c2ee812500f6115203cc75d0ade01e203dc64d094203fa03cc00b16522dac3558afe8037006c03c8d01001601e49318b59104601ec03c9263042101ee09980798036516403d81fb00f20bbc04b825a80f301ec03c821b012f208c40e8c4c80f307ec320801b26ca01e428d81670302488203cd36500f2488404b8130843701ec00d81fb186e096c61f87f307624d949478bdd18724e0433f80b70aea087a03dc01b28b207ec33f807b0417521409ac31716ba027640a8b5a80f707ec910807b026a10c203dc1fb013a488400d85b300f5059e910801b0b664d9403dc3d500f504c632080ff01620af2062c66702cd01ee21880a10e2604c409281cd00f60634052888e80f701ec03e85c4813b07ec96b8613018a04d404e8431079103160fd820b12d619fca428ddd247a4b5c30a83c1003610fc8bd86410b6626141339253018a00a4961913106f20ac405a810f07c23704118821b061209b42a38711288e14ec391829d062f20744118b82853b0a7440a8c6318d6125c2f2907c853b319463b863118d909b6146870e84370c4c2ef829c841707ec1e0801b2442086c1e082670142251c389870e8303006c2d9928f03023444105421b80f220ac1d780c300321782062c9850189082e1e0843f04ce0284389831b1fd217120fdc0f128b2006a078c123103a083a00dc01b04da498c58d821b102a09b418b922d063a4b5c3278417251a10e41c180b703f603c410d926300362f846258c350d9e15d40ae820b0026220c62488ab247a25146024317862e086c136926300362064598431784da006c9318b3e82ff498c177817e843709b4931801b167a2cfc9b2898d251e1fcc59b8af127020bbc33f80b70aea1c8c10d8b3484db006c0868cdb04870774108c00b16fd04360058b3a8037006c365810d03bb002c0ee41efa47a15b2086c10d0c821bcc00d410d8016006c5bf8b8107da20745ac409d826a44c41e0810c8037006c411809c818b494c062410d821a08440e5409d8036027440a8b02813b006c04e881516590276121801b086609b420b922d07a60c741a3809d102a07ba04ec417068e3b0c092838303f6197491e80c3056a48842ba809d039a052c18b80130bc50c5e0098b6e856b20545bb426d803620545ae42438016006c0eec8151701006e0ee801b103a2e0a00dc1dd00362074596421b8aae086a10fc5570e46086e31780ee842b002c594401b83ba20740ee821b16062074a43842506f21fe422381db0036529418b9380803710941bc80b708020c8c9c0872300362c649d788a9115e085200dd3810c9a01e4398801a8437002c0ee8aff0016086c5a5815d06660e84a4394a5021e1e643928d2306a9086e1918447251e4e046ea80f3149203943a88fed1fe23f3c3be83c12722113c8c141dd8486087c1778b2b03ba086c121821f05de105c1a38b010eaa11e45cf8b4c8487077410d821f0486105c5808b2b03aa0d1c5a6842d247e2c5a121c34302ff07ec0bf421f8436077420b800b16522bfc1a385af1695086e0ee821b247a540c19880f315ea1d7458f874d285d086e0ee820f16b62bd4947936527021c8c05b87f316aa) (ReplayFast.packedGroup 6 0x62631f800882b7000425393e70a3e339a0a5c497002904562178153075103b607681151f0e0b0c7d0411585820b148a1410783124c92078c4f507d2005203cc7870291016e1e48f910a123e4a010c1070029002e23980148013090c0048cdb01e20024a0f800a802b096c5b1801516c604544c6805b049a09b4010801d1d4e01e40ad8d290f5631ea08acb63049a09b408a814b0452106431f93c90286447c75f8460845304541148c45022a205462342298296016c136802105a22d920a5c115049a2e6c5d6824d04da008402d8d29174e093440a93c91755045608a8f5f16c504565b28815049a2eb408a826d0042016c5b2866d18f904563a38b63283a09b4010805b0296043c3d587bb168604546418c81040b1d3429e414b87422d8a08ac05b16c609341368021171e04545fb82d10f5619b45ef810f07422fca08acb630c7e101c02d826d004234a49e48bf280b72d8c02d8115029626341028bde82972d8c08a863f160a045402d8875248a09345cd8c471a121a7c0a58c42840b2d8c7af811584b2016c5998875248a081408a801d15ed081602f8229078e08145a1822d8fb2148c3f58281045908a602d8c47102a3112102c01d059621d202dc875248a081402d825900be045634f8b6680b72d8c126805b053e0d245c7405b85622d9c1548b631d4e081402f826d004204541a1824d028621bc06e8875117e22bc1148b4309fe447c20a82b9102a304402d8c2885732d8c437830905710ac65fc82a9840a21e44888875248a2d8c126826d004209544c693c90f320aa45c78bf50a4a2fca154cb6316ce2634684825922be2f9212cc24d158908161588b4316c609b4010834310f222f412682bd053e04541d184410f3209541028bf91d4e050c1e8901a840b2d8c43c88bd04da0084220879904aa509420483a3066621d445f9245107e074c0a9842f07f22c2417a837d07ba08143df8c2b04b20aa406e87e50fce10ec14b83108597491453d8bf8857b3c6c5b142b196c609b41a1824d07761f643f58ebf283a13fc31e829908150aae1dd87d90d421faa126c24d16c6005633f8b61002909361268b63245a0cb431e86f30e2a1d7407988591fb50a76197874284db2d8c33f825b283e09343258ebf1b360b2c5b38b4300be1f140028417247a0e0ca42852d23ee09b49eb871484db0b2c29e911d17a21ca45fb425ba93a2d42126d22116c5088e37c83db0599056e0878ec302b508861468fe4842b18fc98092a30f4e0f8c2cd42118a862be2107cb550d4e2cc20eecf671ec216ec7b541bd8ada10c20a5c14b02a60e745a14021849a06f45e5863f00421bcc5d84021849a06f45e5863f1d7e2f1c0e0820100420b2c5e6881d0e9a2ef429e9477168507063d88645044e25742a5867e80432e2c12681bd179618fc75f8bc71ebe2ee45e281c100422ef20e0c1bd179609347af8143171618fc75f915f131a11820dec8151799048e10e822315a504362479249091901e60f1815b0f563112025c04b16a9002e1908009801203c421e824308324fc2004c009001604341108df500f1043600582b104da0bac0788123042a05c421d92a7062d002e0de826d001207041108243024610dc3f981d319d248b4a35915f071a0474086831d08760af412d800b08120ccc15585528383048c004826d03ba0844674810d0382085440e820f22be0e3415e82fb04b5070617680f1023b05c4916400980120b5c15881dd023a06f410880f1083233a49e4915f021a0a7466f81c105790b5e0de826d001204740ee821101e218dc8af82bd02462c2444188771262261c12d810d078e1ecc1f9845d05ae3f921ecc63702c221dc65881170bce15d41ec850711a510b63209131247631fc03693888837360c220440b889e0a7a1f4c40b08360fa42168f3c88c3061c0ad82cb17ca404a227c14303150cd6227833488bf1b94a364451963e088c56b444f9f0201447774447835e4382219c433214a46f40cf8f3c886710cc84781a11e5110ce0d181b71de90ece1d985448863199411b442d883612e47a7441b88160fa426784b71e7d0fa626984d107d1102e3438e2f09aa12fc8fd4407960a2f7a200d1131e1a068483b43fba0ee444c0d190ea87ef0fdc0da819b21650fde8e8819d212d04be0fa8103025e2ae20afc60b02bd05ee0bd91c487e316e42dd90b8879346dc8e5850b1f290ce619c83c887db06dc83843c98bd60f240c981ad20e10f2678381971dd90b5610b82d4878b20744118c00876319942eb83af8c163afa1d6c60d24810e761dd87d91bc20e744b343a9822a085c76843a18f6e089a1cbc64100360e5a0a2c57b0b0205121cec2810fd5086e293821a86ab1f141204177929a050a010c5e70041046621b81fe80430e9c08c802082e30cb410a832d02e205dc4c68aee82ef0d541968b2a82e30d541968b2b02e20cbc0bb417f84aa3d7c3d8817f1b4d05de20c911f10da095436687410d46115c31f8ebf0fb6128a0b8c32d08320d5488f863f1d7e2cb458e856300be1d34677815d12fe20ec4b58171164102ce436872f04aa1b3420c817701650e5e75f805e87133dcc7ca81af1f550d5640a832d165907b61aa81ed036e06bc76f43559de6424c0d6901486a719545e9872917f50cae494886d05621cac12d432186422fac10a432183ba084494780b70c9a)) (q (ReplayFast.packedGroup 6 0x137626e91e908f2477226ec4b108c2480a26bc49d092e47a226ad48f00110f26942928715be169a121c46723e1016e1e4824300b5121634984850a01100e202840315a9134e78384731e09132e78484cb1e0d134684e819b236512d60d381a90322424a233c4a3089248221a8c1870e5a10f43338a52845f0024568822f08cd0cfe14f838d04f9075e28f938e81db052c1a840cd8b3a11e4076402b865200aa016c29f247a1482015c3bf03ae0cfc133802d019a00ac385858c896712d4259845f0946463a1a8c35122010ae61ef943a845f0ea49e48419131a4f5c9b6875d057205c4079822f02861d442e38fba899f028475783d50fd6073494d8682899b15f42d6447588ea2b0a16cc43f055a32ba106c20d05b216f42dc90a2874b13341d285bd0b7e3ff21d2c3a51f811336801900d0b763f22265c4a31e0513262648ff91ffa117c80344c989923fdc2518ffe899311242398ffa898f052c02f44c59e0a112478144c3898612c423c83f31fee4b2c7fd44c39ff212bc230900725963ff2212c3ff1f523e7c2248f9a87ff0ffc7cc845f1f390ffe23984a31f2d006e00d805e809b0134294936286eb1f8c113c22700110d663328ce686ab01941bd933486172fa440a8be682f7121c0a5835482db05b40bd91bd0b7e474a0bdc5bb02f50726185881d03910c2e645882318e10ba624882e8841f3c0487281a120d1075628585131e99043e2848ecc8207198c1ac409da15e42742578ef8809304d4004804916aa027430486130f6219142d485270cfd02765a9855d026a01245aa809d0012182430987b1270e35ac98286450b52154456e83ff16161c8c238810f0176246a04ec6350c6e2d6c9c38adc80930024332805f0b0a0274561801b15ba18cc2ba866715ea2d7421b87f303aa193c3a6810300922d4c27c855d11a6239c1ce897d120a24445a088130a9e0f0409a87bf0b720ea43f385351661040e004866500be161404e8ac300362b7408188771a522cc4103c3a90269040e04e8ac30012199402f8b5d0e9a199c57a853d16820f0400d8add086e193c4be88831026081c09a87bf0b7a0ea43f38799041d02765ae809d16aa00243338af516ba10dc332805f07522cc40818add0c6607fa081cb550012199402f8b5d07522cc42aa8b410e9a179c3338af502aa063c9c094a50d9a109430c86170e0e369ca4390b302061c5c1ba830b0eb90dd63c5861a86cb0dd41b2405580aa002225fc4bf2202443c22490f48983052c87f44bf897e11cc25190ee897f43fc22f90f2897b20745a744bb8cca19fc33d84e1153d04ce0998afa875f19941d744b9a2aa4504224913a896f19fc00443af875e176225ad18b232211248ce44b3a31211cc8c24245848a47621cbc39700110b6e16d9072895b12b4a34449b895a4cba152c4ad0549021e256849a802b021c00a44b189960052257c4cd0029128e26480148943157c00a449d898e005224cc4c5002902160428014892f134400a44918bda0052243c5e5002911f6260801488f312fc00a4473897a0052237c4bb002911ae25c801488c712dc00a4461896a005222fc4b3002911262588014880f12bc00a4401893200521f9c4d500290fc6269801487d3133c00a42d78e0a00520b2c16505ad04be080812e86571c8c195419983321002009c66100250f9631a83e4861f102418740bd817a223a1eec3d5128d0246310809080c7018c22f41278032049a19fc6a3067d0f6e2e6844885df1b2417743a99ebe00221d0c65909e10c2e21f830a84e30034138439d8cb612421bec6c90cd104fe00c813e86431b9c9cd431788f22c02130c4c30029091e9ec857b0cdd0906871870121d107862f9801480d701ac7e880151fae12c42658fd3280a3b52035c01504820a4c14381e105323f2c7e68fd31f9e1bac0358fd7096e3f54460884f1fb23d8c12388910ebe4df413093b91fb5090600a8ed51fae12fc7e98241001250749d642418d9222cca234049801201244b5801482672b8c10c8b548093002431e867b0012006c2af8497095a18f4188874d086e16cc30a8135103a3d7c0e08add166204cc5aa811b0bca412c12092050f7e1f143ae8b41087e0f0437a87e70fd6051ca4186ed00924afc29d431195d608645ae42fb8fa215fa07bc0f70b7616e4846416587e242bc2df9226826304c40b242f58ad60022175d08901ee16f48cb42e58c7a0b9492e853885af429c90085bd241d0b460ef863d0c46199c99c41b19e7a06c48de42cb87961c820c1c1010e26060c0df83d1058a349c3908cc483070b2c0c182cd89e603c42b581f48307040494d807d0fd60f4c1dd83c7058a060c753814285971fb41e983bb078e0b0c162cd9b291e507c0c342c38286180c31d8462858320545b642bd8e9a2dda102c41727ae063c02f8d9b06d6061c15c820507a21d743a683f685732b441c1829f0cfe14b4436846680ff1bfc03f866525590ac633285d28247048c57a821715b90aa63a687511659065e7db81971f7d09b69618377039a3462126c1cf03160a7a0f6c6fd049a07b20ccc1990366067477f4199a16606647a942598c5609640cb81ad1ded096e28881550e7d0966829901703423b9a04bc09709ee0052126c1950346067c77442438a1e11f2114c22921b2442c3c09118845308a43ba877721a508a686b877b2211) (q (ReplayFast.packedGroup 6 0x10c433e805f030e436c2598077022605943c0820c800f01ec00383d7095507c61e281fa804313cc0104007877e001a01ec1f10079001e0ed82ad087e10841c280070652238c067927b0e6616340478da2807b02ec01e41f1817607c40da8114847f20ac0044205840a12a40104205a55a13ca100c20d03ff157410c41f1841e02ec83041d9836642c20e3c7b702f906ee0da906e833f131478390ff08c243ca0b5c14b214902de05b83e482bb071c020848101a904de1f991908233055c185403d807a3be208aceed127a083a077d0670366422a05dc0bb03660c7a05dc083041e067c1f64077865233c2017c013005e4f2403b8009005e19fc2ab941d00be4f240f182190776447c20a832b01de205458c8515022a13e414f840f0f3202ea077c02f27921d0c19581e301ae002433f8557283a017c4a6864f0b0a086431b82c1170607ac21b87f309f21d347d580ef0b6e16d448441178776104c3db83370a461fb41468362822b035c3a185151f560e242338183092100be0098115022e2cbc10c8637005e0a7c03b8009131a48d45798b4f0232017a017c013022a045c5978b47001208640178b4d131a48d4a358af3169e017c214843b040a0aa41d04117822a002421c811722f619fca3b928d1d76155c1f0832b148a017c0ae8137167e046c5bb415d822e10e4004928d07c2291402f8ebb065651dc05d87990cfe155c8bd821903e204de3f9881503c6086431b8b75160207ac2b34117822a078c0a185c70432447c8af841501ae0cac3a18f730c0e20540f541158e8e0ea40098077969a00be40a8b4e802700240179221043201dc9e48013022e045414f4117831e045c10b8210802700244a686130c760f1c0099396822f0844004863b06d618dc0f1842f02a6045c40a8b3f03fe106c0ec805f0f321efc92582c30699045e5c185f7167900be0178b77026e0ea408b4137805e01dc57d842f0012086431b8b3702d6106491a805f03fe057414f928d087604dc592416b805e2ddc08bc81516e901de01780090402263475382b5058100be01781bb053d00be004802f10de0374333843d193a00744c68585043218dc0f181d3031e045c0a18077167a2e0c3f9865f0e9a24b40b5890510ee22ec4b78441061e07ac2c4823f082a3b1482d8263055d01de0f18117043218dc03b8727064e205459f421196062054580402f83760a7c01783a9078e104c7d8845908760cbc195874303c6035c3ae82a91f5e447410b821083e32c640f88b8285630c5c40a86ce805f00bc0ddc103022b1c4c2674103a442002205dc3d3001248b43f687e70532073c0e6818306fa1e7491f832b0e861372017c2190c6e0a7c017810301761e643cd83d1023e2c040f08153042e06ea05dc409043218dc16a402f8176078c2c28143126e0a7c1b58009043218dc3fc863f28ce095420c86cd0f321e9c08a843b1d8a035c22b802f05763dc467085e705660ac402f42bb83c60aec10882170835045600482a920b6179c91a805e8017078400590448177078c2c28143126e0a7c1b5800904320b74345833302060e8c1e88f6f01760d443038211162e198c08a435190d21d7216ec00905ba0cce31f946704aa1c5c36687411d8a1d7216ec1e30b0a050c49b829f02060ccc1e883a3202a054c5808d2d033a40e216ac41b0882085c45e8b0112e6335a081caf1167a040c59f42c180122dd47538b0084332dbc10c8b3507520b0210cc2d515f2002416e8b6d04324f2420c8b6f16d20d445a2923500be155414f928d087616bc591435185ba2db48af821984322d4a16ec81516dd0b565b78009131a0b0210cc81d16dd08160728b1c83d72db457480bb162d06e60728ad704322c7a01ec03d1e55058622f84d0827b179c31981170aea196c0e98155086e085c1b681ff0ab20b7444188850f8221dc0b08873107607ac2cb81b90b860f6435f803908c2126c41b879e827310dc16a412f82964802009c1390026104c09e820503ea39e4097944b269908161b38679049904f609c813d03ea3f9209ec1390f6e0d9a09cc0090e3a129c3a383c302721d74154829f027a0d440bfc3f707f504f6004941d0e39004e0049263053e08145b780091d8604f45bb8d9b160604ac209948f02fe0f1c02f8b8308b215d40aa843b00262cb2102c205283e0024761812b02fe0bae40a8b4c840b0024931829f05d6523c10242eb80123b0c09e8d9b08262beca47911f078e017c57984590ab610ec15440f781ee0baa28dc51f00a24e3c72441858d960022069c0d31af20612062c09b0189119e7bc8fab03463e52121c51b08ce090c23991dc8a3747a4911845f240500c601888932899131626284b108f243ba1b9d33106e61ba43c386848a3346548c684492341145e01f847e8a270ae495443558dd20d5206dc37b01b5144628891e11e6211e48eb45118a2212c423091f88a233cec2248f488a171e1485d450997da054c62745078cd24e3c242c691090a005c96040db8f961ba406d89688a0314047a84447a03e111c87f4395a53650441ca450188de480a0fdc1fb17e113fe9018591209d13de8f591df08f23ce227ad345106113c627884f508e611f47a844f59e820fcc90144f19eae488c23c920889d3138c7a88f3709463d5a271c4e323d20fcc8f844e3895e12c491144dd89ba3d047a884491e6d) (ReplayFast.packedGroup 6 0x4164a41922a81cf20a48ba86e106ee0d1442a88a7216214a480492291f560be405380e6808b011482c407587e20fcc90d8075105245d41bb90bb068a215485880610a52402403284f51f5501d61f983f124363a64045811500ea03d42bd86230a3e1214247800f001a1d6a03ac30d27b645d40928fab022a16cc74c808b0112147c31187850b960184858837b00ca228c45293a72782287c41890592012014403a836884cb1c0c27142398f4e0a120b5c1a70336412c11890a482a712440b5414f829640020a6c78706a9039e073814d029e08e2073c23500460dfc452885b04ca054c0734137826e0fb2193c409075e0fea13ac327026e09d2207c1b5034e416a204c409075e469a204c3af0ede48ba1fdc77f0ed246aa1d7c7650ef21dcc8d442a785420a9c1df88ce826f0ebc23c8136875f3c842398f248677132c19d84af07e643ca1d2c3a509ee11241d743eda33a3c8c23e918e87b31b9c992433b87b2132a19ac33b06690f96852909d08be42ba1ecd10f096243d21ebc4d307e611f487f43c9878a02041a243c59092122c3a9848d0d2203640784261822a03d435640c584c203121bcc51106f23ccc2038f3c8247048c29043b18622205440e8b5a875f11847a943a5874a4812177ce4905de17421d6c5270312520c40243a589ee12c47a143a1a906073a1c9c08909150e16248822487071d3418843798a2211bc24e91d886470c8c577436d8692415a19dc33b239a11248da433b892a117c19d4367866e12da19ac335237d0d8e08a835981120322167c7dd059d0d4625b80a1066f06a4044856c866b46bc25191bc84c309841f4833484c30cdc231826123b50cde19b91e2869b412c822845f20ad0d261a48449094641321a4d04708e6410219dd1b308e646ba19bc44923f50cd606284730946475a019c03315a50cce2bd82e686230c44581432789e209d43bb8767063f482c23c8f58862f04542cf40c5818a47848ec846b23cd031606291f908be4862062c40709324802004c0c5001108de11b8008861f12ec004430b875e0022174cfeb0011009e013800885cf42fc00442e586b20022171c349001101fe03f80088307060c00442cd859a0022162c2c500110b46168800885bf0b9400442dda54a002216ad2eb00110b3e1d88008821b043400442c3866a00220e0c1c1001105de0bb8008858310b40044215842a002215dc3ad0011057e0af8008816702cc00442b5a46a00220b3c167001102f605e800881c3038400442b3931a0022157d2d700110ab69cc800885130b9c004424f849e0022142d301001109e619d800884d71bcc0044269859e0022131c96b001109564478008848b3b0c0044205a2b60022100c255001107f64ae800883f721bc00441f59d4e00220f7c86d001107669798008837b0de400441b3870600220d4cebf00110696a0e8008833325340044181a2f600220b2d0c3001105768988008822b199400440f58c760022077c6670011032633d8008818719dc00440b18c820022044c63d001102069d2800880f71d3456840758d22511a022c6af035206947a840258012185c307867a800300244158009000209ac13384d5004a1f6c35184a503021084067804504f2187a022c00900f6033c14f826908aa03d4133818704d61084320803d04ee0a143ef85f9040a293c09684cc804b009411f80090cca0004134826700f6108407a864108aa160468285da804b002403a80f50002099c03d818704d20ca421082ad011248f414f81ed004a011438980808113002403a800104d606041348421050e09e43f482e10bf21b3406180cf0e7a1a8c0ae8de481033c540fd402585c607d40124075800209a4210828304ee0a1417085f90902293c022d4110041001e05d81148003002421086412476002433f800900f6001c194804f084203d432081ef0e2615ac150829f000207f406182df008a49744a985a109b2020403a8feb0112017a057d1f70ed20662040c00900f603d432081db01020c540c380af01dd0116004804f00f6001c19487130542108432081fd05be000414f80f503b602c40228315015e0324077c6650c45032602f818701110116022935c81131c7c04480ef01921ddc0ec9074819342bc0d99072816300243208f6481133bf477887771df5013e194804e80ef439483485bb21c1013e00480b101ea108432081fd19ea0c540b2923d009e367c2fc828f0012108432081fd0192030c03d923d247602c40038077009e06f405180890e260f220dec09900be47dc2b6820082cb01cc7f440b18012001c03b807b0c8219940588043028a17642a693a28163002421092aa80ef002403d842101ea190448f8c92809f01ec0b28077009e02c203bc00903021bdc9c3807b01ea127c2b2846900ed02c6004816503020a249c380b10de215b404b41658012060434d8289270e02c43208d9725e601ec14f800701ea059401087e30dde16540fd81bd030d07ee2ee843300be124417484610489059600480f503f606040b2807683f7163c9c3807b00da11a20b2c0090c8203d4210807b000e0a249c380b10b1e07ec0c0870b06521a6c36c87f9056e044c3f5856d051e0264170858326ba0594332857082cb017c0c380f702ca0e4c1d286b7182a252c4a492d10ebe0744475824522d616f484141fb80120604385832925e6)))) (q (q (ReplayFast.packedGroup 6 0xc402f922d014205c42b682e30b5e0842018c3d300ba00c40e9811c80bb0f4c05e4031841e00c41e9922d0fce073c0e6818329060cb41e981d30eba0aa40ce4031a45a074c00d803100ba10e40c083b928ee073c0e6810102e61f740c181fd24860cb471a82b10986049202ec03103a6006c1e987dd03fa073c0e6810104420cb4456814701020632018c1d3096e1b2427283d30fba0a3402e832d05de073c0e682e30a4e1d7402f8129011e063402b83d3031e0aa40a5921723863d0c0189144811f023c39c911e841f083c26f84b6841f1bc40e98e850ad1074e1a883d306c607340e784b7030615b20bdc43503a62bec5798633073a13e429f821904c605ea019caeb15b62b4c0198b9e833b48b40ce82631d660a641d2419d896e15b417b80bd839e060c0e64087a1a211cc86b407787ae3c248878479220101a612580bb041e087c0c780bd273a010c04380690b6601dc2a6822680d341a412684eb09c2439c87080690dbe0942043c0bd20d2092c05d820f043e179c12684eb09ce138487390df21c201a436f808711ea253c98840bd84f602f40bfc5e700bd05b61d48142817b0674132909102fe09ec10f80bb041e138425a90150086039c57d821700be2b8c05e816c82ff03bc0bf9309212d02f602f85e7033a0af484b875d23ee02f4a0f821d15f509ee10f80bb061e083a132c24b03fd094604388f3258e0a92113d06900ee16f4a028253044d039e1258251033a039c0ff909082ff14c415440e78176083c10f84e105d209440ce84e701ea092c0c780c903fa03bc02f816d0f161ec409a817f08ba039c14e909482ff507c4318adf08760aa40bf4251849602ec107821f049a138403b82e900bd09360ff90e28497098c10f4227860a001210fc491020602240d4805e843b08745aa420fa062083a105c74312520e220f8c4392279072616080430e1a436c0b241ad9b9e1a3403341ab82460cea0d2c0b12589064e130875281e3025c1e480f082df30345e0823b18cd058e27c86610a9e0afc485415996aa2dd440c8b7682af3eec1ad8ff4829b10dc10f869e8293100c34b8afb02de2ed2092ced71db6112476c411d8fd61fb485d83a10041046685384a32135043e19982e90e1a0082086c50f021d03560ba80d502b9039e03c812281bf2bac3e28ada81b7521411240d98416048a066c0850391022e0aa815710462f9a042c22502aa07c203ac45d04fe01d2040cce503f501e601782190e4e2ba203ac33d223d0196017803280a7055408c404595d6085c5814015a2722522007c015008a003c23784792435003e022800f002a47f424b8500808b003c7a080151e9a118c2804015801e13c400784dd001e011402987dd050a1f84364884f00ea019400a8479026a1174196875d0552484200ac0152405019608a805f01de0114007806502ba06ac0e7822708f2121c11781332205014e02980650d9201d60cc83930191019600780652405005674c808b002a019608a84c680a701d4029948305221f9a029c04508f2003c03a806100ca09a402f827b22e212441ba904f00a64704499895724260d0c18c81cf067d01d6007804508f2450c030806504d2017c248864500ea520c3f383d1026901d62c2904f00ea01e49094075a09e1f8c3db91c10696073c55f4065909e11e4364848b27ce392428f914300a2413c0d6806524261f8c8e0834b04a245c41409193019a0b7c2268abb245a2c2a032d04f09fe01e2022c00f1e8213742788f51008a1f8c3f08f5d00c201943c393e71c923c5c0288eeb0b220522032c06104d216e402f40459e5a011403a8ad100ca1d347ad4075801e1374278805d0a3e33447a0808b05de0b9426340659e5a011400784f109ba01743ae82ed00ca073c1d6811d026901967a8800f09e213746688f410116052c02f8115034a0b3c00a8ac91eba1644775405d86fa0932022cfe71ea1005628d837c801f0054007847109d100561b38eb2801f003c00a808100ea017402293db22f202240459223092e487c28f808500c201941bb805f0b7a42da032c6e9011616cc08a86230b9642dc1bd806511464e9c4918a1f02b2417ca419230808b017400780150102022c75992cb001a0114724405d802a47c4378946f21423acc2d9807527b645a402e800f0112020404591e9034203643c2806106f6019406d835511461e1c97391f50fc614748db40d9822a0bec27e871100cd003e00a808100ea022c007856d09ae4792007c345022a064c086800f001a4b043ad86910916167c16140819d52395436480de80eb005479b8f570d921bc403a80d9091d01d63648cd101163acc965800d288e0116172851f0101005604580151e6e33447a883e91e9a01147ae94831dd6039c044851f010a4f6c0308f1d00ea16cc08a86230b96058c77e40e78da6092c247800f001a0d143ad8316808b3d441f48f4d19a2022c02280610b9e021437d90bb03264b04006810c810b022428f850a808b3d441f48f4d19a2022c3c380450112147c9ed8f1d00ea16cc08a86230b96053477e407580be0ddc2de8efc808b334404584a71e2e0c342c281491dd60d1408a8192802b09941f98075010a00541f8921b01ce045474c808b27b645d409280450327141c4354125822a16cc1f983f124363a6404580890a3e188c3c285cb00c242c41aa81930f0e) (q (ReplayFast.packedGroup 6 0xb61ea802d15a208bc40e8ac2805b002c007802d012e42ec1bb87e52906128412c402d9fc2002e08a83d107aa0f2c19b8051005a0b24130807302be31fc16e829f27fe08dc0d282190b8e002c0ac4051866e0aea01cc4bd168100b608a800f06b215b4078400f87aa0d9c14b83bf05220f4414d87e30fc2017c7598051030e032407b8039294a1de43b787830e3e1244007820d2166086c01640518536017c75980ef00a2124402a82ad01860de404483c480a303bc1ac829e808b00c4059829e807f42440dd90a8807700c41174027807e1b7c35a93110a6e252c1a192a1004e05fc2564037832e06bc0d18fb2806700cc001829b05321172019c00305260a641ec805f006600dc01cc29f019203dc23a82f30842033c17040378066000c385803705321f6c19f928708ea01ec28c403780060a1c14d829907b20e6419e87dd05aa4754112803387b2000c14382930536017c248803307320cf401b87dd05aa021201bc36b0732429484e909320fe421c3ee803f113a15e485a403380be1244001828705260a640c38033214a4274845907f210e101c200803f0d8642a401b889f25a20d3c89381d121623ddc15b852d1b9100de28688eb05da231a019c71f00bd00b68528ef908c24272015c1db0a5206f40ae841d03ae07ca014c07b0e9a0112011c7f9038a0bf4142851f262a1b4c311859f058d006674a8cc908fa39a200bc019002e11cc23e8cc680333a4c66584791cd5005e73383f31981004600180090022011c02885c9039e0ef4360401180064964a2387ed0fca0f04252400980be000c08185270012004409180ec80234e0413e40098012048c9c0813480131244260400380be12fc00b80030022006400483488033004400b8003069a00260048019045e11d414f82f3005600b200cc00300420f5419a844b0062006c0c0803302d201bc18e8af515ba07942128041005202ac05684c909f606e2004c011002e008400180190062006c1ea8033066a112c00483ef0d82007c08482e702662b7401181e5024e0344212402395ba046c598400980060084062801100320f5419a844b0066006c0188add03ca109402080090172031ca814019845e11d408382f3012a00b2008c0170042063c0808491066a0d340c883e500de028c00881c302020efc19a40178042000c18e80c5011e4ffc386801900e2005c02f8491004607241f281550e3e237c57a8323064a0b6457640238042023c9ff8d19059604fa00bc08f045e11d4179829f24ea013c6934003818a12cc010805f052a0cd4001808f27fe1c3402b807100da0a2c26480230922121c14f8503002e12e401b84490d8604648b7851706e223943af806304ba4ee49054037a3b616ec84f40178042023c14f850327fe01b426480710032005c021870d052a0cd4251847305ae426c89a91651fc60dc444f88a310a24b9c1d583431a4e078c01c8425014e00dc05f40238042023c9ff80710e1a0a5419a803b01ca008c96a834108be45b2072d0a508be4272011c021052a0cd4386803b011e4ffc00b804300460ffc01cc0fd0ee6090a011c89f25a24a844528021011e4ffc03684c900e2015c053814b23b245b489f86b5007208d412480230686054423d825f053d00ee010808f27fe01b4264807100ae12e490091e7215e45cc11986c3007e249c44f88a525424b440e88249056e0d0c23d858508fe140c14f8dc902a2109405380228007017c001812f018a12cc001836d00be121c0a591db007612e43618a0711324b4ca11851680770a2c010400382260084259811d0692128c2398003051644d2001c473018a039402f8487004212cc989834b0076256444b836b10ce048407c80fb023201bc08383ef097e000c1ff8041001200a419880c7818e15b208ec113023a131c092913f0daa12fa092c021051612ca089c02109660a540898334823b411422f904a81cb00842598031045e0a5419a80e5022712fc080c1b5034e0d32072c4b3004200c414a8335045e1c3410284bf036a066c857816102d503260918130817b1d1428440b59a324ffa04dc3c70459009e0a28026811f06fc019c033011e02560778530811f028404a83511fc20e5c019809b016a0f541d481c10396010c047814705320a1c4c2933923ee0c5205ac0310269026e081809506a23f84018839700660ec4044803100be0e5c0a58383038204cc2439205022647dc1f083c10c3902560188103011203241cb83511fc2017c04a813080d71d4c25f403386a201ac01883970066032413580958622020640e8048806700cc25b406b81020ef40e5805f014202541cd808f00be02041de809503020a1c035408180be0f5404080958fd608ac098408181420f540e5839b181e0204044826b00d6023e25f94830fd901ae3ae80f3014200c4377829900d60bc4367881d163d0206050810280eb07ac40a851480bb1f5c3f54033811202842b64031896e074c018805f245a006c1e7805d056651dc9e481ef28d6230421d82a90eba020401980f3033a00bc3f58263217613240b880e502f50176916805d065a0aa202ed22d065a12dc0e98031245a0f3c02e8181068e03cc1f182990142025404d80751fc215b40b48029016a14a415884c880bb020402e82ea81031d740e9803100be006c575802f05c6098c07986cf1fc2053a02ec1d3096e) (ReplayFast.packedGroup 6 0x6425b8131003e0ea400094a5050a050c19c939d1182000c3f0836505ea005a000c01f0752009408a805f001e04c400c80090fbe4e740a18115004a017c00784b702621f7400487df273a03bc00c8011059a0bd400f83a9251e000401a401f801e045402f8025003200240778159019a28d200cc4b7001e0094004811500be03bc3048613003e02ec00c8943004e0ea49cb80cd09ce124483840278012003c012801f273a009c09f93ff00a2047a013c025022a017c007801f131e002405d939d01de182430985fb270e04b409d80cd20e23bb4836849109ce13ac83582db09220264013817904ae418a00fc025022a017c00781310012182430980030fbe1f842d482db09ce0efc057400f822a03bc0c3801f001e12dc1df80ef0012045400a82070641005608a80ef0c260b9c0c584e707b1003e25b801f022a03bc373930b030e0024015811501de1b9c0c380250082003c17a801f26160dac23b800900be020c27583bf088e047c3f58391071e1f5c01685e721e64324887801522ed00b63f587bf2292045402f80ef0c12056457d83a901fe1ebc69c831d06620fac18d8749029a05bc62583a70291007e012802d0082011c02582f5003d012e012802d0082045407780470e2613b40c383bf046211dc37380090c1225942238a4f04de09040d79021204a1dd48134047804a00b4020811501de061c3738047096e003e17a800f1d2e1f941c387ec808f0094016840d0081010e08a80ef0425010608a80ef0dce0f640cf8e4900ed00b69c3813480570efc0c5402581de048c012813507524e1c38340258056009425b82f501de048c0048041005a00f411f8135270e52943f180ca808352ec09a402b81de048c015804301de048c25b802505ea00ac275802d026a0006210823f01de186430b860907524e0407f8d97133a0d5c00082d30702107c101402d81de048c015813507524a3c9c386e28057521c09a401f822a03bc30486e70462079c00f80d4804b000c004811500be1244012814b2379009607780030012045402f819b004a0f640a94025822a017c248814b03610026077829f0012048c06d84b680130a7c08a80ef096e0bd401180090066067a004c4b7022a03bc14f82f50046002429380250fba0a141124025853e12dc293811501de0bd401180090d92017c09886e7288e19141124023800604542e78eb30fd5006607390e4802f0a1439182d50846529410087ed162208645aa804b15c60e7c111400f89ca2122006c99b021a3b4c0ea8f368017017c04580bc800712dc006801707aa0f44011800f0016003400b83d5051e0a541e883cb0506006400188c1064d000e14f8003096604546e7868d05e611d42c6886480331d740118019000612cc0878475009e02d42e3834880330a7c023802d21b611d400c80868047124402f81e104c20ad40ac4017802e1d74005800f002e0034154831f08e60fcc7a140178ada005c018800d011206a4117849100bd005e1ea856d002e002c007802100ee006601282550056048a00bc56d001e002c010800d0a4e14a41ea83cb077e006409b801700be124423a827500020f9c93d928715be018a00bc0210a4e005c08a815b054e09d200cc3bf07aa002c00780210a4e0224006830306120bfca24801900461b4c2448285070a017c0209339197a0c2a020c11501d2029404693028047005c01094471c0e03bc0d6805f00460e1200cc645070a017c0608268801b0f54020800d0016003c026801900a601dc12a812280a70134005800f00820eec0fd80210ada022429381a903de08bc02f818700a6054a00cc00b001e01040108019036614a408140198016003c0208019004215b4015c06700560454004404d8016003c0208021001a013402a856d004200640338e070042006402b806781de00aa02bc0210a3e006400b933900ae0b940044057804214a4058896280ab06cc76285291ba50136005800f008200840268019002e00341e883cb077e15b4293805500ae018c1f183df0a4e147c1df83cb07a21f7c142842705be00b4172827723ee0c4a031c0210ada149c28f8089009a005c3f286d32906018c1c682df04e60384077800880c71fdc2138483054e085202bc3e307960f44005800f06060ca4184842728921cd411c828508ca019a02ac017003215b4010851f00ae0c1c02a405782160b44a5887930fc90156010804d00aa0b8415382750a4e07146b5874280ab333c93d87f680830034005800f07aa0f2c1df80550082436c02393b50616000a020c00f001600341ea83d1079601540208047014601bc1858008808300341ea8283052a0ae4007800b0796000c02080a300de0c2a020c003021e010c020834d03ee171a02ac255039203ac86d93ff008e0d34001810f0b8d0036006856d011209ac079400d801a002c00782a90eba3d4c902847d24490036006829505061d74526400d801a0f5455e400d87a2002c007800d051e0a541df805500ae2304031802d2a0646743b9919e80c7063c0238193091e1b4c25287e480af002c00781a90005015605880f501121144035402d8a4e1aa2006c00b001e01dc0c78451030a0364081400b805a0f44005800f275a4b0c85d8691001a1f94a2380518f6204d2016c00b07a20efc1ea802d001e21541bb8fe10ada05940d59485044a017c02984910139))) (q (ReplayFast.packedGroup 6 0x2c91b80d680170004002803b0022081412782af001621a407980650025002e0008011007608140078005049e000c157874b0016115c0f740118002003c3f587ed000a093c01d8003055e00c40c181431a320504102835f07864dc460982a3065e027c66281051c0600040c182050022093c157801500be4abc00c8017043100660008205055e019200bc74303ba1c7c0f587271f890056000824f03fe346c15880751ed1004e01b80131f7206547f9400f8e260012004c00105110016081800106b1000e000803100061f643f587e70e22001414f8045049e026c15582470f1a1ef2002c00100061f643f59297048e001400187d90fd60a6414381f0800b000401882af0006026c2274003800200ec0048005001e093c04480c30062000c2828fe1022200cc3ae88c103de017c15884911f86096c8054003800200ec0048005001e093c0f6801100be124422e832d0eba03cc158800304b63f0a007c00f00020abc6b780d6801f35bc0074013806e3f0a007c0010012001401d82af001e00443a1807500f2119a008c001055e00c49e4816c801f0004004800500760abc144800b80be1d0c03a838906a605547bb8f6d035e3dd2004c001007610e4157803103f60b8c0fa82b3003a11642058177082a1cdc003c0750415001601d8005031600040038009006211dc00281e709ce13ac94b800b023e077c084805d05ce003c3fc81890832024461d400f806211dc01d875d056200361548156800f0004004824f055a001c03792970e26047c957867c800f000411b82ad0012093c01886e709de001c03e85932559001e00082af0062034c373803b000e124c10c86dd00b606dc006400980620f64004400b865a099c2894009807600140c5400788721c443f687eb0da60e2c1ca8020800b000401886e7055e0c8408b930a80030004002803101de001c1548beb0051001e08a8001007603bc0048031030e001400383d107ed00260008005096e001c08a803b006203bc1dd941f0e8e00a41fb8321081e00542e3903c800f1d740008d3f000203bc08a803b000e00c40c3871f0012098c0118152801304548fb80010eba3b140049285000e00bc195809301be0182004c0010eba10ec94386190c2e091420b941f2866116c8928300800b0014003c11500bd00160038115000200ec01880ef000a1b9c0c384b7102a447c8af83bb283e451c1088ae9002a00245ba4005896e00140038001007603bc0059071102a05548af8b0080170014000803b09220bd400581a3077601a2005c00700021d3483b875d250a3b14195809320e900160038115000200ec077871f096e41c42ab849105ea0864005800523ee1d3483b400b800200ec077871f000e1f142dc880f1022058c5794009827204f2003c0ef16060454000803b00be05540188007030e2d3c8388a050922179c441826316ee23f410c801327922bac5c180b70365001e00380ef1606000488f8415163225840b84007800e03bc5818115000200ec02f81550062002c24885e716ee002457582c520cd002600093c917061854309802f082218e400481c704f205f443f8b3f0e461e644bc880280174354003c31d0002001c21c800b1aae2c62005c001000e10e418e80ef160600c408a8961165a0dbc1db826708ee50f2003c0ef16060454000803b00be05540188187169e28143b788851186001c1e18b3f07f20e8c3df83d1252e1244849400781de03cc3ae86cf1fb5000600080ef0a820122000c081000e03bc08a800100360c4400586cf01e61112005c1150002006c02f80ef0c9e0204188804915d604d4215840507522cfc0078b19064a08ec02c821900720ff45bb85751a5221d443b82670016491448b88e10296008c243820908a60fd42e0916d01c60dca007c081000f000409a83a9167e045400d8aeb01de0c4402f860908da03fc6ff844303b21cc45bb879911a21a9c01c8007090d002e05081150c2a182417a82710a660f72004c2f503d1001e38485ee80073b747e381a12015000600080070012000c3048613096e13642d48051000d0026004800700a21fb2004c0070002002408a86090c261bc4a028eb309b64ab42d4807d0fc600f2003c0010022001c0058011000e003c0008009022a005c0c5826d1a324ab495787090fd1005e0778011000e003c0008009022a000c1e680171a324ab49578018801f0004004811501de059c095865100160f2c01e400b822a3f84a02825309c20c1439d400780220ea4000807f00120454077800702ce04ac1ae8651007a3f84a02825309c201cc18280a9073207fc005803e800f00441d4800100fe002408a80ef0246001c373818700fa194494d8377079a4c2c1da92ad03160f7c34d870909c20d841d9828b19e608a2003c00f06720d7400340118002002408a801f028600440778001022a061c03e929b06ee4ab438483bf0fd5007e0048609003e05d40fc802703160ce40128002804f0004007c115001d007e00f800100fe045423d8dad255a4b0c34e86910e121ef49c094bb251e12dc07e835709c20a8200fc001022a007c013847b255a4abc00c92c2804f000400481150c1205d40fc8011000204541bb802584c6010a00fc001001204540a1801700fa4a6c1bb92ad00331c243f24017822a004619c800f9fc2138425b40018012045402f8025001e) (q (ReplayFast.packedGroup 2 0x2409a400187a200040cc8d330002003c3f5800b0006001494d83db049e00c49fa80070b8a03740fd8c93030e077c3ea82b10ff2062420c823c800f00040058011000a093c01d8003055e00c4006843d05661174545832f000d0036707875d0019002e00580050076004418781ec80170004002824f055e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39645 : (runProg 6 (evenMask 217) (s39645,get4 s39645 0) p39645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h39 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3169 64),Z7141,(R u1 Z3 1)⟩,⟨Z724,Z4123,(R Z7776 u108 108),Z724⟩,⟨(R u29 Z1501 29),(R Z5312 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6452,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z139,Z3460,Z7318,Z139⟩,⟨(R u84 Z1022 84),Z4531,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6606,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R Z7455 u80 80),(R u65 Z434 65)⟩,⟨Z1178,(R (R Z4782 u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z1920 u103 103),Z6078,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,(R Z6782 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z557,Z3884,(R Z7636 u108 108),Z557⟩,⟨Z1389,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1389,Z1389⟩,⟨(R u109 Z2122 109),(R Z6268 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2859 56),(R Z6938 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u56 Z3278 56) 64),(R Z7194 u80 80),(R u65 Z29 65)⟩,⟨Z787,Z4196,Z7810,Z787⟩,⟨(R u93 Z1534 93),Z5530,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6484,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3501,Z7357,(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),Z4615,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1811,Z5958,Z1811,Z1811⟩,⟨(R u113 Z2514 113),(R Z6644 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z483,Z3725,(R Z7484 u80 80),Z483⟩,⟨(R u56 Z1205 56),(R (R Z4816 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1956,Z6120,Z1956,Z1956⟩,⟨Z2731,Z6820,Z2731,Z2731⟩⟩,⟨⟨Z574,(R (R Z3994 u8 8) u72 72),(R Z7669 u108 108),Z574⟩,⟨Z1414,Z5003,Z1414,Z1414⟩,⟨Z2171,(R Z6309 u80 80),Z2171,Z2171⟩,⟨(R Z2969 u60 60),Z7004,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7248,(R u65 Z62 65)⟩,⟨Z901,(R Z4250 u127 127),Z901,Z901⟩,⟨(R u93 Z1591 93),Z5610,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2359 109),Z6524,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3574,(R Z7403 u80 80),(R Z270 u8 8)⟩,⟨Z1107,(R (R Z4739 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6682,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z507,Z3765,Z7533,Z507⟩,⟨Z1304,(R (R Z4838 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z6164,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),Z6851,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,(R (R Z4026 u8 8) u72 72),Z7700,Z594⟩,⟨(R u124 Z1449 124),(R Z5147 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2210,Z6354,Z2210,Z2210⟩,⟨Z3011,Z7059,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3408,Z7285,(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z4428,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6564,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3615,(R Z7435 u80 80),(R u39 Z316 39)⟩,⟨Z1142,(R (R Z4759 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1851,Z6034,Z1851,Z1851⟩,⟨(R u49 Z2579 49),(R Z6749 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z534,Z3850,(R Z7571 u108 108),Z534⟩,⟨Z1354,(R (R Z4862 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6212,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6885,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4056,(R Z7741 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5246 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u124 Z3087 124),Z7084,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3207 u128 128),(R Z7153 u108 108),(R u1 Z11 1)⟩,⟨Z748,Z4142,Z7782,Z748⟩,⟨(R u29 Z1506 29),(R Z5453 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6460,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3465,Z7334,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1026 84),(R Z4551 u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1757,(R Z5852 u127 127),Z1757,Z1757⟩,⟨(R u49 Z2494 49),Z6614,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3684,(R Z7462 u80 80),(R u65 Z447 65)⟩,⟨Z1184,(R (R Z4801 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1936,Z6086,Z1936,Z1936⟩,⟨(R u124 Z2662 124),(R Z6787 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z562,(R (R Z3974 u8 8) u72 72),(R Z7645 u108 108),Z562⟩,⟨Z1400,Z4910,Z1400,Z1400⟩,⟨Z2139,Z6276,Z2139,Z2139⟩,⟨Z2916,Z6951,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7198 u80 80),(R u65 Z34 65)⟩,⟨Z796,Z4207,(R Z7823 u108 108),Z796⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z218,Z3527,(R Z7370 u108 108),Z218⟩,⟨Z1042,Z4654,Z1042,Z1042⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R u113 Z2518 113),Z6656,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z3732,Z7503,Z489⟩,⟨(R u84 Z1228 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u56 Z2749 56),Z6830,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z578,(R (R Z4007 u8 8) u72 72),Z7674,Z578⟩,⟨(R Z1434 u20 20),Z5015,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2183 u108 108),(R Z6316 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2975 124),(R Z7016 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,Z7257,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z4328,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1618,(R Z5624 u127 127),Z1618,Z1618⟩,⟨(R u109 Z2363 109),Z6538,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z290,Z3582,(R (R Z7416 u80 80) u108 108),Z290⟩,⟨Z1114,(R (R Z4744 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1832,(R Z6004 u108 108),Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6694,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z511,Z3793,(R Z7539 u108 108),Z511⟩,⟨Z1318,(R (R Z4843 u8 8) u72 72),Z1318,Z1318⟩,⟨(R u39 Z1989 39),Z6186,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,(R Z6856 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4031 u8 8) u72 72),Z7706,(R (R Z613 u80 80) u108 108)⟩,⟨(R u84 Z1453 84),Z5152,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2229,Z6368,Z2229,Z2229⟩,⟨(R Z3021 u60 60),Z7066,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R Z7296 u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z4470,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R Z6576 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z340,Z3637,(R Z7439 u80 80),Z340⟩,⟨Z1146,(R (R Z4766 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1860,Z6046,Z1860,Z1860⟩,⟨(R u49 Z2590 49),(R Z6757 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,Z3857,Z7592,Z541⟩,⟨Z1359,(R (R Z4869 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u56 Z2047 56),Z6228,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6893,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z692,Z4080,(R Z7749 u108 108),Z692⟩,⟨(R u93 Z1489 93),(R Z5257 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2247,(R Z6422 u108 108),Z2247,Z2247⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7089,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3218 64),Z7168,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4151,Z7787,(R Z772 u80 80)⟩,⟨(R u29 Z1510 29),Z5471,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),(R Z6468 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3488,Z7345,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1030 84),Z4563,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1762,Z5886,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z6622,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z465,Z3710,(R (R Z7469 u80 80) u108 108),Z465⟩,⟨Z1195,(R (R Z4806 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1942,Z6094,Z1942,Z1942⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6796,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z566,(R (R Z3979 u8 8) u72 72),Z7654,Z566⟩,⟨Z1406,(R Z4936 u127 127),Z1406,Z1406⟩,⟨Z2152,Z6286,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z6982,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,Z7206,(R u1 Z38 1)⟩,⟨(R Z803 u8 8),Z4215,Z7834,(R Z803 u8 8)⟩,⟨(R u29 Z1566 29),(R Z5580 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2335 45),(R Z6506 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3538,(R Z7378 u108 108),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z4690 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z5978,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6664,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z496,Z3738,Z7514,Z496⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4827 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1969,(R Z6144 u108 108),Z1969,Z1969⟩,⟨Z2769,Z6840,Z2769,Z2769⟩⟩,⟨⟨Z582,(R (R Z4012 u8 8) u72 72),Z7689,Z582⟩,⟨Z1440,Z5063,Z1440,Z1440⟩,⟨(R Z2188 u108 108),(R Z6326 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2984 124),Z7029,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7261,(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4381,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u64 Z1626 64),(R Z5662 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2383 45),Z6548,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3589,(R Z7425 u80 80),(R Z294 u72 72)⟩,⟨Z1128,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1128,Z1128⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,⟨(R u113 Z2555 113),Z6723,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z516,Z3800,Z7543,Z516⟩,⟨Z1327,(R (R Z4849 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u39 Z1999 39),Z6194,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6864 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z618,(R (R Z4044 u8 8) u72 72),(R Z7714 u108 108),Z618⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5212,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2233,Z6378,Z2233,Z2233⟩,⟨(R u124 Z3028 124),(R Z7072 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R (R Z7300 u80 80) u108 108),(R u65 Z117 65)⟩,⟨Z982,Z4487,Z982,Z982⟩,⟨Z1712,(R Z5742 u127 127),Z1712,Z1712⟩,⟨(R u64 Z2454 64),Z6584,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,(R Z7445 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1155,(R (R Z4771 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1867,Z6058,Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z6767,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,Z3875,Z7600,Z545⟩,⟨Z1368,(R (R Z4883 u8 8) u72 72),Z1368,Z1368⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6248,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2850 56),(R Z6910 u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z696,Z4088,Z7754,Z696⟩,⟨(R u93 Z1493 93),(R Z5267 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2255,Z6430,Z2255,Z2255⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7114,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3268 64),(R Z7181 u108 108),(R u65 Z25 65)⟩,⟨Z780,Z4167,(R Z7797 u108 108),Z780⟩,⟨(R u93 Z1530 93),Z5521,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z6476,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3495,Z7351,(R u84 Z177 84)⟩,⟨(R u84 Z1034 84),(R Z4587 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1773,Z5939,Z1773,Z1773⟩,⟨(R u113 Z2510 113),(R Z6636 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z475,Z3718,(R Z7474 u80 80),Z475⟩,⟨Z1199,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1199,Z1199⟩,⟨Z1947,Z6106,Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6808,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z570,(R (R Z3984 u8 8) u72 72),(R Z7660 u108 108),Z570⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨Z2159,(R Z6300 u80 80),Z2159,Z2159⟩,⟨Z2946,(R Z6994 u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R Z7241 u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4227,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5601,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z6514,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z255,Z3550,Z7386,Z255⟩,⟨Z1096,(R (R Z4734 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1824,Z5986,Z1824,Z1824⟩,⟨(R u49 Z2527 49),Z6676,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z501,Z3758,(R Z7524 u108 108),Z501⟩,⟨(R u93 Z1286 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z6154,Z1974,Z1974⟩,⟨Z2779,Z6844,Z2779,Z2779⟩⟩,⟨⟨Z587,(R (R Z4016 u8 8) u72 72),Z7695,Z587⟩,⟨Z1445,Z5117,Z1445,Z1445⟩,⟨Z2197,(R Z6342 u80 80),Z2197,Z2197⟩,⟨Z2990,(R Z7046 u108 108),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,(R Z7273 u108 108),(R u1 Z89 1)⟩,⟨Z936,Z4388,Z936,Z936⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5679 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6556,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z298,Z3595,(R Z7429 u80 80),Z298⟩,⟨Z1137,(R (R Z4755 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨Z2575,Z6739,Z2575,Z2575⟩⟩,⟨⟨Z524,Z3841,(R Z7548 u108 108),Z524⟩,⟨Z1347,(R (R Z4854 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u39 Z2031 39),Z6204,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6870,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4051,(R Z7734 u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1472 29),Z5229,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2237 u108 108),Z6404,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7077 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,(R Z7305 u80 80),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z4516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1734,(R Z5760 u127 127),Z1734,Z1734⟩,⟨(R (R Z2483 u80 80) u108 108),Z6594,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z406,Z3652,(R Z7450 u80 80),Z406⟩,⟨Z1167,(R (R Z4775 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6070,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),(R Z6772 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,Z3879,Z7618,Z550⟩,⟨Z1377,(R (R Z4889 u8 8) u72 72),Z1377,Z1377⟩,⟨(R u45 Z2095 45),Z6258,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6927,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4099,(R Z7769 u108 108),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5276 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7130 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3183,Z7143,(R u1 Z5 1)⟩,⟨Z729,Z4132,(R Z7777 u108 108),Z729⟩,⟨(R u29 Z1502 29),Z5420,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6454,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z141,Z3462,Z7322,Z141⟩,⟨(R u84 Z1023 84),Z4536,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1751,(R Z5788 u127 127),Z1751,Z1751⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3680,(R Z7456 u80 80),(R u65 Z440 65)⟩,⟨Z1180,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1180,Z1180⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2628,(R Z6783 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z559,Z3885,Z7637,Z559⟩,⟨Z1391,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1391,Z1391⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6941 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u56 Z3279 56) 64),(R (R Z7195 u80 80) u108 108),(R u65 Z30 65)⟩,⟨Z789,Z4198,(R Z7818 u108 108),Z789⟩,⟨(R u93 Z1535 93),(R Z5531 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3503,Z7362,(R Z189 u72 72)⟩,⟨(R u84 Z1039 84),(R Z4619 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1812 u103 103),Z5960,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6646 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z485,Z3726,(R Z7486 u80 80),Z485⟩,⟨(R u56 Z1210 56),(R (R Z4817 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨Z2734,(R Z6822 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z575,(R (R Z3996 u8 8) u72 72),(R Z7670 u108 108),Z575⟩,⟨Z1416,Z5010,Z1416,Z1416⟩,⟨Z2179,(R Z6310 u80 80),Z2179,Z2179⟩,⟨(R Z2970 u60 60),(R Z7009 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7249,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R Z4251 u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),Z5611,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z281,Z3575,(R (R Z7404 u80 80) u108 108),Z281⟩,⟨Z1108,(R (R Z4740 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1829,Z5996,Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6683,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z508,Z3767,Z7534,Z508⟩,⟨Z1307,(R (R Z4839 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z6178,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2784 u120 120),Z6852,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z599,(R (R Z4027 u8 8) u72 72),Z7701,Z599⟩,⟨(R u84 Z1450 84),Z5148,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2211,Z6358,Z2211,Z2211⟩,⟨Z3015,(R Z7061 u108 108),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3410,(R Z7293 u80 80),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z4431,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z6570,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u39 Z318 39),Z3620,(R Z7436 u80 80),(R u39 Z318 39)⟩,⟨Z1143,(R (R Z4761 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6753,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,Z3854,(R Z7581 u108 108),Z536⟩,⟨Z1355,(R (R Z4863 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2041,Z6214,Z2041,Z2041⟩,⟨(R u56 Z2841 56),(R Z6886 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z671,Z4071,Z7742,Z671⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2243,Z6416,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z7086,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3208 u128 128),(R Z7154 u108 108),(R u1 Z18 1)⟩,⟨Z750,Z4143,Z7783,Z750⟩,⟨(R u29 Z1507 29),Z5462,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6462,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3467,(R Z7336 u108 108),(R Z163 u8 8)⟩,⟨(R u84 Z1027 84),Z4553,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1759,(R Z5862 u127 127),Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z6616,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3688,(R Z7463 u80 80),(R u65 Z452 65)⟩,⟨Z1187,(R (R Z4802 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1937,Z6088,Z1937,Z1937⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6788 u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z563,(R (R Z3975 u8 8) u72 72),Z7646,Z563⟩,⟨Z1402,Z4911,Z1402,Z1402⟩,⟨Z2147,Z6278,Z2147,Z2147⟩,⟨(R u113 Z2921 113),(R Z6952 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7199 u80 80),Z35⟩,⟨(R Z798 u8 8),Z4210,(R Z7824 u108 108),(R Z798 u8 8)⟩,⟨(R u29 Z1556 29),(R Z5550 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6498,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3528,Z7373,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5968,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6658,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z491,Z3733,Z7504,Z491⟩,⟨Z1229,(R (R Z4824 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1964,Z6134,Z1964,Z1964⟩,⟨(R u56 Z2750 56),(R Z6832 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z579,(R (R Z4008 u8 8) u72 72),Z7678,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z5019,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2184 u108 108),(R Z6318 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2976 124),(R Z7017 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R Z7258 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z4330,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1623,(R Z5637 u127 127),Z1623,Z1623⟩,⟨(R u109 Z2364 109),(R Z6542 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3583,(R Z7419 u80 80),Z291⟩,⟨Z1118,(R (R Z4745 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3794,Z7540,Z512⟩,⟨Z1321,(R (R Z4844 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u39 Z1994 39),Z6188,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6857,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4032 u8 8) u72 72),Z7707,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5155,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2230,Z6370,Z2230,Z2230⟩,⟨(R Z3022 u60 60),(R Z7068 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R Z7297 u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z4471,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6578,Z2435,Z2435⟩⟩,⟨⟨Z343,Z3639,(R Z7440 u80 80),Z343⟩,⟨Z1147,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1147,Z1147⟩,⟨Z1863,Z6050,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,Z3861,Z7595,Z542⟩,⟨Z1360,(R (R Z4871 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2067,Z6242,Z2067,Z2067⟩,⟨(R u56 Z2846 56),(R Z6894 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z693,Z4082,(R Z7750 u108 108),Z693⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2249,(R Z6424 u108 108),Z2249,Z2249⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7100 u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R Z7173 u80 80),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z4155,Z7788,(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5474,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6470,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3489,(R Z7346 u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),Z4568,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1763,Z5899,Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z6630 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z466,Z3712,(R (R Z7470 u80 80) u108 108),Z466⟩,⟨Z1196,(R (R Z4807 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6797,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z567,(R (R Z3980 u8 8) u72 72),Z7655,Z567⟩,⟨Z1407,Z4954,Z1407,Z1407⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z6984,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,Z7207,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4219,Z7835,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5586 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R Z6508 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R Z7379 u108 108),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R Z4692 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6666,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z3739,(R Z7515 u108 108),Z497⟩,⟨(R u29 Z1255 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨Z2770,(R Z6841 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z583,(R (R Z4013 u8 8) u72 72),(R Z7690 u108 108),Z583⟩,⟨(R u84 Z1441 84),Z5067,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2189,(R Z6328 u80 80),Z2189,Z2189⟩,⟨(R u124 Z2985 124),Z7037,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,(R Z7265 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z4382,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1627,Z5666,Z1627,Z1627⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6550,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3591,(R Z7426 u80 80),(R Z295 u72 72)⟩,⟨Z1131,(R (R Z4751 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6726,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z3823,Z7544,Z518⟩,⟨Z1328,(R (R Z4850 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u39 Z2001 39),Z6198,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2803 39),(R Z6865 u108 108),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z7716 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1458 124),Z5213,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2234,Z6382,Z2234,Z2234⟩,⟨(R u124 Z3029 124),(R Z7073 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,(R Z7301 u80 80),(R u65 Z118 65)⟩,⟨Z988,Z4507,Z988,Z988⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨(R u64 Z2455 64),Z6586,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3647,(R (R Z7446 u80 80) u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1158,(R (R Z4772 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1868 u108 108),Z6062,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2605 113),Z6768,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z3876,(R Z7612 u108 108),Z546⟩,⟨Z1369,(R (R Z4884 u8 8) u72 72),Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u120 120),Z6252,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6912,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z714,Z4094,Z7757,Z714⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2257,Z6432,Z2257,Z2257⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7121 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u56 Z3272 56) 64),(R Z7191 u80 80),(R u65 Z26 65)⟩,⟨Z781,Z4183,(R Z7798 u108 108),Z781⟩,⟨(R u93 Z1531 93),Z5522,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3496,Z7353,(R u84 Z181 84)⟩,⟨(R u84 Z1035 84),(R Z4588 u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1789,Z5942,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R Z6638 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z478,Z3719,(R Z7477 u80 80),Z478⟩,⟨Z1200,(R (R Z4813 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1948,(R Z6110 u80 80),Z1948,Z1948⟩,⟨(R u113 Z2714 113),Z6809,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z571,(R (R Z3990 u8 8) u72 72),Z7661,Z571⟩,⟨Z1411,Z4981,Z1411,Z1411⟩,⟨Z2160,(R Z6302 u80 80),Z2160,Z2160⟩,⟨Z2965,Z6995,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,Z7243,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6516,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3564,Z7390,Z267⟩,⟨Z1101,(R (R Z4736 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6678,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z503,Z3759,Z7525,Z503⟩,⟨(R u93 Z1287 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,Z6155,Z1975,Z1975⟩,⟨Z2780,Z6848,Z2780,Z2780⟩⟩,⟨⟨Z588,(R (R Z4022 u8 8) u72 72),Z7697,Z588⟩,⟨(R u124 Z1446 124),(R Z5137 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2198,(R Z6343 u80 80),Z2198,Z2198⟩,⟨Z2991,Z7049,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R Z7274 u108 108),(R u1 Z90 1)⟩,⟨Z954,Z4395,Z954,Z954⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5697 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2394 45),Z6558,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3596,(R Z7430 u80 80),(R Z299 u72 72)⟩,⟨Z1138,(R (R Z4756 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1847,Z6022,Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z6741 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,Z3843,(R Z7550 u108 108),Z528⟩,⟨Z1348,(R (R Z4857 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u39 Z2032 39),(R Z6206 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6874,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4052,Z7735,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5234 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2238 u108 108),Z6408,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3051 u127 127),(R Z7078 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,Z7311,(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z4520,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1735,Z5772,Z1735,Z1735⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6596,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3671,(R Z7451 u80 80),(R u1 Z408 1)⟩,⟨Z1170,(R (R Z4777 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6071,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2615 113),Z6773,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,Z3881,Z7625,Z551⟩,⟨Z1380,(R (R Z4892 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z6260,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2856 56),(R Z6932 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z720 u80 80),Z4115,Z7770,(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2268 u60 60),Z6442,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7131,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3205 u128 128),Z7148,(R u1 Z7 1)⟩,⟨Z745,Z4134,(R Z7778 u108 108),Z745⟩,⟨(R u29 Z1503 29),(R Z5442 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2306 45),Z6456,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z150,Z3463,Z7323,Z150⟩,⟨(R u84 Z1024 84),Z4547,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1755,(R Z5816 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6610,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3682,(R Z7459 u80 80),(R u65 Z441 65)⟩,⟨Z1181,(R (R Z4799 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1928,Z6082,Z1928,Z1928⟩,⟨(R u56 Z2634 56),(R Z6784 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z560,Z3886,Z7643,Z560⟩,⟨Z1394,Z4904,Z1394,Z1394⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨Z2893,(R Z6944 u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3280 64),(R Z7196 u80 80),(R u65 Z31 65)⟩,⟨Z790,Z4203,(R Z7819 u108 108),Z790⟩,⟨(R u93 Z1536 93),(R Z5541 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6488,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3505,(R Z7363 u108 108),Z194⟩,⟨(R u84 Z1040 84),Z4651,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1813 u103 103),Z5962,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6648 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z486,Z3729,Z7492,Z486⟩,⟨(R u56 Z1216 56),(R (R Z4819 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1961,Z6124,Z1961,Z1961⟩,⟨Z2744,Z6823,Z2744,Z2744⟩⟩,⟨⟨Z576,(R (R Z3998 u8 8) u72 72),(R Z7671 u108 108),Z576⟩,⟨Z1419,(R Z5011 u127 127),Z1419,Z1419⟩,⟨Z2180,(R Z6312 u80 80),Z2180,Z2180⟩,⟨(R Z2972 u60 60),Z7012,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,(R Z7250 u108 108),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),Z4314,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1604 u127 127),Z5615,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2361 109),Z6534,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z282,Z3578,(R Z7409 u80 80),Z282⟩,⟨Z1111,(R (R Z4741 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1830,Z5998,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6684,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z509,Z3773,Z7535,Z509⟩,⟨Z1309,(R (R Z4840 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u39 Z1986 39),Z6182,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2785,Z6853,Z2785,Z2785⟩⟩,⟨⟨Z605,(R (R Z4028 u8 8) u72 72),Z7703,Z605⟩,⟨Z1451,Z5150,Z1451,Z1451⟩,⟨Z2212,Z6362,Z2212,Z2212⟩,⟨Z3018,Z7063,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R Z7294 u80 80),(R u1 Z101 1)⟩,⟨Z962,Z4444,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5716 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6572,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u39 Z320 39),Z3632,(R (R Z7437 u80 80) u108 108),(R u39 Z320 39)⟩,⟨Z1144,(R (R Z4762 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1856,Z6038,Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6755,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z537,Z3855,Z7588,Z537⟩,⟨Z1356,(R (R Z4866 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u56 Z2042 56),Z6218,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6887,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z682,Z4075,Z7743,Z682⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,Z6418,Z2244,Z2244⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7087,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R Z7156 u108 108),(R u65 Z19 65)⟩,⟨Z768,Z4147,Z7784,Z768⟩,⟨(R u29 Z1508 29),(R Z5463 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6464,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3471,Z7341,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1028 84),Z4555,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1760,(R Z5868 u127 127),Z1760,Z1760⟩,⟨(R u49 Z2497 49),Z6618,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z455,Z3707,(R Z7466 u80 80),Z455⟩,⟨Z1192,(R (R Z4803 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1939,Z6090,Z1939,Z1939⟩,⟨(R u84 Z2664 84),(R Z6789 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z564,(R (R Z3976 u8 8) u72 72),Z7648,Z564⟩,⟨Z1403,Z4925,Z1403,Z1403⟩,⟨Z2150,Z6280,Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z6973,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R Z7200 u80 80),(R u1 Z36 1)⟩,⟨(R Z799 u8 8),Z4211,(R Z7825 u108 108),(R Z799 u8 8)⟩,⟨(R u29 Z1564 29),(R Z5571 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6500,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,Z7375,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R Z4671 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5970 u80 80),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6660,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z492,Z3735,(R Z7505 u108 108),Z492⟩,⟨(R u84 Z1232 84),(R (R (R Z4825 u8 8) u72 72) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨Z2754,Z6834,Z2754,Z2754⟩⟩,⟨⟨Z580,(R (R Z4010 u8 8) u72 72),Z7680,Z580⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5020 u127 127),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2185 u108 108),(R (R Z6322 u80 80) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,(R Z7018 u108 108),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3366,Z7259,(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4334,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u64 Z1624 64),(R Z5652 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2365 109),(R Z6544 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z292,Z3585,(R Z7421 u80 80),Z292⟩,⟨Z1119,(R (R Z4746 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6721,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z513,Z3797,Z7541,Z513⟩,⟨Z1322,(R (R Z4847 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u39 Z1996 39),Z6190,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6858,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4042 u8 8) u72 72),(R Z7712 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),(R Z5156 u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2231,Z6372,Z2231,Z2231⟩,⟨(R Z3023 u60 60),(R Z7069 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3428,(R Z7298 u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z971 84),Z4475,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5737 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),Z6580,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z347 u72 72),Z3641,(R Z7442 u80 80),(R Z347 u72 72)⟩,⟨Z1148,(R (R Z4769 u8 8) u72 72),Z1148,Z1148⟩,⟨(R Z1865 u108 108),Z6052,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2602 113),(R Z6764 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,Z3866,(R Z7598 u108 108),Z543⟩,⟨Z1362,(R (R Z4874 u8 8) u72 72),Z1362,Z1362⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6244,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2847 56),Z6901,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z694,Z4083,(R Z7751 u108 108),Z694⟩,⟨(R u93 Z1491 93),Z5262,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,Z6426,Z2251,Z2251⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7110,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u56 Z3266 56) 64),Z7177,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z4156,Z7789,(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z5479,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6472,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3491,Z7348,(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),Z4583,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1765,Z5902,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z6632 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3715,(R (R Z7471 u80 80) u108 108),Z471⟩,⟨Z1197,(R (R Z4808 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1945,Z6102,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6798,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,(R (R Z3982 u8 8) u72 72),Z7656,Z568⟩,⟨Z1408,Z4955,Z1408,Z1408⟩,⟨Z2157,(R Z6294 u80 80),Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z6987,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R Z7231 u108 108),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4220,Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5597 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z6510,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z244,Z3542,(R Z7380 u108 108),Z244⟩,⟨Z1091,(R Z4731 u127 127),Z1091,Z1091⟩,⟨Z1822,Z5982,Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z3741,Z7522,Z498⟩,⟨(R u29 Z1266 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨Z2777,Z6842,Z2777,Z2777⟩⟩,⟨⟨Z584,(R (R Z4014 u8 8) u72 72),Z7691,Z584⟩,⟨(R u124 Z1443 124),(R Z5072 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2191,(R Z6330 u80 80),Z2191,Z2191⟩,⟨(R u124 Z2986 124),Z7039,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z87,Z3376,Z7266,Z87⟩,⟨(R u84 Z925 84),Z4383,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1653 u80 80),Z5670,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2385 45),Z6552,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3593,(R (R Z7427 u80 80) u108 108),(R Z296 u72 72)⟩,⟨Z1133,(R (R Z4753 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R Z6733 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z3830,(R Z7546 u108 108),Z519⟩,⟨Z1330,(R (R Z4852 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u39 Z2003 39),Z6200,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2807 39),(R Z6867 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4047 u8 8) u72 72) u127 127),Z7725,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5220,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨(R u124 Z3033 124),(R Z7074 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,(R Z7302 u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),Z4514,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1729,(R Z5746 u127 127),Z1729,Z1729⟩,⟨Z2457,Z6588,Z2457,Z2457⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3649,(R Z7447 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1160,(R (R Z4773 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1869 u108 108),Z6066,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,Z3877,(R Z7613 u108 108),Z547⟩,⟨Z1370,(R (R Z4887 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6254,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2852 56),Z6921,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z715,Z4095,Z7760,Z715⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2263 u60 60),Z6434,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7124,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u56 Z3273 56) 64),(R Z7192 u80 80),(R u65 Z27 65)⟩,⟨Z783,(R Z4187 u127 127),(R Z7801 u108 108),Z783⟩,⟨(R u93 Z1532 93),Z5523,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6480,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3498,(R Z7355 u108 108),Z182⟩,⟨(R u84 Z1036 84),Z4599,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u113 Z2512 113),(R Z6640 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z481,Z3721,(R Z7479 u80 80),Z481⟩,⟨Z1201,(R (R Z4814 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1950,Z6114,Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6813,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z572,(R (R Z3991 u8 8) u72 72),(R Z7667 u108 108),Z572⟩,⟨Z1412,Z4993,Z1412,Z1412⟩,⟨Z2162,(R Z6304 u80 80),Z2162,Z2162⟩,⟨(R Z2967 u60 60),(R Z7002 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,Z7244,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5606,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z6518,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3566,(R Z7399 u80 80),(R Z268 u8 8)⟩,⟨Z1102,(R (R Z4737 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1826,Z5990,Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z6680,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z504,Z3761,Z7531,Z504⟩,⟨(R u93 Z1292 93),(R (R Z4836 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,Z6156,Z1976,Z1976⟩,⟨(R Z2781 u120 120),(R Z6849 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z591,(R (R Z4023 u8 8) u72 72),(R Z7698 u108 108),Z591⟩,⟨(R u84 Z1447 84),Z5138,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2199,(R Z6344 u80 80),Z2199,Z2199⟩,⟨Z2997,Z7054,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R Z7275 u108 108),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),(R Z4420 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5707 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2395 45),Z6560,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z300,Z3613,(R Z7432 u80 80),Z300⟩,⟨Z1139,(R (R Z4757 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1848,Z6024,Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6744,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3847,Z7553,Z531⟩,⟨Z1349,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1349,Z1349⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6208 u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6875,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4054,Z7736,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),Z5236,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2239 u108 108),Z6410,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7080 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3456,Z7312,(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z4527,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1736,(R Z5773 u127 127),Z1736,Z1736⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6602 u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z3672,(R Z7453 u80 80),(R u1 Z415 1)⟩,⟨Z1172,(R (R Z4778 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R Z6074 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,Z3882,Z7633,Z555⟩,⟨Z1381,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1381,Z1381⟩,⟨(R u109 Z2116 109),Z6262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6934 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4119 u127 127),Z7771,(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5297 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7138 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3206 u128 128),(R Z7152 u108 108),(R u1 Z9 1)⟩,⟨Z747,Z4136,(R Z7779 u108 108),Z747⟩,⟨(R u29 Z1505 29),Z5443,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6458,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z156,Z3464,(R Z7325 u108 108),Z156⟩,⟨(R u84 Z1025 84),Z4548,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1756,(R Z5842 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z6612,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3683,(R (R Z7461 u80 80) u108 108),(R u65 Z446 65)⟩,⟨Z1182,(R (R Z4800 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1931,Z6084,Z1931,Z1931⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6786 u80 80) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z561,Z3935,Z7644,Z561⟩,⟨Z1396,Z4909,Z1396,Z1396⟩,⟨Z2138,Z6274,Z2138,Z2138⟩,⟨(R u49 Z2895 49),Z6950,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z3284 56) 64),(R Z7197 u80 80),(R u65 Z32 65)⟩,⟨Z793,Z4206,(R Z7821 u108 108),Z793⟩,⟨Z1552,Z5544,Z1552,Z1552⟩,⟨(R u45 Z2330 45),Z6494,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,Z7364,(R u1 Z195 1)⟩,⟨(R u84 Z1041 84),Z4652,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1814 u103 103),Z5964,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6654,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3730,Z7493,Z488⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4820 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨(R u56 Z2748 56),Z6829,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z577,(R (R Z4006 u8 8) u72 72),Z7673,Z577⟩,⟨Z1425,Z5014,Z1425,Z1425⟩,⟨Z2182,(R Z6314 u80 80),Z2182,Z2182⟩,⟨(R u124 Z2973 124),Z7014,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3355,Z7251,(R u65 Z65 65)⟩,⟨(R Z906 u20 20),Z4316,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,(R Z5616 u127 127),Z1606,Z1606⟩,⟨(R u109 Z2362 109),Z6536,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z283,Z3581,(R Z7411 u80 80),Z283⟩,⟨Z1112,(R (R Z4742 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1831,(R Z6002 u108 108),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z510,Z3774,Z7537,Z510⟩,⟨Z1315,(R (R Z4842 u8 8) u72 72),Z1315,Z1315⟩,⟨(R u39 Z1987 39),Z6184,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2786 u120 120),Z6854,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4030 u8 8) u72 72),(R Z7705 u108 108),(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z5151,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2215,Z6366,Z2215,Z2215⟩,⟨(R Z3020 u60 60),Z7064,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R Z7295 u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),(R Z4467 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5724 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),(R Z6574 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3633,(R Z7438 u80 80),(R Z321 u8 8)⟩,⟨Z1145,(R (R Z4763 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1857,(R Z6042 u80 80),Z1857,Z1857⟩,⟨(R u49 Z2589 49),Z6756,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,Z3856,(R Z7590 u108 108),Z539⟩,⟨Z1357,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z6220,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2844 56),Z6892,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z688,Z4079,(R Z7748 u108 108),Z688⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2246,Z6420,Z2246,Z2246⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7088 u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3216 64),Z7165,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4150,Z7785,(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),Z5466,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),(R Z6466 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3472,Z7344,(R Z165 u20 20)⟩,⟨(R u84 Z1029 84),Z4556,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1761,Z5874,Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6620,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3708,(R (R Z7468 u80 80) u108 108),Z459⟩,⟨Z1193,(R (R Z4804 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1940,Z6092,Z1940,Z1940⟩,⟨(R u124 Z2668 124),(R Z6791 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z565,(R (R Z3978 u8 8) u72 72),(R Z7653 u108 108),Z565⟩,⟨Z1405,Z4927,Z1405,Z1405⟩,⟨Z2151,Z6284,Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z6975 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z7204,(R u1 Z37 1)⟩,⟨(R Z802 u8 8),Z4214,Z7833,(R Z802 u8 8)⟩,⟨(R u29 Z1565 29),(R Z5576 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2334 45),Z6502,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3536,(R Z7377 u108 108),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5974,Z1819,Z1819⟩,⟨Z2522,Z6662,Z2522,Z2522⟩⟩,⟨⟨Z495,Z3737,Z7513,Z495⟩,⟨(R u84 Z1238 84),(R (R Z4826 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1967,(R Z6142 u108 108),Z1967,Z1967⟩,⟨Z2768,Z6839,Z2768,Z2768⟩⟩,⟨⟨Z581,(R (R Z4011 u8 8) u72 72),Z7688,Z581⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5056 u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2186 u108 108),(R (R Z6324 u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2983 124),Z7027,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3372,Z7260,(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4336,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1625 64),Z5657,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2382,Z6546,Z2382,Z2382⟩⟩,⟨⟨Z293,Z3586,(R Z7424 u80 80),Z293⟩,⟨Z1125,(R (R Z4749 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,⟨(R u113 Z2554 113),Z6722,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z515,Z3799,Z7542,Z515⟩,⟨Z1323,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1323,Z1323⟩,⟨(R u39 Z1998 39),Z6192,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2796 56),(R Z6863 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4043 u8 8) u72 72),(R Z7713 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1456 84),(R Z5192 u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2232,(R Z6374 u108 108),Z2232,Z2232⟩,⟨(R Z3024 u60 60),(R Z7070 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3430,(R Z7299 u80 80),(R u65 Z116 65)⟩,⟨(R u84 Z972 84),Z4476,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2453,Z6582,Z2453,Z2453⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,(R Z7444 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1154,(R (R Z4770 u8 8) u72 72),Z1154,Z1154⟩,⟨(R Z1866 u108 108),Z6054,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2603 113),Z6766,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,Z3868,Z7599,Z544⟩,⟨Z1365,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1365,Z1365⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6246,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6906,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z695,Z4087,(R Z7752 u108 108),Z695⟩,⟨(R u93 Z1492 93),Z5266,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨Z3105,(R Z7111 u108 108),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3267 64),Z7180,(R u65 Z24 65)⟩,⟨Z778,Z4163,Z7791,Z778⟩,⟨(R u93 Z1529 93),(R Z5520 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6474,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3493,Z7349,Z176⟩,⟨(R u84 Z1033 84),Z4584,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u39 Z1770 39),Z5935,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),(R Z6634 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z472,Z3716,(R (R Z7472 u80 80) u108 108),Z472⟩,⟨Z1198,(R (R Z4811 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1946,Z6104,Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z569,(R (R Z3983 u8 8) u72 72),Z7658,Z569⟩,⟨Z1409,Z4957,Z1409,Z1409⟩,⟨Z2158,(R Z6298 u80 80),Z2158,Z2158⟩,⟨Z2942,Z6992,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,Z7239,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4226,Z7846,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z5599,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2338 45),Z6512,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3547,Z7383,Z247⟩,⟨Z1095,(R (R Z4733 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1823,Z5984,Z1823,Z1823⟩,⟨(R u49 Z2526 49),Z6674,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3756,Z7523,Z499⟩,⟨(R u93 Z1281 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,Z6150,Z1973,Z1973⟩,⟨Z2778,Z6843,Z2778,Z2778⟩⟩,⟨⟨Z585,(R (R Z4015 u8 8) u72 72),Z7692,Z585⟩,⟨(R u84 Z1444 84),Z5093,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2192,(R Z6341 u80 80),Z2192,Z2192⟩,⟨(R u124 Z2988 124),Z7042,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R Z7272 u108 108),Z88⟩,⟨Z934,Z4386,Z934,Z934⟩,⟨(R Z1654 u128 128),(R Z5671 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2386 45),Z6554,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3594,(R Z7428 u80 80),(R Z297 u72 72)⟩,⟨Z1134,(R (R Z4754 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1840,Z6018,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z3837,(R Z7547 u108 108),Z522⟩,⟨Z1343,(R (R Z4853 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6869,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4048 u8 8) u72 72) u127 127),Z7733,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1468 29),(R Z5221 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),Z6402,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3034 124),(R (R Z7075 u80 80) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R Z7303 u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),Z4515,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1733,(R Z5752 u127 127),Z1733,Z1733⟩,⟨(R (R Z2482 u108 108) u128 128),Z6592,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3651,(R Z7448 u80 80),(R Z352 u103 103)⟩,⟨Z1165,(R (R Z4774 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1870 u108 108),Z6068,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2613 113),Z6771,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,Z3878,(R Z7614 u108 108),Z548⟩,⟨Z1374,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1374,Z1374⟩,⟨(R u45 Z2090 45),Z6256,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2853 56),(R Z6925 u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4096,Z7761,(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5275,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2266 u60 60),Z6436,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7128,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3274 64),(R Z7193 u80 80),(R u65 Z28 65)⟩,⟨Z784,Z4194,Z7803,Z784⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6482,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3500,Z7356,(R u84 Z183 84)⟩,⟨(R u84 Z1037 84),Z4604,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1801,Z5956,Z1801,Z1801⟩,⟨(R u113 Z2513 113),(R Z6642 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z482,Z3722,(R Z7481 u80 80),Z482⟩,⟨Z1203,(R (R Z4815 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z6819,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z573,(R (R Z3992 u8 8) u72 72),(R Z7668 u108 108),Z573⟩,⟨Z1413,Z5002,Z1413,Z1413⟩,⟨Z2170,(R Z6306 u80 80),Z2170,Z2170⟩,⟨(R Z2968 u60 60),Z7003,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7246,(R u1 Z45 1)⟩,⟨Z883,Z4247,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5607 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2358 109),Z6520,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3572,(R Z7402 u80 80),(R Z269 u8 8)⟩,⟨Z1106,(R (R Z4738 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1827,Z5992,Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6681,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z506,Z3763,(R Z7532 u108 108),Z506⟩,⟨(R u93 Z1293 93),(R (R (R Z4837 u8 8) u72 72) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1981 39),Z6162,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2782 u120 120),Z6850,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z593,(R (R Z4024 u8 8) u72 72),Z7699,Z593⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5146,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨Z2999,Z7057,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3405,Z7278,(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z4422,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5708,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6562,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z314,Z3614,(R Z7434 u80 80),Z314⟩,⟨Z1140,(R (R Z4758 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z6748,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z533,Z3848,Z7559,Z533⟩,⟨Z1353,(R (R Z4859 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6210,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6876,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4055,Z7737,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5237,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u108 108),Z6412,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3082 124),Z7083,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3458,(R Z7313 u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z4530,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1737,Z5774,Z1737,Z1737⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6604 u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z429,Z3674,(R (R Z7454 u80 80) u108 108),Z429⟩,⟨Z1177,(R (R Z4779 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R Z6076 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6775,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,Z3883,Z7634,Z556⟩,⟨Z1383,(R (R Z4896 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2121 109),(R Z6266 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6936 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z722,Z4122,Z7774,Z722⟩,⟨Z1500,(R Z5302 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z6450,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7139,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39645 ok39645)
