import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s32156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 131954482479200) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 1144024264971190336) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478765) (lf 8560226076996030562318) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 40133315338247) (lf 3482023) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466419) (lf 963880277192015888) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 1130504670667014152) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 9076843001849941131286) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 7822338316140471222316) (lf 1515703) (lf 1515703)) (node (lf 5973401685) (lf 1130531063107223622) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 891820490170613828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 116553870237760) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9297978767246163886132) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 96766419206156) (lf 1990819) (lf 1990819)) (node (lf 141304291885296) (lf 1062957271447437380) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 94562295316496) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 131948912312384) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 828759098391986196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 117654187327504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1130534357884059662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014896) (lf 882795692824231972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117110136283283) (lf 810743601377476654) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 9298239971626505338924) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 140754334629998) (lf 1810635) (lf 1810635)) (node (lf 7986815033) (lf 140751448440912) (lf 7986815033) (lf 7986815033))) (node (node (lf 99517413499013) (lf 139648916504640) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7896161325630509187124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1153051256375050252) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 1107999865461997648) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 95663954444304) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 9298113888429124780108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 7674584207470803320854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 100066497314832) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 8855220876281263800364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 96768164036646) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238822162438) (lf 900818892459933748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 954858784151830574) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 140749300629512) (lf 14832804045) (lf 14832804045)) (node (lf 2089211) (lf 140753998577782) (lf 2089211) (lf 2089211))) (node (node (lf 11879637157) (lf 954875276826345539) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 918834384642506806) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 792724803412082702) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 140753863868504) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 954863182198259728) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 1144030862041153620) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 1107982275423682582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95667109314694) (lf 117660831105040) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 819749696624312364) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104419007622332438) (lf 1130512370469748792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1103514964915290292) (lf 936839987864404006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1515657) (lf 963870381587324982) (lf 1515657) (lf 1515657)) (node (lf 17114325175) (lf 954858784957300782) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 9002947931467330224136) (lf 827427) (lf 827427)) (node (lf 9335178535360133824700) (lf 1153049060304551992) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637881009) (lf 116561319559252) (lf 15637881009) (lf 15637881009)) (node (lf 57730333810761) (lf 9298077847537477845046) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145189) (lf 7231952417295469838350) (lf 16175145189) (lf 16175145189)) (lf 3162407)))) (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 138551552344160) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 1080976068271767616) (lf 876619) (lf 876619)) (node (lf 68727060930605) (lf 1098956382189322254) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1188989885118226438) (lf 3408249) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12148170899) (lf 1144024264971190288) (lf 12148170899) (lf 12148170899)) (node (lf 16107839692) (lf 1130531058946473992) (lf 16107839692) (lf 16107839692)) (node (lf 132507191877809) (lf 6789149506826970382372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 107213926957100) (lf 46732801122323) (lf 46732801122323)) (node (lf 499755) (lf 9371864818334892130348) (lf 499755) (lf 499755)) (node (lf 53332287332425) (lf 140754334302278) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 1098986073030033476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 117653516083264) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 963869282075672628) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 828739303156154380) (lf 7047258181) (lf 7047258181)) (node (lf 17249042672) (lf 9076861041537218084932) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 963864884028997648) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 1144046255204073536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1107982275289464852) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 909820592747806859) (lf 3441023) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 99517816152213) (lf 131948912312336) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 137998642118676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 8560226089090658467876) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 95662008434734) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 7822230230848925761582) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 792711608869699592) (lf 2056415) (lf 2056415)) (node (lf 7852466233) (lf 134152230699096) (lf 7852466233) (lf 7852466233))) (node (node (lf 10846928735012479320070) (lf 954873083104755784) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 666610816082149390) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 9076861048134287851600) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 819754091852234768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436432399) (lf 9298122895628379537484) (lf 5436432399) (lf 5436432399)) (node (lf 7449960495) (lf 747680007421476886) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758734477) (lf 13086752784) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 1130537658029604902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300533) (lf 140749300875302) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642887) (lf 963869282075697204) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1135002771931004974) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1153022668803866632) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 1153029269094957112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416589991) (lf 112156629106755) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 1080963973643763766) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 747675609374965774) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1153056760107286632) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 1135007169977434128) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 1080981565830070358) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 8560117995003019984918) (lf 1974385) (lf 1974385))) (node (node (lf 11678113926) (lf 13087014928) (lf 11678113926) (lf 11678113926)) (node (lf 9076653869361651925158) (lf 900814488306450476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1130533261190987832) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800691) (lf 140748629147686) (lf 8523800691) (lf 8523800691))) (node (node (lf 1810581) (lf 1080971125167358006) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702584) (lf 8855401021365870575662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 140746615881736) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529086) (lf 1153052358839484472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1044936280432230564) (lf 1144030864524427348) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455614661) (lf 8855401025763917086774) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 8560117990604973473806) (lf 7449976939) (lf 7449976939)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 116554675683392) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 1153051256509267982) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 8929043885775664726162) (lf 1080976068271767568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 936845490522816548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039680132456466) (lf 963864884029186092) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007679) (lf 9371900847131911159852) (lf 1007679) (lf 1007679)) (node (lf 12691792317210438565960) (lf 138004682096728) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280234678) (lf 1044943977013116998) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10773132750418740527108) (lf 6442999872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 1144013269854847028) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 9002893890470824935436) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 1153035867104346182) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1144008871808172048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 954873078608461896) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1153029266679037972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740152582149) (lf 94568939094032) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702591025301) (lf 1144046255204073488) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 138000521674774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 9076734923155465437220) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 95668451147822) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1126021967398977738) (lf 7305586267904576503816) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1693418338862694456) (lf 1108013063494090856) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 11745419399) (lf 963880284506996808) (lf 11745419399) (lf 11745419399)) (node (lf 118210990497927) (lf 9371909858729212428340) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 6789077437138304417806) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 1153056758496673872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 963869282075574288) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449698375) (lf 1144026463994642508) (lf 7449698375) (lf 7449698375)) (node (lf 132507192090799) (lf 1153012774138593302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973575) (lf 112161125400592) (lf 1140973575) (lf 1140973575)) (node (lf 34638307581975) (lf 810742497369554988) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254343) (lf 138001864065092) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 9002839861568947552294) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237141) (lf 1135006073083625524) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 9298059828740921819182) (lf 8523358271) (lf 8523358271)) (node (lf 53332555800657) (lf 8560172030501967134728) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852565098911132447113276) (lf 8707800052675719594040) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637733513) (lf 1080976068271767619) (lf 15637733513) (lf 15637733513)) (node (lf 48933166964745) (lf 900819987475267638) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 828759097989333006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 1153055660998295662) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 116553870213136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 9372026971011221946454) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 1153029266813255702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 44531361882121) (lf 138546786885648) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 94564442964012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 140754334187576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800631) (lf 891813893100847160) (lf 8523800631) (lf 8523800631))) (node (node (lf 157234323701774) (lf 109955995140131) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223011896) (lf 1144009971320225838) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 1153051256106614792) (lf 1925351) (lf 1925351)) (node (lf 141304358887615) (lf 7674737355146901635140) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1044936280432214152) (lf 1080981565829988419) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147913) (lf 1135007169977778230) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 7674728318260832927758) (lf 15906726091) (lf 15906726091)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 1144052856904466556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551710789) (lf 117654187327552) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 1153056754067488782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 116554675683344) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 1130512367651176462) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314353) (lf 140749300858916) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 9371909854331165917228) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 1044949474571255888) (lf 7986913385) (lf 7986913385))) (node (node (lf 12148121765) (lf 138546787123235) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 918833286473154612) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 1098955282677694476) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1044949469739286608) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 900815587817930768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1144024264971386952) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 140747421188116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797105876965343236) (lf 95662008287248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857885867424759972) (lf 783720897457799212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1130538756467507222) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1153055656032239652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 819754099167117364) (lf 5838659603) (lf 5838659603)) (node (lf 8389107765) (lf 8855256906177794457646) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 936845488643768328) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 140753327489132) (lf 1040507) (lf 1040507))) (node (node (lf 15503515783) (lf 1135017070347386952) (lf 15503515783) (lf 15503515783)) (node (lf 1035937878814244998) (lf 9298239976024551850036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 7674584203072756809742) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 140753326932056) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 1144013269854748688) (lf 97318524477583) (lf 97318524477583)) (node (lf 1504262754050588686) (lf 8855401042256591503444) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140203773485231) (lf 936845489583292438) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154239499) (lf 116553870237712) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 819749694476828716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 138004548419692) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 891803991590617126) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416376969) (lf 107214598045750) (lf 12416376969) (lf 12416376969)) (node (lf 516143) (lf 8855355985369596788782) (lf 516143) (lf 516143)) (node (lf 193520556802128) (lf 8560181037701221892104) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445872513900345131228) (lf 1098979471933505592) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416491657) (lf 1144026468625399884) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1062946278613024782) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 138546787123216) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395921) (lf 1144052852273938528) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 1153035863883120662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1225023080250834952) (lf 139646432731152) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543159) (lf 7822320301741961707564) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 1130531062973005892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260759) (lf 1062950678941237304) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 157234323701774) (lf 112155286855744) (lf 157234323701774) (lf 157234323701774)) (node (lf 680003) (lf 819754092523339828) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 936856480538820676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7181017131) (lf 1144031961552699459) (lf 7181017131) (lf 7181017131)) (node (lf 1044949476249747652) (lf 954873077803057216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15772246187) (lf 891790797451083790) (lf 15772246187) (lf 15772246187)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 138546787385379) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 954875276826345536) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 8781587005880947834894) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1188959098322862084) (lf 3506547) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691421747) (lf 109957605818384) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 1130511267736879112) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 1153049058022850582) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 810742501865848876) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 7896125292435443646508) (lf 1515701) (lf 1515701)) (node (lf 53332287348809) (lf 1130533262130511942) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 936856486444400708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 116561319460928) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 900818886352961588) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1098975075497836556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249059068) (lf 1071964470836396100) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 900814488306286608) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 138546787385408) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 891809493175287828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1080981565829988368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 7674737337554715590692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220741) (lf 819750800632234030) (lf 1220741) (lf 1220741)) (node (lf 1564843) (lf 9372026947921477763116) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130538762775740532) (lf 2056413) (lf 2056413)) (node (lf 7986683961) (lf 127555160834136) (lf 7986683961) (lf 7986683961))) (node (node (lf 125906229502117) (lf 139646432993344) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 954862083492184116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 9003083041655174840332) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 140751447720016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 1080959575597105168) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132620) (lf 9371900864724097204300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 792724803948953622) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 4295254032) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 137999850078246) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 1044931881714122790) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159251) (lf 918833290969448500) (lf 12282159251) (lf 12282159251)) (node (lf 1548461) (lf 963865983540789294) (lf 1548461) (lf 1548461)) (node (lf 16980353237) (lf 7674674271766769500168) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 7305793459875714990136) (lf 2056435) (lf 2056435))) (node (node (lf 12416508069) (lf 954875284275494988) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 954863182198341686) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 6789149494732342476814) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 9076861061328427384936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971431) (lf 963870381587218448) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 9298239993616737894484) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 140749300744214) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9597698182) (lf 6442737680) (lf 9597698182) (lf 9597698182)) (node (lf 135802505322663) (lf 8855256905078282829868) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1130517868027969592) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 8560226090190170095654) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101165137297544) (lf 963877534855512118) (lf 101165137297544) (lf 101165137297544)) (node (lf 17114325167) (lf 8855392014166615818286) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 1153035862943596552) (lf 843843) (lf 843843)) (node (lf 2089087) (lf 9076861034940148318264) (lf 2089087) (lf 2089087))) (node (node (lf 15637815433) (lf 1135023665269669972) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852041) (lf 954863183003811894) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 7305739393590442262542) (lf 15638241481) (lf 15638241481)) (lf 3260711)))) (node (node (node (node (lf 548871) (lf 3506491) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 139648916504672) (lf 24741897609229) (lf 24741897609229)) (node (lf 614411) (lf 1135019264605519936) (lf 614411) (lf 614411)) (node (lf 62129722466349) (lf 140747018534926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188989885118226436) (lf 3424633) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 16308936883) (lf 954875276826345488) (lf 16308936883) (lf 16308936883)) (node (lf 16107839688) (lf 1130538755527983112) (lf 16107839688) (lf 16107839688)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122309) (lf 900814494413422636) (lf 46732801122309) (lf 46732801122309)) (node (lf 1007677) (lf 7896161321232462676012) (lf 1007677) (lf 1007677)) (node (lf 6510288981) (lf 114357464399952) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 140750643134532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 117660831105088) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 98962489475124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9002839847275296391180) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1153055658179723332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 94564442800144) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1144052852273938496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 140749300727828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 138546787385360) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 1130531059751780372) (lf 64327403610133) (lf 64327403610133)) (node (lf 111830139851395719213236274) (lf 8707800041680603316260) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295408773) (lf 107214061174830) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 7896017207143898185774) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 7674485120582419595272) (lf 1728715) (lf 1728715)) (node (lf 7047159865) (lf 135251742343256) (lf 7047159865) (lf 7047159865))) (node (node (lf 10847144907794593103878) (lf 954873085252239432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 963869282746941492) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 8559955861018387841038) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 1153051260938453072) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 98960341893136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 9371909871923351961676) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 8560036930209727168534) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 109962102112272) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130538757541249062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 7305739406784581795878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 98966986031156) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 1144009971319963694) (lf 4362592311) (lf 4362592311)) (node (lf 2072797) (lf 7305793433487435923464) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347516) (lf 891813887195267128) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879637129) (lf 112163273048140) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 1135007169977516086) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 8560036925811680657422) (lf 16577781959) (lf 16577781959)) (node (lf 3162391) (lf 9076870070726705397868) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 1144014369366392848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7584096337) (lf 1135024762163822678) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 9002839852772854530070) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 131952334995472) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 918828887084367916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1130534360702631992) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896951) (lf 9076861025044543668262) (lf 7986896951) (lf 7986896951))) (node (node (lf 1548429) (lf 1135007169977540662) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702584) (lf 9298122879135705120814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9003056017858387312648) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 9076897063737167347768) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1044931881714614408) (lf 1144030866671910996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147973) (lf 9298122883533751631926) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960523) (lf 8781478919489890746382) (lf 7449960523) (lf 7449960523)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 1144046257687216240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 1080980466318344256) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 9003083042754686468110) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 1135019264605519888) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 1130531059214909452) (lf 7718215763) (lf 7718215763)) (node (lf 141303419347121) (lf 96768029818916) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 94568939520044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 963864884700430380) (lf 417835) (lf 417835)) (node (lf 761939) (lf 138005084799064) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 1098987172541661254) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923200854310916) (lf 13087014976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 900818887963639860) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 936825694213242892) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 1044943972181147718) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 810743593928343568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 9371900862525073948744) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 891794095985967124) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42332338626565) (lf 94562496643088) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915996881045) (lf 1144052852273938448) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1130504671606538262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 1153035864822644772) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295670933) (lf 1080959579020197934) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 7822239238048180518958) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525)) (node (lf 1693418338057388088) (lf 140753059053672) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15503581351) (lf 1080973874818842696) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520135) (lf 1080962874132398132) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 7674521152677973508110) (lf 7047274535) (lf 7047274535)) (node (lf 3522827) (lf 1099005860212703320) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 98962489376784) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449665551) (lf 9298239989218691383372) (lf 7449665551) (lf 7449665551)) (node (lf 140203907735783) (lf 828759098526203926) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3154255887) (lf 112155286855696) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 8855247897879028072492) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 138001998282822) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 7674728331454972461094) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416376981) (lf 1144013272338382900) (lf 12416376981) (lf 12416376981)) (node (lf 4228309039) (lf 7822338317239982850094) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1153029265873731592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719085) (lf 9002947957855609290808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416589989) (lf 1135019264605519939) (lf 12416589989) (lf 12416589989)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 891809492772634638) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1153056760912593012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3391851) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 117653516058640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 9372081014206750490710) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662138960) (lf 891795195497594902) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1224988445433233416) (lf 138549404860432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 1080958476085624876) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 1130512371275055172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798679) (lf 936849889374634040) (lf 7986798679) (lf 7986798679))) (node (node (lf 19193315342) (lf 109955995164736) (lf 19193315342) (lf 19193315342)) (node (lf 565315) (lf 9298239972726016966702) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (node (lf 140204310388927) (lf 891820484265033796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1144014369366736950) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 882783598196326414) (lf 15906726059) (lf 15906726059)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 783720896249823248) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 42336231399437) (lf 1080981565829988416) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 792716007721582612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864357) (lf 1080980466318344208) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 936826796073680910) (lf 14295916691) (lf 14295916691)) (node (lf 132506789224625) (lf 7674674287159932289060) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295408787) (lf 1135001672419401772) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 1080958476085887020) (lf 1548467) (lf 1548467)) (node (lf 1558312547454173258) (lf 1130537662458789992) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 7986913369) (lf 1062963873080770640) (lf 7986913369) (lf 7986913369))) (node (node (lf 15369347237) (lf 138549404860480) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 8855355988668131672116) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 140746884317196) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 1062963868517204048) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 918829986595848208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 9372081006510169096264) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 9076861015148939018260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270329483274) (lf 107214061027344) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1130517866685792292) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 828759099599945766) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 98960341893155) (lf 3691175943) (lf 3691175943)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 96766150770696) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 1099009162774216814) (lf 1007731) (lf 1007731))) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9372026952319524274228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 738668410120208398) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 1099009158747635800) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221927) (lf 100059853537296) (lf 131403519221927) (lf 131403519221927)) (node (lf 1504262754050555918) (lf 9298122900026426048596) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 140203773452463) (lf 96767090294806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122891) (lf 116561319460880) (lf 122891) (lf 122891)) (node (lf 135802102669479) (lf 7527091331768779194412) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788998) (lf 138005085290612) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135041812513980628) (lf 8560181054193896308774) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220745) (lf 900819991971561526) (lf 1220745) (lf 1220745)) (node (lf 8523341871) (lf 9298077843139431333934) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 1153030365385375752) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445872513900345131196) (lf 1107986671322464312) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15637880997) (lf 963886874261880899) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 7896125297933001785398) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 1071953477867782158) (lf 132506789404873) (lf 132506789404873)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 16174686383) (lf 139646432968720) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418129) (lf 9372081028500401651824) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 1044917583902081046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 139648916504592) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 900814489917128748) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1098979475960266808) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1335331) (lf 112163272884288) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 7379517383576880857140) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 6789149493632830849036) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 8560226106682844512324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11745468587) (lf 1144031966183538774) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 963880277192015936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 8560181040999756775438) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 15771984011) (lf 138549404860512) (lf 15771984011) (lf 15771984011)) (node (lf 630859) (lf 963882476215304256) (lf 630859) (lf 630859)) (node (lf 62129722662957) (lf 9002947934765865107470) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 1080973869248479248) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579145) (lf 1130512367248523272) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 9076861016248450646038) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 945853788350218387) (lf 819749701120606252) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 918828888426643500) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 1130534361642156102) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 107763951403076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 117653516058659) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 918833285130879028) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 140749300662284) (lf 1876069) (lf 1876069)) (node (lf 141304291885296) (lf 140750642413636) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 918828887084204048) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 139646433230912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 96766956077076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 1135024762163740688) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076821) (lf 1130504671472320532) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464106941382832) (lf 891802892078989348) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1482901) (lf 95661806960675) (lf 1482901) (lf 1482901)) (node (lf 2056383) (lf 9372080991117006307372) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 140754334695542) (lf 1827027) (lf 1827027)) (node (lf 7852597337) (lf 129754184122456) (lf 7852597337) (lf 7852597337))) (node (node (lf 8412526040113556504708) (lf 139651063988288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 8855392017465150701620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1153055654421626892) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 9003056057440805912656) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 1135002771930857488) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 963882476886474828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 7305658333195195957270) (lf 8523735147) (lf 8523735147))) (node (node (lf 11610988677) (lf 10939269136) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796951) (lf 9371729710346070769708) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 1130531060959739942) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852564565) (lf 1098975077242667046) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 918833285130903604) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 95663954591790) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 828737104132898824) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 882806687940509752) (lf 2056427) (lf 2056427))) (node (node (lf 11208532105) (lf 963882476215304259) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 963870381587300406) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 7305658328797149446158) (lf 16577847527) (lf 16577847527)) (node (lf 3195157) (lf 1153051262549065832) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 100062001020944) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 9372026969911710318676) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341934) (lf 7305739397988488773654) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95667109314694) (lf 10939531280) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 9297978762848117375020) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 138001058037816) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 9076734924254977064998) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1220749) (lf 100066497658934) (lf 1220749) (lf 1220749)) (node (lf 139650796011694) (lf 9298113871936450363438) (lf 139650796011694) (lf 139650796011694)) (node (lf 106994141370981130044981282) (lf 1044909887320686600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1720444884832141374) (lf 1153051259327840312) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15637880969) (lf 1135023662652096579) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 8855392018564662329398) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 7674674275065304383502) (lf 16175145161) (lf 16175145161)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 139646433230915) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 1144026463994478656) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1153049057485979662) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 963882476215304208) (lf 12282388627) (lf 12282388627)) (node (lf 131955422757064) (lf 1130494775330652172) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 828759099465728036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243022085866012676) (lf 954857689941966892) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516147) (lf 8855392013067104190508) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1130534362313244752) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365782) (lf 936857585956028486) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29140078338053) (lf 6442975267) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 1080962874132135988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1153022669072302092) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 936857580050448454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 1080958476085461008) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 7822338331533634011208) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 9002839851673342902292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740152582155) (lf 3506559) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702859493557) (lf 139646433230864) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 8781587017975575740452) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 918829992434565166) (lf 14295670933) (lf 14295670933)) (node (lf 1126004373065187498) (lf 810743596881182766) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056403) (lf 1152999579059339272) (lf 2056403) (lf 2056403)) (node (lf 1693418338862825560) (lf 17181311064) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10847144912192639614982) (lf 963880282359513160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 1153052360450097232) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 918833285130780688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 1080976068271931468) (lf 5436399631) (lf 5436399631)) (node (lf 110621361578709332567834670) (lf 9002758787979561713686) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 109955995164688) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 101166881923128) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664576213) (lf 7674674288259443916838) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 98962489499700) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 7822320302841473335342) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 7674728314962298044424) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 1153030368606601272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637815463) (lf 1080976068271767587) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 1144014369366474806) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 9076545759876487626766) (lf 16577781927) (lf 16577781927)) (node (lf 3277079) (lf 9076897092324469669996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 109955995140112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 1144031961552781398) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946257) (lf 9076626829067826954262) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 131948912074768) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076626847213796245654) (lf 954857684640202796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 1130537659237564472) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 1153055656166457382) (lf 8523800679) (lf 8523800679))) (node (node (lf 1810573) (lf 1144014369366499382) (lf 1810573) (lf 1810573)) (node (lf 175926223028284) (lf 9371909855430677545006) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 1153049057083326472) (lf 1876163) (lf 1876163)) (node (lf 141304358953151) (lf 1153055657374416952) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1044936279761125512) (lf 117654187327555) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 110514274869385) (lf 9371909859828724056118) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 9076626824669780443150) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 1144046259834699888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 1135023662652096576) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1153052356020912142) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1646729) (lf 3375485) (lf 1646729) (lf 1646729)) (node (lf 29140480991253) (lf 1144026463994478608) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 1130538755796418572) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 1098975077108449316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243039680132456452) (lf 94564442988588) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1007659) (lf 8855401020266358947884) (lf 1007659) (lf 1007659)) (node (lf 761931) (lf 138005219033176) (lf 761931) (lf 761931)) (node (lf 1144050110474928310) (lf 140750777352262) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10773348927598900822020) (lf 131952334995520) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 7822338320538517733428) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1153035863212032012) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 140750776631366) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 819750793317302288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1080973869248675912) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 1153030366190682132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217707533) (lf 107213926793232) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 6641611587432091074604) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974708232082422267924) (lf 1130512368188047382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 1062939679261392932) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 1693417238545760312) (lf 1099008063262589036) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12282290311) (lf 1135017068199903304) (lf 12282290311) (lf 12282290311)) (node (lf 127008023044231) (lf 1135006070466150452) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 675618015336906766) (lf 7449927719) (lf 7449927719)) (node (lf 3195149) (lf 140753058463832) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221931) (lf 1080962874132037648) (lf 131403519221931) (lf 131403519221931)) (node (lf 1504262754050588742) (lf 9372026965513663807564) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 132507192058031) (lf 882802294054748182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 139279) (lf 112163272884240) (lf 139279) (lf 139279)) (node (lf 93694038668630720082395158) (lf 9297969755648862617644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 16845766744) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1153029267886997542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237129) (lf 100059853537315) (lf 1237129) (lf 1237129)) (node (lf 516151) (lf 7896125293534955274286) (lf 516151) (lf 516151)) (node (lf 1585320401323098192) (lf 7674737322161552801800) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719069) (lf 1153035866164822072) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11879620745) (lf 1135019269370642508) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 9298059833138968330294) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161893) (lf 936845489046421518) (lf 7584161893) (lf 7584161893)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 6442975248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 1135039055815114848) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792527921232) (lf 8560181045397803286550) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250851340) (lf 138546787147792) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 1135001672419377196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 107760394633284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 101166881636408) (lf 7986798647) (lf 7986798647))) (node (node (lf 19193643030) (lf 109964249595968) (lf 19193643030) (lf 19193643030)) (node (lf 581699) (lf 9372026949020989390894) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 792711609138135052) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 8560181070686570725444) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 9298239977124063477814) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 8560172033800502018062) (lf 16040943819) (lf 16040943819)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 810742494416699408) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 1135024762163740736) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9814001136676590682123) (lf 3473789) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 64324987297813) (lf 1135023662652096528) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130517865209397262) (lf 16309215443) (lf 16309215443)) (node (lf 141303419117745) (lf 9002839860469435924516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 1144008874291871788) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 1135001672419639340) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 7986913337) (lf 1098992670099800144) (lf 7986913337) (lf 7986913337))) (node (node (lf 12148056197) (lf 138546787147840) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 9298077846437966217268) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477)) (node (lf 3449251) (lf 1071971067906162768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 954858784151683088) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 7896161338824648720460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153055654958497812) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 98966985670672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002839869819446395028) (lf 7895990184446622285868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1130504672680280102) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566579) (lf 891809494383247398) (lf 8389566579) (lf 8389566579))) (node (node (lf 5838659591) (lf 98966985769012) (lf 5838659591) (lf 5838659591)) (node (lf 12685058221) (lf 900815587818078254) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1044931879700856840) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 140753461706862) (lf 1007723) (lf 1007723))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 9372080995515052818484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 140753461166168) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155279) (lf 900819985864507408) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 1044931880640380950) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 122887) (lf 117658683621392) (lf 122887) (lf 122887)) (node (lf 135802102669463) (lf 7822239236948668891180) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617969311018801217558) (lf 138005219508342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1135041812513980596) (lf 9076689888258703278118) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515669) (lf 900827140072210486) (lf 1515669) (lf 1515669)) (node (lf 1040447) (lf 9371864819434403758126) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 936823495189987336) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 140749837107256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15637717129) (lf 963886881576763476) (lf 15637717129) (lf 15637717129)) (node (lf 48933166948361) (lf 918834385984782390) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 1098975075632054286) (lf 16175145191) (lf 16175145191)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686381) (lf 918844280247222288) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 1107967979624792086) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570224147) (lf 139646432993296) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 9298059827641410191404) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1130517868967493702) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 1107986675215024184) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 116553870213155) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7527091336166825705524) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 828759097855115276) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 1153035866970128452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611234443) (lf 131952334995552) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 109957605818432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 9002902898769591320590) (lf 1941613) (lf 1941613)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 8633859947400709554314) (lf 138546787385411) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 112156629106752) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930637) (lf 1153035863346249742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188989884648439812) (lf 3375481) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282405043) (lf 1135017065582231568) (lf 12282405043) (lf 12282405043)) (node (lf 14027423944) (lf 137997836812296) (lf 14027423944) (lf 14027423944)) (node (lf 141303419363505) (lf 1153055655092715542) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 94568939257900) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 9298077842039919706156) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 1130538759688732742) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 1044942877501489220) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 117658683621440) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 954862082686713908) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 7674674273965792755724) (lf 7315726437) (lf 7315726437)) (node (lf 17249059056) (lf 1153049061109858372) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 954857684640038928) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827885064449117683724) (lf 1135039055815114816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091565) (lf 1098975076034707476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 1144031961552699408) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 1130512368053829652) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818463007429755056) (lf 936838888352776228) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1745045) (lf 95668450885678) (lf 1745045) (lf 1745045)) (node (lf 1466539) (lf 810743594733699118) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 792710509358055432) (lf 1827019) (lf 1827019)) (node (lf 7852597305) (lf 130853695766616) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9298113875234985246772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7674512145478718750734) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1153049061915164752) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 1144009971319816208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 8855401037858544992332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 7674593214670058078230) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472325) (lf 4496818192) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 810742495222071340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 1130534359494672422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 1107982276497424422) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159239) (lf 954862087988478004) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 1080959575597252654) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 9002839845076273135624) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 9002893914660080746552) (lf 2072701) (lf 2072701))) (node (node (lf 15637733541) (lf 112161125564492) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 100062001102902) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7674593210272011567118) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1153055660595642472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 4764917767) (lf 4764917767)) (node (lf 105015105872015) (lf 1080963973643681808) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 9372081013107238862932) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983726) (lf 828744800714293270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11678113930) (lf 6442999824) (lf 11678113930) (lf 11678113930)) (node (lf 7010591510958326464662) (lf 9371765739143089799212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 1130531062167699512) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 1153035864956862502) (lf 2023543) (lf 2023543))) (node (node (lf 1548437) (lf 100062001127478) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702584) (lf 9371900848231422787630) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1098953083654438920) (lf 1892581) (lf 1892581)) (node (lf 1720444884832075838) (lf 9003083065844430651448) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 828759099600830600) (lf 1135023667417153620) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 9298113876334496874550) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 828740402667782158) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 139651063988320) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 963886874261880896) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 9076861011850404134926) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004103) (lf 3539321) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 112156629106704) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1130504670935449612) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 891809494249029668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 954857684640227372) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516139) (lf 9298113870836938735660) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 138004279394392) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365750) (lf 108863463030854) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 55528894341157) (lf 10939531328) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 1135006070465888308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 882782498684698636) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1135001672419213328) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153022669609173012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42332338626571) (lf 3539327) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025317) (lf 1135039055815114768) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1130494776001740822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 9002947946860493013028) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147925125) (lf 963865988708352046) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 819750793988456494) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 6124994647185017716744) (lf 2056395) (lf 2056395)) (node (lf 1693418338862825528) (lf 1099005864239333480) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12282355879) (lf 963880277192015939) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 9298122882434240004148) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 792716007318929422) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1153055658985029712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 954862082686615568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 1135019264605683788) (lf 7449747471) (lf 7449747471)) (node (lf 140203907735787) (lf 9076545764274534137878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140973579) (lf 109964249595920) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258007) (lf 7896017206044386557996) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 138001058758712) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 828753596807315494) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 107214464090164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 900815589428756526) (lf 532543) (lf 532543)) (node (lf 17047478486) (lf 882780299661443080) (lf 17047478486) (lf 17047478486)) (node (lf 14020088513050138345532) (lf 936849883469054008) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637880999) (lf 1080976071694614604) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745223) (lf 7896107283534492270646) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1153012773601722382) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1153056760375722092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 112155286831120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 9298239994716249522262) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 1153022669743390742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898505) (lf 131954482479120) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 963864884029161516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 882806693846089784) (lf 8523800663) (lf 8523800663))) (node (node (lf 120958896734348) (lf 1144021519950659638) (lf 120958896734348) (lf 120958896734348)) (node (lf 175926223028280) (lf 1135002771931267118) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 9076861008551869251592) (lf 1876131) (lf 1876131)) (node (lf 141304358887647) (lf 1153056756886061112) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936280432230536) (lf 117660831187030) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035271) (lf 1080963973644025910) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153022669206519822) (lf 16040960235) (lf 16040960235)) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 1144052854756982908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 1144030862041055296) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 1153055654555844622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 963886874261880848) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1130504671069667342) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314385) (lf 1107982276363206692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220755) (lf 107213927219244) (lf 1220755) (lf 1220755)) (node (lf 11585104751533025017898) (lf 9298122878036193493036) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1007709) (lf 17181925464) (lf 1007709) (lf 1007709)) (node (lf 9372058511608756486326) (lf 114361021169744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044026257412) (lf 131948912074816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 7896125296833490157620) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1062926485121859596) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 9076861042636729712710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 95661806960656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1135017065582428232) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 1153035863748902932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887652990688889487364) (lf 95668450738192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936804533563976614036) (lf 6715398563727063498796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 137998776336406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 9076861023945032040484) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 1144009973803499566) (lf 3691175955) (lf 3691175955)) (node (lf 4094074925) (lf 819750796135940142) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 828759097586679816) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1108015262517346412) (lf 1024123) (lf 1024123))) (node (node (lf 15503646887) (lf 1135017065582231619) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789314) (lf 1144013269855109172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 8559964868217642598414) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 1108015258624950360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 105015240155303) (lf 1135006070465789968) (lf 105015240155303) (lf 105015240155303)) (node (lf 1504246260973486094) (lf 9372081008709192351820) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 140203907735727) (lf 891809493309505558) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3154255887) (lf 116559171977232) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 9371756731943835041836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 138004279984232) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 7674737338654227218470) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515671) (lf 100066497396790) (lf 1515671) (lf 1515671)) (node (lf 8523341879) (lf 918829987938271278) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802136) (lf 891787498916200456) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304224653533) (lf 1044936275599753272) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15637815461) (lf 1144026463994478659) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 96766553423886) (lf 7584161865) (lf 7584161865)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 11879702701) (lf 131948912050192) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 1144046255204073568) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 936831191771381782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023080250851336) (lf 138551552344080) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 1144008871808335916) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 138001863344196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 1044936280431722552) (lf 7986667575) (lf 7986667575))) (node (node (lf 19193643022) (lf 112161125400640) (lf 19193643022) (lf 19193643022)) (node (lf 614467) (lf 9372080992216517935150) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 9002677717688710758412) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 1153030369411907652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3020251147) (lf 1135024766928781398) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035209) (lf 918844280247222336) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 7674737325460087685134) (lf 16040943787) (lf 16040943787)) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 819749693805658128) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1144031961552699456) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 7674593213570546450452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 1144030862041055248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1130531059349127182) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014928) (lf 7674728330355460833316) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408787) (lf 1144021519279570988) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 1144008871808598060) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130538762373087342) (lf 1810643) (lf 1810643)) (node (lf 7986815065) (lf 1107999869354557520) (lf 7986815065) (lf 7986815065))) (node (node (lf 15369412773) (lf 138551552344128) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 9371864822732938641460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 1098992666073038928) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 963865983540641808) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 8855392030659290234956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 792723704437309462) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 98960543219728) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 783720899605282860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130511269750145062) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 936845490657034278) (lf 7852679253) (lf 7852679253))) (node (node (lf 5838921751) (lf 107214463828020) (lf 5838921751) (lf 5838921751)) (node (lf 1548469) (lf 918829986595995694) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 1098975075229401096) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 140753864360052) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707295297670) (lf 954875282128011340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 900819985864589366) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1153011674090078222) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 1108019656671527000) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 918834384642424848) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223437) (lf 1135023662652194900) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 1098975076168925206) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 385039) (lf 117653516083216) (lf 385039) (lf 385039)) (node (lf 135801968418983) (lf 7896026213243641315372) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104419557713788950) (lf 1130511270958104632) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041812513849524) (lf 1153030367398641702) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416360585) (lf 954863187500105782) (lf 12416360585) (lf 12416360585)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 8560226073697495678984) (lf 827459) (lf 827459)) (node (lf 9445872513899808129212) (lf 9003056044246666379320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12416589961) (lf 116554675683395) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 8855355989767643299894) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 140749300678670) (lf 15638257865) (lf 15638257865)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 131953275027628) (lf 954873077803057168) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750363153) (lf 138000521560072) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 140747555405846) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 139651063988240) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9371846803936382615596) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 138001997561926) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 140749837828152) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 116559171977280) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 819754094670823476) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 936845488912203788) (lf 1990851) (lf 1990851)) (node (lf 141304359002353) (lf 1044942872669519940) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15772000427) (lf 131948912312387) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 1135017065582231616) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722712109) (lf 936826793724870670) (lf 62129722712109) (lf 62129722712109)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p32156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215a276c3630ef900262c58192800f001c02d800900be01747228e57039a39d40e48e650e5639ca273c3610eed002600380f100b6017402c8057001239646d98e4701d10ef63cb87c880130174004800700b6015c02c8dad01d2001c004805b00ba015c6f48e4b077a41842e58df91c9d0ef602d805d000e002472180591b5a015c6f48e4b01560fa4724872504f641947288e4d0f12418c3a9903484c31a7424540818d1215c2004c5cf000e016c02b8009010241140e681c906fa0ef42738e691cf61c8c74082611d05139e2738e670e3e39b41308e6e89cf1cac3908e7f1cfa098634e87090f0d0206004800700b6016412c81cd039236dc6da8db08013001c02d805d00be015c82c8de907d2397472d8e55000e016c040872b1ca61e4c0ae8e1a800f03c402e805f00b2015c00380091bee3c341308ed6897b097c0734009800e017402f80590012371475e805709ce03a41af82531db213b466087230e563b7476d8edf05c21a6c3c48347065912e625c84bd0a6113b60ab8eca89cf001c02e805f00b200246e28ebd00ae055c7658cc101c6418c010814f1db21c8c3958edd1db613b4273869b1d7e14c2004c00700be01646e9805704c2001c040805f02a2055c7118ef11e1e1cac3948f111e2a3c4c2e186970b36179c0e383f31d1e3c0414c90410011098612c80e884bb029413080e08017008407140079b520df4078808100ba015c0058007000205440ab8de104ba387c7668ee10e461cac7728ee309de172c1dd83eb03ae3b4c74584a91b751396147832c84bb055c6d4805d00b2015c12e8dc31b921c8c3958dcd1b9613bc1be83ef0b820eea12ecde102ae36a402e807f00ae039c071906304ba0044010802309c93cae3d2817289cb37a41be81ed04f609dc75f84e5077a3cac0a744e589d613bc27285311986331438f8cca9e57159c2e581a51d870a1c1744ebf8a9212226f0c1571b5203c402e80571d7e3aec7608de90e563b0a6d5c33506d936a66d485cf1bc136a66d58da901e2016402b904504b207340e48de51c021cac6ff4dab9b5203c46d54df5841209fa6f0c37d00ae052c1de4da99e56173c0e481cd1b523cc402c805720c237846fa4da98b9e0df402b83bd09de3cac79880571bd236a40a590449b53020402c8da8a0bf0ccc7ed477d8e821df26d4c27b039205446d49041882a1222798c25901cd3cae02b85cf06fa0ef427780571bd2055c6fdcf311e561c7c3958efc9bf31c7c724443388661a542444de3892e14c26e9cdd300be01640ab8de31bf2017c02c81cd1bf537d61f48df49bc3015c83083e91be61cac6f04f1f91261f6a6fdc72b1bf537b635687129bd30fbc6dec5c120c11e4e2c4800b000e00042548793071936d63958db484af095c128832c9b77165c14c9041071936ae02d805d00be015c7868e591d7e0df40ab85cf1de63c5c1de84ef0e463c7a6d4c1c11b5637b46f38da920be36ea6d5cdbd1bd2417c6d54ded8e3e1cac6f6506584f61222425c8791095418e05380e29e573bd43908f2aa06f14c418f816e8f9f40dc3e74f319dee3c8c3918f309c8f36cc12c8e46a0c30df41dc50599cae0df482c505786fa415a6dec259038207346de505f85320022827d04f0f9d417631e8270a0b7115c455c79f0fa91e963d287ce8e931cdc3a44837915620da82cce571c86415e2e783b8a0ab06140df505383f609dc13850518a8a049c0b7504f914a215a095c11b025600aa826c1fb04e1412e2a084c4a0930df41de5047a0721562822c1850b9e06fa442c77f18451ede44287b6a067162481950438a8a049c2664835914a20d2820c11310461f1e43c87c690eb221443a48499092144281fc73f0ebd40f64498820a077215c421c8a510851e7e3cf88368fd722643f547a58f4a215c2ac50399fde216281bc8a51129211e4308846904b1e74422479390461e4c3e3810e8013002c00480010b2e0e2c0ca882510aa1f7a81ac547088921264108893109140ce2c786748eef1d043bb50319042224c436502f8d860ce43a648a38bde18d243dc87b0ce11ff63fe888d11351fe645188a50ff140b60fd826ca05707ec317819b046540a62b3870ea04f15cc2bc865ca04b1714387487b9146229443d487f8f3e21fa811cfdf11294086178901f864e09d280ec18703120cb280dc1fb046d3f6e39c863f1fb5406639f83450c621d8280bc79f0f7a03d23dfcfdd06d11e8640c80f50f421efa80ac199067a08c2809c33506662bf2808c8130ff722643fd500f86fe0e04298500d8a021244259500b8922137a7f8cff10ce940261439004a00f03547f6500583f60cf419650038e6e0bec36183690e963f767f7881290fb1cdc19d86090ce221ec43e87a50f3620d444b8fdd0e9d400614182d89fff169c1d24ffd8fb23fee44887e08ccb02ac07a46639fae0dba2b8c6630ae219927f2c0d51fc9039e073801901d13fe640883689fef22bc40dc3690f471e8c40d47f78f461fda7facff50ecd22ae44088aa9feb22ac3f9c8810fe51fc645287f09fe7125c2634ff190fa3fbe44c88969fcb1ce47f24fed869e3fae1b681771fd320447f3c8a50f9d3f9631f835d0ece3f8e0bb8fe1915a1f5e43087d69fbf22944514fdd8a2a11627edc3510ece3f661b68fd791462294408437188d615621b7c371060a0dba7eac34f02e9) (ReplayFast.packedGroup 6 0x138c2748439887210bc29845639d4e017484e85631d354276753805d218a021a84cc59d2199425e01a90be8e2b138c29845638ac6021a2c6d09b1d1601747558ea71d22163402e87151d3639fe0ae80870062387238ac05d0e291aa63548e408e2b021c00286a921423902354c05d058e134c0a087cd10f2425a2c6c7af21462154161909c81133aa4044871485c7017c2db40898ac215741718eb121363a2c02e80890f5e21543f281ad0592433a2afc6b106590b8e2ae855f1d4e158484d8e8b00ba02243d487af1126215441087e5035a0b0c86490c11d3613bc8598e4085bf0b7c171832c8abf1634751855f0b0a426403f86a88abf3aac2c78e9f06f6157c2e090bc8abf3a8c2af858d8b7e39fa2afc05f1d5616347578ea700021ec4407882d0b6e3ac4356855f0aba1ec43d7880f10aa20b43f283ad216a133c26990b11d15434e44988650ac9434626082b10dc1433e8648e9a9cf705fc02e808b8b7239ea000c0890002022a866c3eb0bcd431e1b98035071942763f290b88cef19dc2de86608c9316ec0bf81ab047a0dd432446a9a13a431c2f346498b7e42d42bc86a90aca192475686770cc1427e84f8632a1971ab43a986daa18f1a2c75950b18e260b9472047159d5242c4753909b1d1601748638e9b0112158e3d488931042158c6de83eb1d3e0dcc01a838d09521c5470e8eb105a6054c72050c983c23a4238ac3730e29158e02e817f0f521ebc449885510421f940d685630b723ac46de83eb1d3e1c5601a838d094e12a438a8eaf05623872863cea700ba0224862c7a9112620843d788550fca01743918eb31d6215c416182c7218213bc720457182fe06b40d485b5047a3ab433f876b0ae1430e101832ca18317041be83bb0e260fac3568e9f21763aba85fce9f217b0fac1dc4e519ca2208285dc035094d1c5601a838d094e128c757859b0e2942c68588ea8a17305fc2dd81aca16f226442c8554a16705fc16381ad21661f82851c5bf0b7605fc1ba87a90f621ebc8518893101e21543418865105a1f9475690b50bd21aa42b250b586ea05fc2dd81ad075a0b0c2678712a14716ec0bf83750f521ec43d78893101e2154432882d0fca0eb40d584cf047a428c3894e7f9d463a9c02f8eb11cfe16da859c8910f4e0222858cea321364262851c5790d5219842b285e91d5942667458ea700be0dd42dd80890f62203c41683ad02fe1ebc42a87e5035606b416184cf0b6e3ac411e80e71b72114c7569099214516de1ba85b709a20eb27fac17f1fe942be1f38ea6a1531e9c04342298b66021c75987b10f5e203c42a88710fca1764334866b21523ab210ec229043a0cb2856c8550fc942ae293843ca15305fc0d6908d03560b0c758823d0b8a1dac75e85790cbd429e11590a58876032a851c5c50e2e15e433350a18062054470e509f8af21b6a253c3730b26129c1c6509d87fe426e0e68e90a1331dac75950978f5a021c04480d5211213e67418db889ef13dc29284f8a0af01ec82b5095892e13d2849c6ad0b4e160a848c4a907193ffe1bd8ffea11f016c0a08005010d4236169907ca1171cac3928e9b05623aba844c033005e35e2843c5b709b20eb2842c86f2107021c177c8550f5d0bb6176832105dd42060208ecc9bc305f46f0507f8db60a2c31d507d82fe41da83dc17f035641e672c8086a0ef16cc03281aca0eb0df41db507382fe03ec16381ad028241c63f1906f90f21f32160c07507710af6160831b057941b639c835d0eca41ae7f08174a0d3049c2a284c6a0cf2b545c7833b158d2b5619a833106662b52372c5230a3a0d843bc46df869e372231dc6e50ad61b7a31cc63b0ad218e2832c7370a7e02d46db860f0432416644e87ed91021fb2820c6c30d8e30523f7c81d0fdd3fd63f080d703553efe2d581a49f3b12ec2984f5b88de21f2798c6ad0db93c4e35685a70db93b961bd85ab034a0474099802b01820e9a771c35f05cd3b767ce8f990cd63e6a76dc24d0e723fd20c9c17d006e08440c94ed782660aea769c09f01c13b3604f80ca9d971d0439f87828e2b1ab437047118e2215cc38a4ebf830a06fe2e681be901b22bc18b881d1019200e44688029d7b17143b5870e9d1f126435c4e83813e038a740c18703fa00aa73fce4f011139f63b887869cf70b240d64e75847a1982737c01d0b0539b673687270e4a3d6a736cf6b0e563efa734c37500d20eb2732c287065939760c285c90b0539667fd87a69caf395c52b86c1149d395e36186c71539395604287db8fb6394644987a89c9f20a444887a68017006c005483d911a20f2726c5830e861acc298419782fa00dc2c5819698d331a42368aa29c9700343ec88910f15225e1a683688f37225c3cd88590aad392644d888b8e621e763ce888a9c8f0cd43a54e238a721d2270fc3730715386e44888289bf305f40c9474b8e6e1d2a6fbc73706721d2a6f4c7430d5e14c26f0c2990b1600ec0ca40a583f602940704dd38dae1d726e6c4050a6e10926e5c47901e937266d985569b8b1d042a687090ef1370e1ac80df02ed36ae1a68daa9b771b4c36685829b6f0cec307874e9b6b15646d9c36d0857217c4308818884f109c28a842a9b63137c6d6c8250fa51d7e2a3875e9b531cfc3ae875f0d5a16842c1478f8f521e36006878f0f191f262fa84128f2f15643b387939fbe)) (q (ReplayFast.packedGroup 6 0x218442f480f90c220fa3ccc80f0f311e5642a8794905721544154831910220c23dec8810f7917b644c85ec8f6722643d9479191321e42417c899105d202645288088fff22943ff47b591261ed23c5c8910f151aae44186aa8bdb21cc2f6456590d21592426c8670ac9146e428851a9017214c28d4809909a146a3d9c84f0a350c5e40583168f23202418b409d8f660272006c79100191e2e3c5800c8f2b1e5400647998f320032747c06921710b8e1e882e285830df41604e8b83063efa2c8c7431d1d064e2c881928f930dfc3e4475f8e7e1d7a12ec07304b91ae63a186b8840f061c10347758e821dd23bcc7410ef11dee3a0877a88270dfc20941a5830606921d0c37b07410e9e1bd83a68bf71d142fd475d8e7e1d723adc73f0eb51d6639f875887770df41dd429183120a42250c38109411d8639f876087470dec1d1439f86f60e7a6e2c3611b89390603d90449c3b151c80c4d33886a0e8a438c32706460ba211dc49709e108d611a831d047520ee1f690608c9301940bf864920e241da416c06f20c120a601e88289043171c83047cd8b463fd23e5c35f20111f1628f87ca8717103c2214153807202d41c540899d3605846998089215e054a3d8c4af0f5f2164114c8991075054e69987c51d1601746998ea702a63a6c3d787c51d16133c044871f0e4a3ac47578eb309de1ab472087b11c3a422c3e68e9f0b1200d41148eab0b421d4c36e47c59d36072474847b18d5a02240188d7909f203ec3d487b10586224c4078ebd10421f144388ead0b5e20a474f882d1d56161c33585d8905b169c865875309463c4c149811290530dcc2c490908f5f3a6c0a984cf1d4e34cc0448ea306ea16c402f83ad105222443d387251d5e35e470e80890e3e3ac43e68e9f05bb00d404341539d363a9c69980890e3e1c947588eaf1d661ab48398e8b02fe16cc02e882d1c820b7475e8ead02a638746bc87b10f5e203c42a88710fca06ac32185d90b0e16247558e9f0ea60c0c789482d81121c7c75887251d5e41cc745805d105a35e40438e1d006a1f3474f482d811241cc74585b30f621ebc4078855105a1f9483e82c31bda172c751888d86ea2232839c5cd05b637b27cec4bf1f393a6e7538e9b0e5602221c6c373071906b60bf81ac9d5305fc2d9909c9b730d0419642e581d602120dfc077030a0b940df44f980b635e427c86489af300c4043488d89a60eb2422c4db0a362114446885090f301d4824480789621f8685b883a8f9b1ab42d390d08e2b17bc3b5865c8c23396404143b989d21c52044cea9219202221dbc06520e502263088ea90b8202241df837d076e01bc1dc43b79a66022475483b70b3a3a7c1ee8ea6876f3a6c69986111af201e472088071d160b1c03a8db900ba05fc75485c106fa02241df85e703ce1a0c75685b5035a1f843f1889110f21e9c3e683b7099e050406a8005010535e63088089077e36f475448079d5218442e0837d01120efc03d83b88c233a8c0448ea91d4e0f4469981e31d2115c64528807062d13e63e688790f590226754808909f2432403d80751b7201bc699807900ae3a2c74d8e41058e3a4430885b90b6a3ac475686830fce3a7c01a80870f5e21543f285711d651f9e2e090988c230b1c0bf90b3035a03ac3f08d7911221e9c30844f981123aa427c81611d521f9c0444e7f8d5a1c323f3c4f902ae1f9c74584f900ae39046998ea30b760dd475384d3075a20a444887a71cfd1f9e0e784f8899b134c26644f99d4613e403b8149028e3a2c74d8ea70b6e3ac42df87130d5a1ca475744cd86ea133227cc4f91d45158e1a082b689f3390474d837500ae3a9c269909b1d1613362dd856301d30b1c85c40899d52022469984cd011234cc75481611d4603a474d806709f113361be85c107e20ee2264c4c90a3e13322dbc0690b6d1f2e28e84f0874b0dec1d2456399760eb22b0c52b0a4e13c227cc37503a23a2c0bf85bb058e1f9c0d640e982aa3902045c8910f950226754808921923a6c07490890ac613e46bc80072136021c74587af10aa1f94850808b1c82158475844f9a12e016427c50978ac603a48568e410ac23ac484480870f5e21543f2808b2145158684485c106fa15842ae84ef07760fac74f85931d5e1ab438982c305ca3a2c02e9096a15b158c074908900b6021c3d788550fca4284851d09b1d1542862b0855d213b0b1c0d64ff586f6013485140e99d4603a474846a9847a039a074c5630aba07340f08e8b1d361aa407445b78b6e32ec04540e980be021c83d87a7047a22447fa80e91b71022e0bf808a8c23021c018909c8bd317a430847e78fce203c41683ad09a63a9a83cc4cf0e21192607d81408ac7158c02c80071b723a0c6bc4563a1363a2c3248ea30ac63ac48448e9120f216e40bf81ad0592078474d5097a0f206b2844c5c106fa425a324c6490062422484ec1651c3919262b1805f0c92021a843c37505a6421c85c8cbba15a20aa324ceb10f62203c41682e31d4d158e74881cd1d16078474d85631d4632ec84e45639d22158c0f08e9b039a3a2c02e864910ca1aa600290a10d523a9a432c05d010d19263d487b10f5e224c407885510ca20b43f28648a163208444987a9010d428e21d83a28b1b016c0434563a1363a2c2c68ea30ac632ee1be85bf197600b401a90891d3e16741f583bb0746) (ReplayFast.packedGroup 6 0x2dc0c88eb69f9f3f3c12c40b79f7e35bc71d80311c1e016407780830f521ed410482251b3e026405b4df58d52157471d8fbf1ade42cc7b18fcb1dd600c4707805920563cdc6fa808711021ea411e87b51e3e09fc1048191212e3ada7ffc81106d9064614c81909beb3cdc71d902b1f7e35bc8598f630062383c8508fc31ffe1ea43d381d71e3e3fec75b9089053208f46fa46a99c763efc6b780311c1e01648108fc320321aa404350199f963bac8108fc320323ea479b8e3b20563efc6b790b31ec600c470780590f521e9c3da8f1f1ff637842e48eb7047a09fc1049097844a367c04c80eb016d408680c8fa91e6e38ec8158fbf1ade42cc7b180311c1e3ffc3d487a71e3e3fec85b823d21113ffe7df8d6f00b23ffc04380eb077e40846cf50899f963bac7df8d6f1c1e01640d5817f0b760b1c7cb8e8507de4222815c2590d123cda80cce3b1f7e35bc7e58eeb0062383c02c825901de020c177886f203219a479b86831f8616cc1f285d8a0333cdc7df8d6f212e42cc7b18fcb1dd63efc6b78e3b0062383c02c80ef01061e9c7fd87a91e3e42d47e190b7047a05fc81e844d1f2e3edc8158f8907d629b40eb82f5203142de13f81d7041237e475b50b59f7e35bc71d80311f963bac8598f631c1e016407780830f4e3fec3d48f1f0b6637842e481ad1d6e3cdc11e827f05ee0be40cc8a4aa1673efc6b78e3b00623f2c7758e0f00b242cc7e185b31e6e3edc1f384470f521e9c1778f1f1ff621bc2e4823d216a1764334827f03a608240048eb6a16b162c0e98eb6a167078479b50af8d620a42854c3eb089a3e5a842c04d07413f2e7e58f369feb16ac02983a68f93028c3e44fcb9fea07347e146118af215a437042598c223f0c12c8f371f9642ba12cd0b304b2367c7df8d6f10de0bbc85c8fbf1ade09646cf90b321093f2e7df8d6f1f96017485982591b3e18447e190b71d6e162c01785af0bb219a485a87a90f4e3c7c7fd8009041242a2172c02f00b20b9285cc007000142d68598fbf1ade096485a8d9ea16f3edc3088fc31e6e1cac0e98f62a16b00bc0435085805e4212859c6111f8642867df86a91add09663088fc31f7e35bc12c86a987ce3eda089c1130329096679b8fbf1ade1aa402c8e0f00ba3bac02b82591da51aa63088fc30d523adc2c590a11f9616bc7df8d6f010e1ea43d382ef1e3e3fec43780090bb208243348f37215242be7758ff583923fd2854c6111f86172411e827e8d5342847df8d6f0d52383c02c80870d52383c8578f368d531aa48548f96a15f3efc6b780590c223f0c7e587a71ff6070477590ad848a1722850cfbf214235ba854c0751d05428e1f488668d533f2c35484531c1d3f367e68fb6a14300c40b28e3a8d53027c7df8d6f00be3f2c3088fc30b5e059471d8d790f4e1aa4775807301c518463088f36a13716741f98866a13301446e94867809a219a848c4291062202a843c59d20f941de14d909a9fff3efc0418d6e8c233f2c7df8d6f1ffe41dc6cf802f039a3bac2da9091210e383c07582450c2206aa844c0791b79421e7df8d6f210e3e5c84490971f5142467e581cd1dd616d47df8d6f20ee367c0178fff2122426284ec5971c3d42262e09088a12316d401780eb2121426e2ca8194a133383c85486a99ff61aa40d55093881a17ea7ffcfbf1ade01740e68eea82273ffc08950779f96073477585b51f7e35bc02e81d71d6e07847b19093213206ac83b823d048a3a1470780711da542667df8d6f00661f941778087077e40867db83dd1f12013481050939f7e35bc7d490971f96073477585b51f7e35bc02e81d71d6e00cc0f08f631f52424c707809f2132021c3d38ffb20ee3a1403880e09beb37d40c850999f7e35bc11e8880a12f0f8c7db50938b6a01740779091848a021472c81aaa1173e247df8d6f07ba3eda844c3ef0581421e7df8d6f07a23eda83ec3eb074540c670f90310bb141ee01e8299032941de03282c7035941ce143835f05d541c628e84f4a0cb0cf480d5045825a3fca817c145020940ae254838c9f7f3efc79b50218b3a219a74dc5bd1d353f363928fcca033065475b500980de36f27e7c6871f9d3efe0ef8f6303c63efc7e14fff8f8e1f727facf631f7f1cac7db4ee5813e01ac07145c98b6606aa223c05d1af111062208521088d09a613485c920a92236033888c840f17cc1034ebd8aae3ace3d988589d630a1c15b4eaf851e1642756c2030b053aae26083a68bef17dc103c0a1040d3a9e0a1802a98d3120c6344ea386c20cb274fc0651d510486090810490db12a44364e9b8cfe179a73fc5bf1cfd3a46262852b087d374e2608ffe9b9b103c0544db786be4082699c32705e122963ca87e49133028c21787c890db224c2c4803d10da40f41c648938b121762448ccbb1d1d220e08687c700190eee2e783ba9103017483d487383063b920a9c37302a5133603484cc90d30cec832486786f634ca430c0652141217e1bd909290ab01a484340e980d203a2004c17d0011214e39b8db690a31cfc6e9475188be37321c7c7370ea106460be8190832b05f40ca41a986e60e3a0bfc17f03510eb61ba83ac835705fc0d547698e721da23b2c7390ec9213e13b902a90531cdc817474d8e6e1d323a7c7370e9d1d9e39c8766903b0f6c414409d903a0272402c81d10091f0640e87c0907f))) (q (q (ReplayFast.packedGroup 6 0x5d4373813509e945ee1b1865b036640b28bcc53708ee1562865d0cb042545de098816ea2eb0d743b25173868204b436b82baa2e306bc77143a586660d9a1cfc39f0a920e928b7cfe71fbe05d41658764a0eb0a1c19e90749b6336c40ba468382ee1a0c07b516d8aae1e4c3b2500b89fa402a3dac35f0f6945ae193831b22d306641195167866a37d28b2c323063209f43148236a2c711ec07a4f9d80a23e7481051618c621d7a8afc3630cae1dda08ec2b7023a3a028aec04b045e06922d8c0350b1216c404387a90f4e40f470d838d0a0245228adc36301cd456682d81728b9301742e44eab80a23aaa804c3f52011455e2e3865ca13f168484f486d87b621b273ac5bb00d23fec73a81aa9cdf007c7375083a1061f7a83dc59720f51f6e2d190a280131f6c0045047a08e1d3a8aac3b109e51ede34785990c6d16562e286608227165414e81128f571edc3d54df99ffa37e272ac597007e39546fc51538b0e17628a8c7ed102d453e6e1914d9fce3fe2266c3d10999134e2698680876f16ec1db46778bde19da8a5c30303cd44ce02791328e2b19e42e2871484b300bc12c514980be0eb2253c37b06fa0ff20c9c4a70325451e1a7836a90a3150c1a08850a28b06bc18081eea28704b48a0c30302c5188630a86210b0544fe1c0837d09e544f61a582d506d6200e4018814a2771d142fa8530a273061c0c2826aa26f12141ca8400a26b125c2625133856a4402898c537085144be30f86130b0544b636786d50b0544ae6b787930aad3b6e0fa80d71db544a62b985670dc1412620083fb0b82412276dc35b0c963b6a893c6250889449613d81af1dc607bc193867f04d9448e06a846d02ee4486827855aa23f156c07a87c18f82218a88ec16f213211021d2c5a721320e9488dc0c702dd4466295852709e9445e0bb821ba09e155a10bc21b0612085a88ac27b221d444e7bd8d5f078e3e3a6b6c3d907ae35b2888cf7d1aa60f947c3510f835e09ba886c1b505d9442e1a3875ca2131f2429851078ba607aa697c53f1a5e42e285bc54b216d441609282bca2070ccc85e51018b52069287fc1b103cd09ce18081b503cd09be139832304dd43f6312843ca1f7124440450f9835e0bb287bc65721dd43d6015857d0825436e38490da96f70bec17c8b7aa1e718ec79f50f1824e1312438c1af10e209b2877c3630ef543b61b48fd70ec943ae13881c904e943a641887d482f303540bc50e7850605e2872c5391051438e08b90e1893e041286fc1f501be093241ec83d1135437632090d8a1b7052c17550d986ba1d9a86bc125056d435643f8674a1a33be43a98efa8fef09343fb8458897f168425f8636a19f14fc3a7480d8e721bc4141880d0ec9040635a81009b731cc46dc8764a0bb033482e50cd8ae21fa410a47f5849a1f5c3fa50cb86260a82864c7f10499431629a850b0aa543062d485a50ec142fe28584b2a17b07d410c50b98c1e14fc1c750b7868e40fa429c53f10a542d608384b08853101421450b38c763db241ec83d096542a60d386e705d942860dd8ee2a12f188c30b8582a1170d443b2508986721b2c3a64fa986ba3ea283ec28720eb066415b502b8a4e110a20bc809107a105c25750239fba1d32810c5a3074940663df874c9fc71b9c09a82ec82f30d5409f86f702f20b647e7c8030fa53f362d383a29f97195c1b1826d00e609c27e1cfdf0ecd3efe24d81049f6f1e8c4474fa98c7e1d9a7cbcfef0e993e2637787649ec7049415d4f378ea608ca78fc49709e53bae202845890f7190443d4eb7811a07c2754c627207d3a1644f883f0aa521ee43d87669c9f14142ad4e4586ba3f8c3b24e3b8c961d9a707c8a71fde20a241bc767106e11626fac53d0d821d326e9d0230e99372e3988db98f3a22a26cfc83d095d1bf637e87649adf0d5c37887648fef1fdc41c4847908e22b269ac5cb105934c620985309a5f227441884288af3168436e85790c651ed60d7826a8d5302d406981771b961a0e3de87d480cf1a0c354806900ce34ba354c6831a6a0194698468380b6017402f8e448d0301741e885bb010e393c1d6455d8b7606aa25dc6e10db60a1c6dc410182020a42134c07304d1129e3ef82ef04b342e4043409984b20264253825f1e6d129e073809885cb00d485884a6816f1e7c4054099816e05747b182e51f7e35bc707805901323e2401a84bb010a1e9c7fd87a91e3e3f2c77582590aba3a141638ea910c205fc7e1823d1e6e1a0c85b455d82a202da25fc5790dc112ee7db82591f7e35bc7078f3701de3ea434480b705ca02647c480351f963bac02c80870f4e3fec0ae81511ec63a142668ea91f2e3f0c1f7848a85cb026484540b98ae21fa410c40998132367c0b280b6813302dc02880991f8602e46e98fcc81733f2c7758fbf1ade02647e185b31c1e0efc17287a71ff601640d684bb01723d8a25dcfcb1dd602dc16381511d0902e60ae80b68133383c04c83f321523ea204cc0b71f6e3efc6b784bb1f2e0f442ce8e0f01d6026401780510746105417287a90f6a02e225dc59d016e09642de805107d60e9425d84bf0a4e36f483a807909e912fe05b859d00a20fac1d284bf20fa096405584430d02122a05bce3b1f7e35bc8598f631f963bac0188e0f00b21aa42ae8df51f5203bc04187a90f4e3c7c7fd81ab1e6e08f47e7827f0412) (ReplayFast.packedGroup 6 0x405c3ea44e1a3ba0eac28c84e0a3bb11a41d58456a3470d9c7f48174a2d71aec7f5c49720d121f619a8fea909f09f48b542418626090416b42ada34231b461091f523460ab44278af110fa46848d18c6d055a47d44278af1184218249188b45184218243c491dd21de0c3c28e8ee708de03543dd80f5067e04948f4523183ea3b9c8fdc7d1245921f631e846f01aa21f28eecc210f1243bc28e846f01aa05dc3ea833f024a1ef48ee4ee786761fac10c918d0156301c19f91fa909f489c19e8c2113261d045e383551dce0d8c918863d0cb6196423780d502ee1f543cf8459080a301c42791f6a46348c4773523385124012918c1fb06c6414c13b902d202a06c47414ee7978e30845a2866f81a60d5419e846f0c86370c34191f30faa01fc0f987bd0fe621fc07a824f0156069c0cc823903da17f42e9866e9cf33b9c73c82c71ea9487e2a48c06a3cb04bc88d4c6da34247d48d182ad18da47948d6828706c22bc44c789930e822d148f881f5180e034c1ac81770faa1fcc12381a7067e04942a482e7065a0adc0b78147028602840ce802aa3cb468463691f523460ab45e38af124622d1406a835502ee1f44417921f180e0cfc092854902de12142f2809523ca466a918c33b0e6e47c40fa8353180e0cfc092854902de370c055922f8fa21fac3c882130502062c15b522d81a60d640bb4c6da3ea31b48d1407780ee058a915c2f901a62cda914c391226934be19e82211a5d44260b680c92211489e19e828721ad489636d82baa44747641b551ad8bca09ec8d65221867e3b5a90fc53f0c1e46aa90ece832029486e09a8162a433066488250d78332435a90bc1ff06594856193831d1d59484e23780f6a423067c04a81f0a41f0a2c35c520d86da482e40892099fce3182903c34b06d9280648989170b0527f64fe8a010b052c163048b04a40b1d3c901cff11141480619e81330a8a05bc11782bca3ff0a2401551fd8a92403a8fdc549232d47e632c865b06c61d048fbc33d200a40741458582a3eb0c0c8d151f39b860d643fa51f183ea21a28f7c53f0c1e02d4429889d106246a28f6cfe702ed47ae2a4816ea3d302ac0b742bf8d760afa8d7c707235d479e100802aa3cb10ec20051e3867e0a1c8f044e38e8213b429885cb0d66138c38951e186c61d0438387011d59477e06a80f49d5b4074756832ca3bb19940b751cb869a472a8edc36f23b320448ebcfe723ab0d3c63051d3819a46661b788111fce466289fd13f0b05474606a8dd4a39f0e9c20051cd814a3b4c80a51cb86962cda737ce6f0b060094072504d86c641328e4c28b0659471e0698176a38b04fc0b8456b8ad6159c38951c39c1a386438f8e0aa383039c8dfc0d51bbd46f602683a6a37710dc24451b9819231328dbc48908de3c828dac391087946ce099816ea363196c2c151af8e02160a8d6c1af012a07ba8d1d1a3176946ae05a91a988c610a28d3c09508014636307918ca34b07fc84951a39716468619a9006a33f0e44821519d86961efa8cdc6570bca09ec3515199869e05da7e2c5491f89463e1a180c9046d462632c90929f8b0d0c064815d02dd318606a8176855b309463c8bb7066a0ab47e28fef1bea15146304ff18f460db2158c1ff0bf50ab663c8c250f060ab41588fc590263d92636c5e523110ac62fe8c25066a3fbc6fa874b0e9e318435d853f0561283e179836e855b30941568c6d0bca0cd47b288131fde37d46308133067e283c15d828717e60be47b08f6d0e4a3d727b2c335231d283e35d83351bea1d34630853f0db21b446288a0f090a46545b8869f163e0d340fa8dab0c7a20443f880d7049931b66128335055a0bcc1b788131fde37d4630813318da2c7c4298c51090a0e4421e852b098931b6612833505e60dbc4098fef1bea31844088fe72332314429f874d0d760bfc8348bf3092e0d2c6368c77827e05d2156c2ad18ee309419a8fc50ba63fc46288c77184a0cfc8cc8b1f0c123d9479c82f917e6075c14390d6a3330cfc8cc4ff18c0e11ec7f890ce9f8b466c63b8b1f0c123f128cdc33f18ee3f143038c51233303248cbc12502dd3f167b28fc50e563ee2156cc77184a0cd4179836f10263fbc6fa8c61055a433c1585195867a04cc064816ea19f181c86742b1a32a3142156c6bb05620ab43a6874b0a7e18240b78c5101922c7a8cac13323270e442645191833e160a8c7c34f06d9463605a82189a5f059415b4a0f941e282c8a98d2ea317049419f816ea31309f404a819903e134be350869f04f211742428b1f18a202d430784051a5d461e19e8279034646160fd8232a2a7194432a8582a23b152488e46a986b21aa243dc35b10f51e5e39c87968b630f142d851318b66454a87ac37f21e9064e01b8192a17f14d485f487380a221ca1cfc5a7073d436e1b090da84e702341395127892e43c2856c45f2261429e2a391269ec70cfc7b1444787ce111a0c8c03b03211cf602e90ac8e77013485346ab8e761aaa2f6c73d0bd945ee13b917a8dfb0d5c37e509d807e42722aec0690ab9422629e9088a1770f7485d50b9867642e2801c3352005460e3df8df69cdb39b438c87210e3e3d628aec5a522b93aae2d38eaaa217152c88543bb80f60eea745c0531d15460639f83470ec218ac30c8531093a160a8bec35d1fce3f7c8be517f9f521e4c1b8517da2ea)) (q (ReplayFast.packedGroup 6 0x441409286bb23d6301c246853f0c0e02243a48895113a3f9c3de887f02e203d433a8137027602bc01b4dd7818a375a840c0051845392e0fd826b205a033431e8e4b02ed41d631186510caa41d48a9507d82b60ada83ac74323ed375e19e8165017e47fc15b4d3b9b0234ec0758dd69d7f01b475f4f3d8c82471c725cfe121b117de1b185f68c47188c8c34197818a08c201bc197006e392a753d015064e0ada697c54523652c4e29f8abf866a1d3248bc7090ef91f760669114840f09ec0d985dd210209ba002c207000a0bcc0c8c19106dd001655f800520ea081c1a887630fba0db41998913122e04941a0854b02de1cfc58992790dae1b3c36a828706be0adc25d804b040245c40a38ea6962704941a0854b02de3d8c882910b0ec20c84193804b0f0e189434986791d9a09c255fc20706a22afc17982ff24a91fd632087f4957f001410387dd06a20db493c830906662afc91f80d31c8a1f5437386ef0fe62c4c441c247029649623eec20703230d449054005a0ea04941a0854b02de081c1a8876323d6031400282f305fe0dbc4088fdf248206443c38851221642dc36a822b074e3cb47158f0b095235bc5f1419183f60d0431382790ec20abc1194005824a41d41a0854b02de03148f58209040e1d8c14988830dae1b541d38d2f1e7a1e1c85b822b045e38ac77f8f0b1d3206443ee87c7217a001279ec1fb0682189c13c91689a5f41d41038d2f1e79220e092834111053cf609283410a9605bc3b18787216e186c115822f1dfe0adc143926d247a48ac3208ddf1e7a473432f85bd1d6d34be0929075068241f46975259834e0bb2697d075024a0d042a5816f0e7e081c3b18365109e34ba92ad24110220dba920cfe724b2471c59b4d2f9a5e0cb291dcd8501d6377a427c627109d09061208768a0eb46841039075163a0ccc1a8920ca0eb0c0c83a508390223f7c8ba5075a342081c19f812521060dbc4088fdf22ea41d43788bf0a1070be483e8bf08c2b18548494ddb825a0af2627c6e70c7a1da2504c0eb1a91220e2a5910502de08bc3b045f78cb619648fb424d8c16313a103d1a124d20cfc092824d050e0bfc15b8183040e0d7c19682010bee152c8b9816f009606bc8b882e9026a051c0a581430dce00ac4f089ef0a0212441a78db08bef0a1c19f835f024a0bfc15b8f630b5231e450491e1035e0ba2103c24d050e0bfc092833f056e468493488830a9605bc055834f0bee42dc2fe822f040e0cb41b08b71163e376688183330fd648ea2fbc12523420934441834f067e152c0b780ab050e0bfc15b818b24d217dc5b88199163e0ccc0fa836d22a2084a2fbc28705fe3d8c3a98125067e152c0b780ab06c21dfc1968d2f0bee09fc1a780e701aa37646ed8c610faa3f9c3de881101ea0db433683331635220e17f9227163a0ccc933424d869e09344418bf2a00b420c0ca424da482498409291a1049a4954934900524f546e62379270a00b0d8c88590b7067e152c0b791eb200a08ac24482a7237249cc77951b988de118c8dc5261a4824684126925524d21e1c930927b869e482c93cc36f06da0be41998ae080d701c40358162a4c30d8c9309004a4e33184931c0d5202d4986092833f0a9605bc1a792610ea608bc882925785e6495a930c1fb0ec20aac92fc277046549068d09240a4ab049419f925524be152c88590b702de1b3c313834f24c62fcc9308b1ea4c702ac32b915f21de153438985bf24c5420684081eea4c70d3c06a81770faa1ef407a845d04f61a9292fcc7917e2497c9315255a4821dfc8e58bf2a4832fc48e5c34b11070be492b424d9106490412650bd89523cb2126c125067e152c0b780ab239649c492a926d24560be459b8ae1066607d41b688111026205c3f887eb0f7a093485e866d01e949c6092833f0a9605bc05591cb23d64954936922b05f22f74717c47b140703d490487b8910749048e58125067e46841498bf11406281c5b78c750f120be41b78811102e3f9c3de8e2f01a605c409b813b1106313c8f5827f060649c2441c47b01ea03dc01780af110538be1818e2ea483049419f91a124f2152c0b7927b2482442c92e90b70bfa02ac93e82f923962cdc570910324121fa293ed27f060649f2940c0d31bbd49f615b804b1d9a49f293fc2a701ce49f606a8deea483472c3bf8bf316e22c7c17c9240a4f749e431390b70efe2fcc5b882f9246b48d41b75241a4820e9293ccbf105f20dbc4088fe71b862dba93bd00f1b5149d60ce82b6a4e70cf48b0926d04ee46da91ed23d166d49c691e8bf0a4df1b5c8c9526d85f22fba935c46f01e949a63a0873f18f1499e5b79243869a490a932cfe72459498e1a58b1d24c30be490583a4a4bf09e40fd86571f964874826525d8c4a1d7a92dc351244549667ef8d6ea4af482c1b7525586de20447f391cb18c1494e0a58e7f02aa4512928c74b24a2085a08ac149076213da088c385084d001608a8005022149460c586bb2209493e8359174a49b147c2958444a0bb436482e8176a0571474815524b869a49046d55249824a47aa923c335248b0d44921c36d248320447f391c6a3d314cc8f450238a7e408a90bc745242d206e8b7881aa47f05dc0698abea47b0be477f51eb819247aa91dc81306d921f61a7887ca4730d3c19a923786da48d640892319fce370a8fac469202f) (q (ReplayFast.packedGroup 6 0x4945788bc718421824039910503160aac3b182ad17fa12041dd88a31c7d0eee5fe83271d4e09b460c83bb09160eac78642ab9842182419d8c2523ea1fa2039c037000a2bc4610860906762f1c144832705021cdc07b82930d760aac8668763055a2ff424080730cb2336471fc48b1e3501ce5e383551d4e09c41368c19019a01cc09f8171029e38fc3e887d50f221ef410580f4a19b30943a591f5112933662d08634858b03dc19f927d21861cdc7728037000a04945788bc71842465c15b833b06aa182431a818b19b23be419681f31dce43343e882c502e93b967729080900b20144474ee59dca0c9c93e833f01ee00dc002812515e2493c32b8fcb04e23a0c8f7921f02dd3b96840927d249e0cfc3a0901d01ee430c01b80051ec604945788993178e465c19d8ee50da2304493d8df49dcb195c19f86db0b063b94697528b9fee1d9a93ec0f706c6493a7cbcf970fa149ee3e791e4a3d309c413680731d0544e607191389dcb17740d9826f1dca07ba3f4c33b0fd2225410b91e90e9d16962d28634a4eb06cc13750c38e8a430a8f0c287035e45c41748151232e4782261c4970a820e44261523f81aa11bc80b91e4a3eb3f7c8ca873906aa3f9c7ef8177239203342b881f304e147961aa8c60a3930d5c8ba82cf02e9441e0ad81ee9bc71d0c8e44d7f8092012c15e4d278a82378a076c0ed1a4e03ac0778d7ea053062c88340f7860603da76dc549067e47926ebc6ad20521b6a636c84709b5220e24f8530862f0cfc097c12f24e903de93e80f7062e220c3bf927b03ea00148fa8c20910749f493d81f51105272e199836c91070d640028c2501a6471c72287d50dce1bc437787f3178e220c60c4869834e0b9a07bc86924fa3b6c00280f7184121a676d831710d200144424869a4fa3b6c3b1829318da49ec0fa8869000a301c5fe80d31bad271e4e389cb00553b6e0028037168a2bc476d8c24862f0c5c0028037168a2bc461081f523eb034c93950e98a96462a18bc005062e42dc19f925d0bfa214401b8b4515e23044603853b016a370c87491a8862f001418b5197856e16a415d4317a32e30845a2831701ef0d64069803715e2308c30481f50ec60a4c09282ad1dce2ff43dd87d1090205c407b91f1826a41aa8cbcc23006e2bc45a283170ec60a4c63680d723e22ff46038dd78a920cfc8cb8b45015647d46e14317a5160c5c0028b451bae00dc5a28af103ea0cfc92e923f180d4a2e0028c24a47f0d6c06b864b08c610143fb522f905e08a42128519095d416619d821920b20e3a18bc03724fa0d6491f922f03ea00147b18c2305021cdc19d8317238d48be35d922ea47f2bc458e8b1f066a0d4c7f4923ea45f0cfc01b8005024a308c5a28af1184a1cdc19d81f506b642e4603854902de02ac91791c6a44307d493951918266488415e828b23211fd606987f5238d0c5e3eb8316a51322b43b4528781a63912942c5470c4a1d82941c1a705d1228e2d288a286a70d441b6424186a63f7c3ff82410ae149fe0fa8212a4fb00145a2527b806e0014578518d8bae19d285cc33b217241648c652798b961c3a939c64323e549c637b84910a0204fc26f526d850e436a3c7c78f010d18563278614a4cf14742624eb78a5a148c2624037860600dc90c466f817e08ac75b802a806f0c0c01b833d033219bc92c87530c62186c313873f0f961b54367800504ee264c4c78c0718422f1c2c1847b22f606cc61281e90de2177c2df848d1f6137062de8dc0a4c3118c06b80f48cdf00dc0cc833d000a0c0c0928b45056e0a1c4278bc70cde308292fc6f7092236c292cc1fb24bd495606990bd184942860a390a0a49f0014924cbc7239a3092920cc25238e1f5c4568e3aa47b03ac69b523b867a0ad4117816e832f0cf40d08196a45715d42bd865ca43b0d7414382e9023a484e3738135249d473637891b381aa39128cac63d21b100de18180370642435e19e90d6a0eb1bbc7224dd7931a30822fbc15509ed00de01b90750e821f2c002803720ea2f1c1aa85f70c7a195c61080d508de46522fbc0370bee375c0fd827100e6487283ac5f7006e06bc002898f132600dc8d99075006e375c0028bc7184a0d740fd8271019a05dc3eb88ad1add46ce0028e4a9d4f15343c490ee9c9730847f28c248bef0c0c002803703f6375c816826b0c7a03347258c211d4e17dc038846f023a2f1c1aa919598c21f543cf8459080a301c8c3c33d24913a9e6948c249c9740b44c7899320e9375e13b80369bab03549094d39878a35522fbc1fb067a1d040718e83004a08c40d185f69a530d74725411d850e0b9a01bc303006d01de91d8d40806f00dc002833d1326263c69c819900ee0a1c0da82b7025e047203bc0371a7206640928d2903e2170c03b90549aeb05540f34d39800a263c4c980370332079c753808d023b066419e811c9a5306640c2833d00da3a9c82a8575023b375c80a83270239349e6948d7501e23752076cd291a4e03b469c51698db60ae26e0c5bf0ef936be6e88daf058e370285ec6f11c893a9e0cc833d008601047534037860600da6c6c545232928265048d8ca0d701fc0b146fd86ba1bf409f906a931b0d6479e42a985520cb201bc00504fa00dc9138bc6806f00146108b4506b23cf4069819921020a4c156800518422ff42408991131a420419e82090526) (ReplayFast.packedGroup 6 0x2ed443e8b8a9a5b09fc0738d2d1bde4acc70680b90e0e37bc33085691e621c9c70b4d2d817237bc959900306861d0470a8f1b077e02546968d71039a075c6e78dbf0b6a00cc32188809ae338346b8866b05be087c708425d84ba0b7a90fce0b1c1a1cac6f74e6fa57239ba78dc48b1e350936126921f091218e47d552cf81aa31d2949c3311fd93c6e1558e069ae307b47068225044e19ac6b84c75978e21f45f847f58686152c3fa90b6989b487c2448e0696374a4c31c8c4d243e122463a8b1b0c1e3c6a966c54509894a4e31c824d0912487c78d4da185c24a4a6b8cd711b4203ac7084a09941237ba965c011001e038a964d2170b294b1e0698b2ca58b0d8c3a0832d00160a42961c0d50912487c6f252a783d24a9c0f352bf8a9a43ba949c10324a5400e8018c20a4a71ad4148524f85060b661aa82d8a3d70a6474c51c785320222880c143220145de1a191eaa10715141a180c522ed40461ad91c69c971b045d147f5845605ba05cce4b000a02e45db925323b502e6725800501724acc3fa92ad1c96001405c900305f6263459647f5800a4acc3fa81af000a4acc8088ad106664a4a808c00525660cc492747f5800a400c17d87f4a0070bec5d94fcf86624afc8084fb18662420c94b42a386620a8a05cc191017138fe0fb80ad04312c163049002849b2c141268b1c901b0cc41998ad085af0cc41b64241866a1d3a05cc0051c9638fc05c827b000a02e4120834724ba301c85b86130c4e152c5e38c250de2263c4c982d70caa19ec6d484631f610b5e120910b068e152c5e38c250de23d04388923d0b9a44a41378127224e05bc0268ecc84832f1c61286f125662e2c141835718460ce43618fcf04821d346fb8d6f101a229c3fd82a10a7e08349618c0684831bc41ab8fef05ad02e65e38c2517160a0c1ab8739168a09041a390b724ba17f43138c0715e20cdc05a81f5017109065e38c250de24acc1ab8b8b18460ce43618fcf048222543a6853f101a301c0fa92c39f8a2bc2120c33904813f3e7b78f6d247a1ab47e75241893e041419485309c9b172c7264e3f9c960c0471f835f035e09ec61280d5052e1fa419387d704da22b48ca4e3f968a0d64920480189220e1425742d7914e1f4440087690fd238fc16b52c183ea0cdc3c852838c52463a1c7c339071d484e04681eca1ab1f443fd82a28feb001456887f516590a5e1af81af06ba45c490982e8842b1fac3c8829704291fd60fa87f4848f1f443ea87910fe60a0494182468af33eac2bc8fae960b43543038b04a1ab435458d5161868a458295fc1a710054af6358812e90070a0c1a58ee510060b5a89cc023003a44e295dc345065940a62d386e0a0230bec1b688150f3a4044814872ea573008c00e80e090d31bdc2808730814f029c209431386260a04434824698bf1b1c62f52b78d621b7295ac70921291ade35b849f0521420e3789082a5674acc5c582f916fd4ace17d82f7178d4ac6083829ea55f0a3c17452ad84ee06bc1af8d28a5570a0c15052a984ee06bc1af902ca5170d44945513d850644f2953c0950bcd4a9624582ab1e414a8e0b081eaa27b0bd489e40298afe00a4148505d9fce3f7c82e52a186624a5a120c2830481404614182f520214a7e04881f0a53b060c0c281e8a5371014231845884831ce43788240a533093c408529786a20bec1b5406986ea01a294ac66b0e5d4a4e002924f176d4a46002923f17654a3e8dc8beea51b308493ed23f178d01160f4804503dd494e17d8c24a49f0d447f6836d019a20447f38fdf02ea45d486c81350dce18f46db523d8d5a1c3a48bc361122d1fd61ac87f4a3cf17042c151e18d5a44a438748a59fd231da2aec1af1b6d01a603488a50ab946c63da832722e144061469170808b0114880424f9fce1fa2125c24f061e092a6f5c6431bd543a63e78828a0bb0d7482e4c7786aa31da7e7c5670db90b6609f82d91f9e05d2808c36720220a826e5c59b0db922160698b6e8093012c02482b6858b361c6a180eb1bc909461998214840f35f491e8dd0825f19648d840f78de2372a01bc33304310016039834101ee00144c98303006e2f1c1af91e1035e094201bc005006e3084039925321d100de01b8303000a264c039874701ee09ec44282c5249d00de1818005131e264c03990e906821cfc07b803710a242dc88586cf0daa081c93e8bc7050e0d7c8b884bb025e051c0a191e6a4fb3084929c0ab247d081e92e9153040e44ba928cdff1b2603ac6ae521f88de118c626521d8032003c06551f586ba05d28f7c3410dae150c3b051e386ba45ba3f4c35d02ed0aae23782aa84a34874612407381ee1fa41af828700e60bfc002833f024a264c4c7919704a20ba490e91e318490946143835f218606f41288de30b0543563078c4c89bf144c26f50cd875e0ffa840c20101823732772c34b06cd1d2e106874a8fd300145e38c23006e2bc414990811842182418187e91ade0ab45fe85d709023b948f2508180e609ec07b4ee78b3e166c15e47e9824a0cfc01b800515e20cec4538fdf0fd63fbc77387e904164942039c30300e53b9686a87d49c7f069c66cc63d019a09ba451c49707770e448254073800a01cc07b8993058b0d7c14381af05d245c419f8f6323c2494a039c07321010aae2348c3480e70b14772927d067e03dc01b8293000a))))) (q (q (q (ReplayFast.packedGroup 6 0x462610191889c770d6c71d52dd806602228c0c54b2301432e19b90caa08f14e4823512586be4492090c399024200aa7e1cfc30aad4b6e6a783d71ac931366268ec0a5b30cec3a649bf8a6e14d44df45098a0614244ee52d795ee44ac56c4f6982323da231bc0d30c6d4b561ae916ca5a7214c5104e159c2a1562968c5cf0b054b3e26384c50db24b1e02683a2a58b0d743cb4e4b8876392a102c2050bf54b0e8cf91b6a57b35bc5ec51b79a9e46dc6b252a58b461002948c3410ec13f0e7e18856a51f0d446da528d8ab64896215836e8027008400980ca8b230a2c2c851bf830646fa90fc54b0ec134be1a8879683430cfc697405583420152090c49b02413c9e1458f26a4070f7c7bc51ff8c4e47ba8e1c8d508e2233a8e0c3810afe15d438784f0a33f467c7bf83c71f2546fe0c38232a37b467c6a791b7878a355a8cfc3d307be3dca8b4c5370a6a300a8aec5370a6a2d4a4f3c5390a6a279a1a9c33506a535fe6bf8ecc9ed3127c7b4514b8a6e14d454542a786821cfc2a5832d054e1d8208ec14b0239449e23f84790a1630b2873c5390a6a3052861ce4103d9203e4078818938714dc29a89c298bb14142858c5ca1530d048968760887b151c21e50438a9210f2817c7831d96152c2985003830606140f64ea383063a8a7fbc28706c20b9a090c28902413da6144902e8437086c0b942b98db20ae2793c6d10b213c6e29c853715250046008800f01c13a9e11484ae9353143c28589a89d4706140f34e599f1a3e641e98d5c9c97168c8de4e1986c21c049574e15a09e05d2708ce4103d5383610d81749bdf1d041438ea29bdb14142858c0e9b9f0ccc19a89189b7f31dc5974d8598ee296a099c545067e34bc0999069098a1b644334d818a7214dc6054d71867e40748ff832c9a5b20fc2ac4a7f8a16143c53f4c758a0a142c54b4c4d848a3c9a3ffc18303121ffa58dc33524062afa440c19922951ffe2c0856f22d11fd67928d8104223a4a3b4c34f0d67156482781768c6f0d6488b45c99d820b1c72d45b58a1e142c5fc456b8a7214dc29a8c4089bf0d3c88b44cb85761ab48cb9224865f20fc2ad42e186660cd451742d59bce35140758d88855b2ae419d8b4882e30d640b842ab88e64632134c3511fee3e22132c57f0ada1b8212acfe71fbe1fc40ba8769049204d4854424d89be20a211fc5431b761d720b8cfe70ffe15c40b8823f05a9072638d8f3e8207051c0dd82ec8173035494940739d0605ba016c0ab088900a6080832c80130014004802d017201cc1a3910b216e16840818029237d053e21b8f2080531d040738363227200a43bb410380e6442c85b85a10d76152c1a3802d2566002437386ad0dc2049c0b780ab251a0d3c94792a5252202547e74073805a002405c874123820d8c03987790eee3d042a692cf237e0334081832f0dee3fb460c410384d20994764832d05a6398c0388103029d01ce95282ad1e7e03546ef807306862c6c8cf8c5e80e702e48e083630e8201cc8778265065a05fe005925280e70ab479f85250b6900b61618009254a0efc04a83011a823bfc8e0823d035e45140f38ec90bc601740bf87e505de021c12c802d006236147158125200646dc06481a4805309941968029257900260028009221642dc2d0834701721d040e4807306c609dc80e87770bde095432d832d0d6204bc5008993129e087e19b900680e7442c85b85a1068e02e43a0827f22c21fd410f807302ba1b84358832d06c24acc07392c28393002488590b70b42152c1a386ad0dc207241798127060205bc05591db2519072606a81c883bf36840b141c98172002488590b70b421ab4370807304fe0d1c2a5812702de45740e492b31bde094c96241c986c61d0438381af0392078c2f3816305c2430c756863707020eea0e4c1ed011a3a0c90f4073824e1fd2004c073001202e40e483630eee097c0ef81e101aa470a0efc0090392035405c83630eee097c12d8def1c324acc39082e91c1a0a3c12641c98392035413f8fc501ce31320e4c0d50012039c6f78e190e46382a004c0730556002405c81df03c2072418082ad047a05742658c5f1fd641a429286b321de196c38944cb9dda35cc7e38e3d1f8213262e48e59088d0ab66968dce855701cc00480d504ee02e415592b31bde12f47538c750ad613247988f6d0d862e2c8338fec855702e438081af055a093613b81d703c6372c2658d7118be049c4409003049a464c78d848b055612f47d648819bde12f47b444cb817208f431e90ef0a4a132c2dad06918bd132e7b68eed1ae63ae480185b5006622041df848109163eba156c277055a07b47458885099635c48218c5e9ae3385c25e8fd0899708f405c863d21de149428e8d7118be049c2654d719eda3bb46b98fc71f16400c2da80350bae2202442c5a90db90ab604a848b05563e8c7aa829b8e563e9a004c29b060207240e981e103be0c0c13f8209055a221496386c302ba00246df8dce855b09fc0ae8fc504120bcc05c87631b7e31d46e780090ad613246b89083055913265da90e718d50ab63618d71055a0e8c2644dcf8d5a1b742b38dec9b7f34b40048feb18bf35c462f8bb49ae31b0c72540099dda35cc7e08e3d1d723f1c0198009088d34b631d8f1310fb1514893429b80e6035405c80e71bde4acc3808d2d03ae372c6df8e170536) (ReplayFast.packedGroup 6 0x1e429485ab03060dec29187450a5e3934390930d1a2901e602981d90ba607bc03c930900ce33043908d070b8a3414040886b10de3fec177873d193201c467f83e7088e09646538c91010b0894439408189a244c203cd3090cd203a403c8d030cd634142e287211a0d01e698485ab06f61d1429785290a46060c72685c70e42347c335809880a7019c0ec8c81197a133466f9309010233842e085c703de339c67584fb2612171c67585c119ce01e4029837b03060214435886f1ff60bbc39e8c9719ca0f9c2238ca501fe00ac04f85b6810b4c242e08ce70b0e1692040c08109b2339a040c4cd19be4c242d681d9190232f402e80670ba60f4c0f785b30102338c2d2886b10de3fec17781ab089a08f464b80711da6323c01780f1010916968988ce901d21a4c678408187a61d1439f8081226233a411386950b4902061e9805d0e8221ac4378ffb05de06ac11e808119d6114c64b80711da616de12c8c8e8b6719a40748ce90cd633ac2e2930b19dd13362668ce109b2339c0ec8c810b62339226cc1d7199d13363a2874303060df42668ce70b3e479a266ccbd00ce076464084cd19de16e41be85d307be07bc26c85c719d6223444984fb8cd219ac0748ce889b31d143a181830b06067c2db44cd8e861d0427785cb0e19019e0ec832506520b9c26681d700ce320465e8ce7196601742d984d919de1c5c3f18cdf10aa1d0c3a088930cd203a481284fb19d1223602e885590de0bbc16e47e383b232040eb8ce70e861cfc42a8ced0fc6066444248558e4a33923f1c52903060dec29187450a5e16ac7268ce12266329401884d319c91c5e1ef83d319be33842e5930889b307640338c81197a017465984cd03ae339c84687e505de13642c3871919da44cc6bc8ca48b6f1d0c39f8719110a33b226cc4cd03ae019c67381d9190209f41138ce909b2161e1f38ce489b3161c65e8cb3211a3fec43586e70b6616dc2ec84d909f719ac6754067899a019c27d81d70ba31c8c68744fb8e42019a074c7450e7e03a226cc7450e82455a074c2270b49019e26681d706520c9417381d90e861d0403380e924f2322a074c37d0e8a14bc2948523030603a46628caf1996016c2e58e4d261216a465f8cc905ba330c26c87a881d3017407485cb1a3a32e474f87e505de13ec1f38d1485bb0f7c16e40e980ba0df43a287430e82060c98485830b5203a43f185d10e2d1f8e3938d228ba31d0c29487410a5a1c3c27a40e981d233e468d8035010e1ea468784d9a07a42ea074c0e919f20f7468740e987ce0f7c67b4067899a075c194832505ce076426c93091906019c3a1874101d21c3c64540e98fc603a42e847e38e861d043878cb881d30b1c3f180e91d3e34023f1c7430e821f8c3f2906f05de423c04384cf006a1c5c67d45d18e861d043878cca89b3076403384cd03ae16b426c8cc518fa32bc66083d310aa17443d3485587a609640438c8d0062089465191330e4e33222e8ce1b111a330a26cc1d900ce13340eb84d90b8a34746458cb91a0e0f4c74f87e505de13ee12c80870e4e32540188d23044a44cc65644d9899a075c194832505ce1744294852d09e61d0438844d187ce33fa266c329064a0b9c0ec85290a5a060c0f7859f227e13442ee85bd0b8213ec26c8c8b19de332c65c8d07099a345226cc32506520b9c6678cd306560c94136874110aa32bc66382cb09b2258c5f6864117d1215642a8cb092c72cd43778b3a90ab0b243a084d917da2fa4391863f1a2113460c18329064a0b9c0ec81ef0b3e44fc3a28743261213442c145b7997a32cc670885519dd13461be8329064a0b9c2688c81197a32cc6728ce12622337a268c5290a5a0df427d85b7195e33046618ccb09a20b2c4b145b786fa320c294852d09f64c4c65c8cb70b6e32d2989c37d0e820b1c4b789630dde322c6838cfb1a2a4c4601a84d29907320c6438cff078e33da641d31119060f44679531187860f74642513f8e8a1d0c29487410b7e44fc38b530f99e21c84692530d8e3e1cac677530b8e421c7c67241d983b207540ee8cd7199e1cac66a53098e8a1d0c0c1837b0b56160a983cd0119f20f1c644530588ee181c8235303a6062abc3078a90a607182c3048a9282e30d3c198828306ce05c4408528986b6370c32587d725114be61a8853925f14c0628592ff8a6a155a97ec6410f2d488624180d310c13d361a78db49e93037c9104d5b8676182482348618a721aca3efc0d508da1da21dec0fb007604343e183bd1ff61f7c43081949aa7354c6ad8f7707ba3e526a9cd531ad20f1c7c24d5387860f446a94e698b7639a276fcf4d07863d2276acedf07863b5297dc5590f2645d2617cc2f150a11c45484c2f88fe11e46174a7d88fa120c53e5183866218248c15299a5320dba97cc3350aae45b442c88631fde1e8c97bcabf0e3a0daa76bc28705fe3b5a724ce49157d1d2628586c10a7e1cdc24890c510ae21641148fef095e1d2420c8808a5eb21fc42e52f38a1e156a978c32f10314bbe1b18776a5d30bec97452ed8ab610ac94b50ed86a243b2134c33105f609a2975c61921254ba69128e4ea5cf18ac3698760a5cb0d747c452e38a0a155a939c0df24e520f684486cb10794b861ad916ca5bf1e8c1b7526f825a49ba878c54521e146b618091ac8b63017c2d851c586aa4712880c3012201)) (q (ReplayFast.packedGroup 6 0x23da1e1c35122d90f064f0837d0702075c8e0814b09e50ede241855885b7370c45d426188da23ba0f2c549019211120eac8591fde42220e9c4790ab106ae09a8fd4832b1e4c2a9415fa1e2260a0acc37f06f643f2072c9d910a6247a01fc03f02b20f240f2815f01ca0dec0e981e31e05057e01f8159079e07940d5837b02be130434e8f0682bf06ac34b84c082b30dec0f2837d04c23d0c01f81d302b2057c0ea850f0a1a0652130c37b03ca0df41308f750e5600fa130c1e503a60df41bd81e31e01079601f83c307aa0b6c0f281ab007e0f6c1e183bf06fa3c4434b848a83cb00fc1ea83db078606ac0e983bf06fa078c1308f8e8357074c0b0803f0356079401f81d306fa0dec1db8f7702aa056c71a84a90a1e06521dbc37d06f60f0c1e78f8702aa056c0e88e711c620edc76a41e586fa0dec76f41d5807e133c1bd8381259a112a0d5c03f099e074c1bd83810896056c966419586fa0dec4f081ab13dd03961be837b01ca3dd41f08f7081cb0f3c1e48f7a807f074c1bd81d5007e0f1c0f183c0807f074c07281e503a2078c0ea8ef51d8200fc3ec8ffb1d1e05542e4403f86f6074c07281e31e0a0774749803f089a3c942c781e51dea0f2c2b6857f20f641dc0ca8e251e520a4c85b81270dc50f2e07283bf0aea15b434b85e681cb130407283cb0d3a3c8a1e5cfb501cb07541e2837b098203946f98f050d12114c7c140e58982007c0ea837b004a039413d83cb004a007c072827b1e45113622684c10d2a1a3479144cd803e009407144c1877e122a226c1d5077e0dec1e28f050d2a122a0eac37d03a6075476c81cb1e1d07561be81d303aa05847a541d586fa075475281d31e1e078c7c9815502b639cc7198e9f1ffa37820eac37d03a6075478743cb878a3c121e0cf1707823c121e3c3c71ef20f147cc43c787960f047bf41d386f60df41e383cd03a611341bd837d078e0f342b68575077e179a226c6971aa50f368cf83d107ce0f747ba43c783a60f342608697078e1132260c37b06fa354a256c54d0a610f1e1be837b078e0c961e183cf1aa1074e0e98324889b0df41bd91b6879b0dec1be83bf0aea15b41e691bd0bce35921e6c56d0aea0efc1be83cd07860f6c2f38d58889714244f784ff13c1111e0a884f2879b0efc1bd8d4f0916074a1e3cd4b071b0f6c6ac432586fa0dec1928d4f1aae0f046ae432586fa0dec19283cd07b23dca192c37d06f63de41e38f8c85c70d5470a42db83a60df41bd8f7107b63e3c0f18f0c83a7074c1be837b05b50b761ef8d3885b70b6c6a583c91a990b6e1ea83c31aa9074e1ee81d2823b0bfc08e42af86b2488211ec27920c9076e06a87e883b323a4002894e83af14144ee41d386fa0dec1f183d11ee106a625681a8810703ac04141c38b1617620d5c49724ce3c7a07fc6d71dad03c619d86090a721d3a074c0df1261027e01f838c813311342258ca0810b13cc38840798cda17a2038c44f1931017e2e682db0e1d014e4f9863f13f500c602980710062070c0e081c70306017c2d48cd7199e1c9c66d407180620704669405f8e8a1d0c1be92d080a700c40e081d918fe00c40e081c719ae00c402993090b9a017c39587211a29017e01881c30382333a029c0710062070403c8cdb00be1d0c39f85a905ba1ea481e86db0946014a03cc03103823342038c0310382334401881c30b621c9c67240678e861d0493c40538b120f7c863403180a600c40e987430e7e01c40338cda80e31c9466a4067855e2212029c03103b6074c66b4031813201e402980670e8a1d0c3a08183006201c41be85830b52346c04284ef0e19021638e8d1c80e3026403c8031261233140ec8d01260e03c43a187410e1a1c3c26782c301fd00c607480790132331402e81d903de019c3a085ad0aea03c42e585c51a0234640188711058606b43f282ef00e2324c12c83d11a1d01c668c8d0100e2114c64f40718096060c038809f001600aa018c4cf1a1e1a042298035005e00c464f8cf9192632ac038808481e301e404c80530ba2347204cc0e900a614a419283290a5a060c0eb859f013203c42ee85bf0bbe0ba411e84f10e8206ac1718bd7179e1bbc69242e38e820be460086f11a490ad65bd8bbf05ee2e0a11ec1830b3e026466983d11a2e06ae39f87410f0103c60c1859f0132075c074805300ce07643a287432612160c0788cf3006a320c3a18741035633046838e7b0fca0bbc43240f181e20f1c11e8cdd06520c941748741056a0b8a1d6c6f112b90b8e3918cc2856b0b244b786ef01fd08f63a1874103571c340a5870e81ff224473440f18e861d0465f85bb01e233ec386870f099e0b0c6418e8f19764522078ccbf1cf61f9441582e319ed03a603c81d91912075c63f40998e8a1d0c1be91e680f301e402987430e7e1cac3938d130b521b6c44282b51d6d020685890c680f3014c03c808101321cac3938d12813303a4260809881d303a43958cc281d30f4c02f93090b5a1d0439587211952345401880870f4e3fec70d8e8f075a0b0c83c40998b561d0c39f86da8103014c0ec872b190d01e62d5837b03b2014c3a2852f0a52148c0c18079190a39343908c8a80f307642e981ef00f2020468180e90d263422040c07900a607642e981ef0b560dec3a2852f0a52148c0c18e4d010203a4349930e81031c8404c407980a6) (ReplayFast.packedGroup 6 0x5dc06680630b76056416d836320a505660af834f03b20094891406383b2007c01282610ab6218c3d184cd02bd00fe1a78e0c804b0764012852f03ad00960ec815f07020df400f854d09e604d47ea8fe710ae0dec43e83cb13ce21542ac401f83b20dec00f802500c600fc285887d1355018e031801f08a21b9c0ac803f07590566012837d029613da043ce3b1fc2370a038c33125d9014e17f9072804b009402980630a0a0762031c45103b2057c84588ad107e007c1a8916d0ab614e422e806308fa05641e3405388a207640af908b115a20fc00f89b10a1e156c23f88e0804b007c0af845106a2076401289b10a1e448c47040258dde114200fc0530782153c012801f01c607641bf838100e247f481780870e4e381a1e0c05302be11441be837b07020fec1e0908b115a1f5c41f90f103b6076498088da87830df437385f680a7014c0ec815f08a20df422e84850afe156442b8fdf0cf6057c0ec83c10fbe23821e0c15f04ca1142029c15f08a207641bd83810cfa14d40298fe70fae215c456908b105615d422e854f0ab643c41e0405383b219f40af8fd50afe14e43c3845106a20df4415845d0ada204440c8fdf0cf620fc84587670ab61354029457f83b20dec1c090f1138515b63f4857f22c215b42dd457582be11441a8837d0dce13dc09a814b1faa1f5c45687670c7e15d233ec1d902be1144415845d0ab2215c7f38fdf0cfa07641bd83810db643c40eb46db82be11441a881d9105611742ac88571fce05dc697878706fa114c7ca457f83b623da2b6c15f06a2272a228c15f03b223fc29789eb088b14d43ef42658dde422a0afc8c906f60e0413289a5110a057a132c37b070243c40ec8261088a1d042b6857f06f6260c86288591fde09941e591fd201e267c36d878912f605b43608e231f16108c6d2426583b209844c18535218a215c4218fe70a16232400f80250a9a262c071849124e248b463080d512b224ac188821b1d7a04d4132828705fe45c2132c983002e0df449f82650d8e37f42288e12910b0d740ec850b224521ce241928c90d7120c97848658dce402a3f1c5390fc51e9e42891ff0f0d1dbe241855a8cf73f9c7ef867a8e4f005c1be8f9108a63eb2038c01700e11c8619a86de8cfb0df433dd08b0dce06ac27b465d86b64bf20cac1951add16ee06a88b48af71e4c8624575942a35bc4b443f786ba448a1e2c0cd223d03961ad864b01ae20da04cc32b07ed01c603880991a1a114c64e4071802e0df4682807119f9005e0ec837b070243c407280170aea18f44e192c481cb15d4043c46d08be2352031d1c308f211fc4d3401780c6021c00b857513b2039433f8687002e0df41bd83c507f226f21e2c37d06f611c478c8f03078a3c32072c063002e15d44ec845f010e3c8403180170aea276429b855910b23fbc33e827d01c9021e03180170aea16ec4d286850cf615ec22e863d069e269485b8087066a36d2072c0e5216e28622ddc57500c61a1433d857b08ba18f4962457ba16e16ea2bac57500c60dfc1bd857b208619e433e8f208af7018c2ba848500c61a1433d90b7002e18f42bd865d007e26f232ec539258915ee01f89b88aeb0dfc1bd845d2086018c31485fd08ba056400b8575078e46544538fef0a721d3c19d846d116915d623688fe899b0d3c4e544a7894e13347e4871d1ec1133638c87271edd129e7b68fd30e423f1a1fbc03104650f266b6911080c715ec2ba80630cb9021e4cf8d2f1431018e031876f07961e22031c57b0aea19840ec874107920dec1c0848b091247f42a684cd21e2075c70584a707920df47ca806306f63e1401f857b0aea0fdc6b48035010e1e9c7968e7504b63ba20ebc50b03ad0f26415922b007e26cc0ec846b10ca15b43a0857b06f6403c8fe83cb02da269c319878907923eaa432c1d9007e15343b789b10a0a3e8a415c37d06f620aa42ac26103b120ae04a83fa8fcb0cd486747e3866a3722130c01708d60982346c5390d191f6606a8dfe8f7f12247d1447d88fa23bc23f89b288fb120c23e88ce8f5330bc23b8a7c8f030f4c6a64681869e448a1e7c55503cb20c442e401783ca1dfc85b8627068e49742a58017004a032c0b78125079d079622287410d0247f42a681e50a7227dc47b8745869e1cf6282912283cb1a043a091fd0a9a079422287df11c20b8438bc5050dbd1a062dd8681088a1f7c46a46818b761a02371c4791e99167e1b1859e8d031114340845f0d1b0cd47a646818fbe23da2ecc42b06d5174617c836e8b6f117c2ac4445919216dc2e8827b04fa24ac48480d706fe0dec6e186a90faa25ec3de80f50156152422245d1919216dc00f80250bb225d428780e3224217422f4c625216d17662f284a7812a129a2e8cdc323ca24ac4ac8657221d17266ba82e68b7714e429b89d48b6f11b4464452f824e14ba2d9d10b0d261d822d8c6c7201916b61a28ea8879f442c1328127079d05662a3815883cb0dfc1bd862903c911162228695087d16ae0fa80df23e510a623084288b4b049c8bb459f8cae09c22c7c6272309161e7ee91468a5f0dec1c092cc8a130d1c0b744ff86820aea27dc7870011136614182f709a31bdc16c41d9932623a405c81d889830bec911444d866a4062225c3390f7e42221e7c37b0702150c26243cb8e7e152c80743c99efa108c6ca43c788da))) (q (q (ReplayFast.packedGroup 6 0x20444808fe71fbe05dc6b780cd123a0d8c135408580d20bcc070824302ae05740b08185030607ac042836f102a1e744088fe70666174c0b381c909f218d438d850b0e263a5c14e8e288e2715dc2c087130e1e1db47f5896913490a7601d829d022624e409b8fd48c6b06140c187331cb638947498ec105a60a7449c44f99d8a397c7138f291a7e1cbc16984d50a1e13e20e4cecb0ba60bcc2b780150b02008c35d86dd0dc21d54397873512d20d1c373850f0a0a05bc06588cb135a17941dd922d1cfa1e1c29284ed125d059e8f28964810b021488581671fd6269479f41678aee16043898f2d03923d02042c5770ade00542c080230dba1b844b483470a9642dc251834902de17f41d280ab0196204c92e843b0fd6179c10b83bf1a82398c0428f0a81c301a4121815d0ade00542c08023127a255c4c784d9130e03840b386dd0dc20d1c2a590b710fa42940b741679fd6442c82087af12fd0386121895700d224f426c8987131e06140c1816103d605740ab856f002a16040118ecb02ce0c64070854b02de032c46586e112fe1b1c31a48cb8aee160443e8497072210e44b1888f8a9a1c3a31acfeb12fe142c79440e1931e24f42b78185003a1604011899b0dba1e0c3c486c31fd61dc41b185e51352249c0708c4d1c11059e49e856f0b0225a44cd86dd0d8644e40b3892684870c0403441678e6e25a419b857d0ade06140c38189030607d47628e9519b60cb40b58167134e223c7138df70c6a19e414a88951e76090c2b8488f934e3cd22e4c0d31bb901a62bb856f030a06240c1929d1d46056c9538155012a25ec03485c905da45c4386831906c21b9c15b888f129e007401180e106c20d244e588111fbe45d449b895301a60bec6e8488f916223ec45e833322ea3f5c94b406982aa174c0c28069118222c4465834b05f20ccc472850f1d9e399c169888e80d301a4485890505f2244c287847f1e9e1a5c7ae406982aa056c034417b841615c2034c06912b625944cf834f0a1e4bc44e54069866615dc0c2801502f616040c1802306960be41638e211ca60e946668e8d1d76333c38980fb00760b34408857103ea07dc105820d00d235f477c8ef102da032c21883b892f73a8c0aa85770306056c2c0818912f6255c4dc913906320d8c15b870f134226d449e49b992ae249c4628185003a008c07080d31b5d25ee4628ea302aa06140c481830b920bb48b883610dce249c0698e45134114262a58508911f26e41b547338e6625ec44749b99f6e1cca164c33b26090b1e4dc82c70592394a163c2d3058e3aea4dccefd058e39824dac6f105ee3bf24d9c50f225526c624291b48fff0adc09687fe93571d9c3368558934f360c1088e94934b26944a886c713c5269636186c1128d267e4ad847f12c922864a586c31409227647986c311791fb63188345237d00de44e88a10fda1e8c01b830f06d1260e4c189a0932723ac06989329317035493549839fca26524bdc7a3228d25d663088fa92df1014848458f84f2163a4b4c73f068e4072386c577030a16040c482e705da0d84386494192821b0c4da49638aee007483084f692bb1e1c81f495981a64a624a7c6e7030a062486d814b123a3b8c9438900927f184c49f877b0a3a149c81f831d0bf524fe18c8323207e14842fd44e78aea139a495c7050359247e2308eea9213195c3be48ff8dae411247bc46508d62a12477c1af1d8523a655686f114c923869818a25145a181c51748dba2ee05bc2a586328b7b0c946a540838782020c2de83f891ab04fc17b86f706aa4002467c50124bd232614382ff057522ee318918e916b1cdc29e87b288d311a41d5845a914f080c97546b597922fbc53387df0a721ad45fa48918a96045c0b746b5979222442a5834702de049c35a8bee91232fbc5e480ab069e299c446cc6108da498a442c6d7240247ba42ac50308fe156a371c5370dc520f628683850a7612da41dc1db1057413c13047af8a163f023bac7050dfe0f0210ac215071d1c9e19a920482630d1c2a5813122351ad62228be48cd713f42488555045b1ebc25941ad8a9a1dd202ec03300ba37e40d64223844608b419645c58b7e1ad41e042c785960b1c76342c99cc20b24721459780122392049c093011e00aa04fc5c5207e17bc1e340858b2e0214728809e810717bc2e383c0805f016401780828b1321841829046884716242d7866b084640c236dc04d1c960e9c2d38760824317c40518412802f005c090469b802e42a233ec0171ae108fe00b823e825f005c097466f802e4642310c0170cdd16ee00b91f88b1b005c8fb4583802e3ab22bfc017242915d600b91ae8adb005c84b452f802e4602294c01722a5148e00b912e88fb005c3104451802e44b2095c0170255108600b8e80883b005c72e43cb802e36ea1e3c0171b510f0600b85828057005c01543ad8bce1a6c0f3438180de20ea1bfc4910a7a20f2042c0330b19019e29487410a5a019c042437d8e86148c39f852d0dba18ec2d384c486f718ec78984c485b7035450d426188da15620ecc16f098a131c02685a7085e0e8a0ebc4831b69057e193831d056d056672590290ec1018e6038c51173209a46224025802e3864097401f803e00946c9841d1b1d009621084231ef1007e7cd8d97083e3e0200bc02503b2007c0af8017069e09842ad88571fce) (ReplayFast.packedGroup 6 0x2392163cfe71fbe47d4121cfe322e906261638015118a23941a7818911ae142c29a8dc9066222f40928562831300541a7818922e622f417d833106de468c40881351fce090c38688dd18ee2302121c12712d200542bb887d02c60e0427b82430dce0d7c3848900858f005446288e5069e008c179830311b60dbc45e881110320cc426c8fdf107e468c46e8d6f260204d447d88d70a9a125c2a1909502ba0b1c4b485090e761db485b49c383364962352c6a50bde1a9a4dfc0fb00c21e2a4dec28d21c1044e07d81128873153424b843910f926e613c901a81030d1c90f4035806a0202172c3dd05c926d617d85d89363142c36f49ad8a9a26b2401c331100518d62a089b0844700c411143d786aa18d20d4c03d03510c961e8832485bb0f5c16e49ad82964ad22bfc5e30afd24fe3bf893e8b8b06242e2490986c6242207fc34101fd10c62a392e68657166c798431f86460caa090c4310241026618f8098934f18748d2499f85f23f3a12ac35b04a91886062862093271cfc93b4313861a0c4a401c2f51005260e1a68dd892ff0cc489e457f86064842195c32b0afd25ee2a684ed114e1dd24bbc54d0eea1de24bac4650ab5257e17d83312445254e0938508928f1e1c85b49439396204449ecfe703b51e4e727879325c924e6199900692671dfc92e492d9c9e20e642e87bd13151fde0fd928288b30d3428a84590fee20e41848ff08bb317642ab491da462215a0bdc34502f5244e39f92ba92070d8c19648db860223023ffc3030ffd233e46791468f433fa47ea458f8cc643720bdc627237d03a64cf8359124d02161a2858e802b25a41a48015010a0d142be85770ade16040c1817b0b1e0d7c0748a0b1fca27f2074c015010a060c1a2858f130602140748183068a163c4bd801511b615643d08863024a24143d18a0e91b702140748537137e273c0938509015646e23d0c55910c61e8c42b8db506de0cc44a9916f127105ee04280e9069200541a2818703060d943d08627047202ac0b2817b11b624c4493892d1246248246dc8db120625dc23c89629207258c92183311285236e4a5898f134e282a3d0c0150afa15dc2b78581133e1e844988a0b1e7a27f23d0c08501d225ec44b8509024e04944df87a101a61da244bc97b015605940bd89630f4324b449989210a6e072619881d682f70bfc4824015810a0d1439f80e9002a442c85b86270b2e061c0c4832d06c60d842be856f0b020724370812702f507262be856f024a05ee46d80278156234200ac085068a03a40c3873f03120cb41b183610ee21dfc0bd80ab02ca00541818904802b15f42bb856f002a00740138581004623444e3894b131e24c44fe92b308f60cc406987a1112d05ee04280e9030e0d1495c8183047214242fe815b02ba049480185d309122474481836f102e21fc0bd8de50cea264a0bdc57d0aee15bc2c0897b08de27f2074c345030e060c31880c904710216074808481e702ac44640e9802a008c0bd80cb02d625a40e4827f24ba1a643bf8349015606141b28301200601fc0aa82ed0dce244c3dc80f3111a03a2489cfe71fbe1d944ba41c982f625a41a4816506c609ec4c192570ac6260c0e4920c8f6f0ccc92142c782ba13120bdc7b70ade16041a38509024e04940bd86e1250905ee4b4834902f6244c4c7829f866648320bdc9ad0a120494093815102ba041c4b48349030a060c4af82c7053e241c4bf893d132a268429a83370506120c39c92fb05c6156416982cb10ae35ec0bd8e88858f0d8c3b6827f058d0a7e1a481c906da204c408829f06920db4486c819107e098214fc7fb1fbe3f9c0e481850a2e14d448689e9128e45bc7ea91c922ea0a7c3c882d3041635ea4afc9690692255c0e4836d103220fc4af83610f0d257e35a895f090643124abc34912ae0d7c1b0899e935b14240928127068e1edc2a3875d0ade160437047b793520214284815d024e04943db90028b670d1c2a585b28f6f0d1c2a5857d0ade16043db86e10ec1250e4a58479128526a60ad85088ac706240c18562934f0cc4922493786a20d3449b4641932a249c32089a0933f249c46289951e7a26824c3c8f311d611ac346492386621b8a468c92312f62344462497b88f2120c4e749239246249c4b188c4924723444b18933125a25ec49148d191d62304468897b85f248948bc4963a45a034c80b495b81a646624a7c0df0c861184701492f8a721c9a48ec927132a263c06f864308d6380a485c4fd1c1924160c48183067a0ada0d5c1ab09e9240e17d82f91271240647d9289116d23be17e88ee8fff06240c187fe919f20447f38fdf06f9232e17a888f866a46743a647af8a7a1b042808e488eab14e42c3c33505f6161c41447338a721c4c397d03925c51c4e29c8abe8c6b04fc467437d8fd2336486c42438aee160478f888f09ed01a60348303010a090c03488bd0ade00542c080230602055c0ae88c10dba1b841be83470a9613640b788dd1196032a121c243010a01a4179818503060c0c0ae816103d60d3c31a910b12d20d1c2a588b10ec205bc2fe868b01561e1c6ec8363116d18d60e4836b102622f447288f309f33fbc872429d8a72155a121c0851189072619883331205021603483030109059e88c844281c314e458d408580d2090c1798185030e0214483890512060d2c198836b2486)) (q (ReplayFast.packedGroup 6 0x24e448a44b78e6e0dcc1bc83770a7a1b2c25b437586ea13764c888e7000a02e44a64375868e152426e88c70aa62604093816f01560dd44d18933132e120c38cc0d5223d0dd61ba83c1101d154e29a855310be268a2a9c535068e0dcc1bc83751266265c241855310ae216442e8843045221fc26d84af0d7602042fe87190ce91cee3d8855689bb1cec26e83470d0223f449988ec89bb0d1c2a4837906ea21c409385a502de02ac459848310e6156c179885710ba210c3de84dd23e203e2459c8b3069e272c40c883f118b11ac7274871869e21c445ed12311b121c61b983790a6a4c04438871d916e216438e8ea6916f0de41bb8557116e215c18588088e5f14e43978828916f0de41bb85d906223af2458c1e50849228632b92a88db70d1c2a586db0a12014475583a70b46020244ec0051299225e1bc83771d790f3e05583cf084921c61bc837509b640ec97f485f8a02203a422c5d70e59203e39c837906ea0ddc37788448f2f0d643cb4245848a436225ac80f096904ae095802b073a1312423c6d71c39135626a91748fdb418427947e7869e1c3606a870c889b1b0c17d853f08991e5e06f870c8f0b204495047758c7e4a2a39dc35106f20dd43778c6d1f111c9e14382ff21b51c361ba837720b605da34dc335228d1a3e7f387d7102222b48a38723211519be33789d108de234a337c46308c223b2336c6f706aa04fc6d843c18782211c972451b866a0d3c97b44b79b3e146a25ac4b50a2612da32fc5cb0701116606b834d08da11646da82610612432442b4641800a29d2110c221019518d60028aaa8c6707ec18d828d046626e4025802a89ff0a1c27f462181aa05cc1add04f1c9d03961ad851501c91826313877f216d12661af88708783144c37784da80cb0e442a0812721e20194748849b09320f0406080930bb610022d5c5391c1e35ba2c0c351066a4be429c836b0e461ca46e9908a86b70d6c236864b0f2d074e29b81d28afb0ccc94745778642407a2bac819107e20447ef83510a7226ac497456f8b7e179a00ac01512ed15b600a897a89cf00542734093802a024a2afc0150ee9020e00a8082813f005404f4025802a009200bc015002d14be00a869a847f005411f412f802a04ba294c0150cdd148e00a862089a700542ba44ab802a264a23ec0150ad9114600a852e8797005429443c7802a148a1e0c01508f9061e00a8450825700540954185802a217a0c1c015079505ee00a83c6822700541e0402b802a00aa034c55f0eb9019631a852b0775007632585aa802b00742c081830c66061c304815702ba0c0c00a8dcb1e7e38ac74c8e631e5a12ac01d8112802b18240b0815d02ae061c319801d00d215dc2b78185030600540bd85e7077e38ac74c8ec91cc63cb46a0803b00ca134c2be87e71e2918260c3801d00d206140c181e702b6241432080150c1222f2320c01d00d206140c181e702b6241404a81870ade160436e8f3f1e5a228428789408c6700740c2818325464a720c3c01d00d20d0c0c38ecb2039061e00e8183030e01a411880ab237e06143198161060207ac34587870f120d8c00a87ed11a22392319c01d0aee15bc0c2818303d21a2c9534609803a060c77f91eb1c55165e29b8331251d15f600e80690412060c6a08e991caa3c2a1e4c6990d1e42da0c4c46b0c86037c22c876881d314dc1714023a2220f247d383df1ac5007601180e90312007447d8353103220fc4088fdf06a21d9c7f388e50a72158e2ac8245889e1fa20c4c0e92342008a074c98f004600744d088c5004f237449e8856803b061c0c28027003a03a2011c02701d206240c38185003b195c1b18275003a008c07141898312285c01380e90312266c1a882791232272c4088fe718c223ca074c18901d223cc1228a171fca2842122c0e90312009c47982450e820d8c4e342459202266a074c0e9118a03a44ca8245004e09dc46d890681d3091429c80270ac61d041b189c701d21f7c47540e98afa22c430480e88afb120c3464563866a14e41a7856311f6075c5094563866a0db440c883f10223f7c29c8727251e1d9c33688dd11d509162cb81890f1103a6462834f0ac5009e4ec80e9116e06242be856f048a3f143c48633004e165a122c8b701d227640c4865f048a2394498898f12ca252c06982f52331091632082448cbf049448246418c821a3423689868c83265446282af124d0916479899b126a25440699292804f009c38640e9916e03a44e3857d0aee27641a189570cbe06243c28d210c820d0c4ab89370f0a165c2be85770ade1604737824481d322dc1a18957058627640c4834925721e140748597048b0c042be85770686255c32f873b048a22744d285a50a8a049c44b816e848b15bc2c086dd030a3db47768e171fa2091417d892092af1d041b0901c81d303a44ab8741138d276613e88b6938f0d0c80e49699fbe38ea45bc18912d222dc4e3899b124e27569168fe7139f215c46e49c7831222dc6e789c7248624d24e3c18912d222dc29c87de92d306244b488b791e6231491c88b692d325a42be85770ade16045004969831228144c7833b12d124061a7890092d3490c49849019b9e483246ec53904c1090e7ef8fe7048605d246dc4831ab5235e29c8e852111230623f92f28fff374c972473b867e1ffa386c18703060d0c11c4563925e) (q (ReplayFast.packedGroup 6 0x14dc22f8f4c88932a8439b8a2914e60ccc1a78539117a3f9c0bb89cb01c23d3422488130d761b043d98a97091e41a245ec81110ae22541b5829d0e521c4a459cf49154515d65538575010e28fa14bc28705fa0a5a44ecd6f1fae481a04cc1fb06be1f2c6948de3013206f423e4575954e22cc53988bd154a22741ae8a5106620db44088fdf0ece18f47f387e9019a15d43c348bb83f609dc45d45759ade15d244ec35d14a20cc41b68819107e2a84198889d216e189454688bf8a6e16da45eca5114e62a8445bc35d06620db44088fdf0ece3f9c3f4844f0d19047e08f83ba91672a8455388b3154a1cfc45b8aa314e622f451487cb230e298c546917910ae218c8f192de917b2a9c4598aa514e622dc1ae89cb103220fc3c3930110a22a5a45bc8b3154a1cfc1ae8a73116e0dbc4e582f9145222e63e58a62916f0d744088fe71fbe1fa43b38d6f019a18f42bad11514c50d4e2ba835291670d74539868d06a620447f38fdf0fd2113c3b3489d9fb62a8a44bc77f0b5900562a683190ef644ec00a47598a86060c3ac488f851e04ba438c49d241d12ae3a0877b063212ac29885f1207d193e327893e8987060c26147e78e12242238dc64306b2437a26ec71b0e99005e00b84dc8f2f028c01547858f12002225bc1050dc10f3e05581070a110dd62d383fc81230244880808d0055005e1ba8017079e12dc29a85510fce260238ec0c7073d12de1ba8017079e1f7c25b43cf802e0f3c1ba44b58abe00540d683630b8e19821cfc3470a122244091802a80a30d1c028839f096a1422386c149018e0de60a8850886ef142409286e10c56169c9264373811e26a4063c0c1018e00aa04fc76b013d04162cd85990101005e38e8375002e04144ce83510e1904161ba871d020a155400b850f024e21f428480ab06e61e5c1c88973119a1f9c2a887de86e71ce41bc83770a6e0dcc40488c70f0a22fa3cbc97910e2234a337c5370bf322b441f85b6802f005c082c105024e1424055850f0a0a26244d788df069e0dcc4e28065237227c21b9c37306ee14dc23c84250aa707942ac41058a0a27d200bc10510fa0e642a281272452005c09a8149028a052c01585f913ae25b429b855305c517e624b81270a8a1d042a68531014614244e9896b08be03a2082c50f10fa3fac2d38127136e26ec284880f258d005e09385452452005c4d189d711fa11e43f3401790fa0e642a2812724523fac2d384970e82153425c90951e3e1bfc32f855f0762058c2fa84110bf2005c87a90630dba041442f83210cde43ac3cb89290fce22e2420c6c3111d202e17c888e8e3b1cdc29c837706f22024408871d1eca231a38ec7370a720ddc1bc8809139d01962428064896f142c4c043cf8a1623621bac3cf096e0dd497c871c900f15147f9405180a24264810808086eb0dd41e784b70e3b0fdc4634375896e0f3c39c837506a21c744058807024e22f2405c8df13b6225c29b89c50b4a2444199836d103220fc2ad876f08ba11fc4f88065135d201e1a888070e1b1c3447a4807900e1554420835110160cc48a3928b102220647f3883f0fd2113c2ad48078e72201c44b484186a21ce444b88070aaa0bec405480791b222748bb890f0666201a405d123117d1c761b983790a6a4bfc38e83c2900f0d441b68819107e11b42ad44b7879e12dc40382fb1321201e420894c896f239c4c88005129a0cc492d44b59c9602021e7c375096e0f3c50389ed141a26441a7880b06e6201c083812713be12d4092894c896b0cc436384b506d5201e40389ff13221424055834f2372239a420c00511cd202e17982f905f6259c936894c900f26441a3837306f224cc3bf885f113a442c6e289df0d76259c25782f925be21022a9c47911f90f3e1e785350aa6260434088d88aa7154c1e785330a6e12dc403880b12f2275c42f89d111fe234c4a282fb10e5217e3bf90b72216184c0c188318ca624aa405c553096e201c405880f8e7e10e44a9480b93460d3c89188fc900f267434088f4879f0de41bb83cf118e1cee75e8311224515562a588fe879f0de41bb83cf1d79154e1ba84b713f227d41a3898911be154c45b82fb12920d1c1b9837905e60be44b0828701fe049415d89db0d761cea2a9c5370a6a27144ed893313e221cc17c82fb12c203fc4a444b7901e264419a88e7069e03540028177129a3f9c17d8ff8879f0c2c36f437589ba0dd42a983cf10e225e21e7c3750aa612dc23c8537079e049c36d837306f20ddc2aa8cf51d650f3e29b837306ee0f3a2a9c4b706e60ddc469853708be154c1e7c3cf0a11154e29b837306f2041c093880711b112de42f88b30aa6234442f88b311ce2724405800511ca151425b480b8e6e0dcc1bc8377101620c4231842491cb02ac05a816f06862452468c85f024a049c40784b690bf0dcc1bc88f513a6281c23c853710be041c093880713c9217e503853708f20dcc1bb88d10aaa21644178425016a246c1a1816f0a8a217c4f248d1940e14dc23c837306ee0f3a459c5390a7e272244ec89d13be14ec4e4489d8a6a14dc4e045538e6e225a25bc9df096e25321bac3750aa6203c2a988f5133a21c61a7870d88da1c3242fc53510be0c44438920910ad21c6236855490bf14d444b480f86ee0de439b85390f66216414e455391ce281c2a989df096e22722a9c5a51322) (ReplayFast.packedGroup 6 0x11b42a583470efe195c3ae90b7127e168427387b90a6e472c5ed47b9869e15646da885706663f9c8f28ade87a71ee423c83d28f730f4c29b87b891cf02640988609119f126c62545978a6a14dc61e455d9606165c56741d3815e0264098834703a624cc60f835d224637b4287806517f5074e04c8131180a157457781d3016a11e429b877f216e17f42ac8859105e42b22aec60903a7307c0e988571fce3f7c6b78bc50fd247d480890d922ea033409a8b430c7a1b9c2ae48cd818a00aa057c0af088b04c40028bab01723062057c8cd026202bc6388c1b06a2111414f8b14919b04c422280af119a3f9443dc9391631063e302818f042d06360c6818f0ac9111643d80af01321cfc09888bb119e31c462381d310ae3f7c8ba88e70f961112473c8fb1835233e04c887b11760d1c05788e70f0e42dc30d89010a6a14dc6258c3d024e214411f8509172e08ac19882fb0366233a480c8e70fbe04c2473c0af026223367f28c1e90f704c405788e702620264057887b08b23f945b640b3800e1e3a057c13118d202bc09880b3119a24e458a48cd92720d3c06a8769233246e429a82fb01562c2c0d08ace917316fc1fe4839835e3fda3dcc7691e9a034c1998abc87a72c0c3db8b548167026405988bb015e04c41e9849b188d0f4e1a7849b0fbe46e429a80ab07a5126e29b87de816702bc04c813101aa02cc5b487692486466429a833105e631644428bac816704c404c80d5068e02cc3b48fed119a14d419885a5230e2e821e9c509024e30f2059c5370dc645e43b4833110c6034c3d18b2b06de049417982f9166a37bc0cc815e815f026460d8131015e2bbc06a80b3180a0f4c0938509015603044c5923f223e1ee45e2850f1fce2fec0b9811f026a024c45c43d381aa26146078ded0a6a4314891911f1e56215c42c885d060a0c3405580b1015a20d43fd82290f7a21fc2848dd5020e04940038b890d8e42fc152851901fa084422b878f07a619d2059c0b5107245e2057c09918362614098849b1176301429b917910ae21747f387bd18c20c441aa80d5080a262c6ea8173101202bc059800701fa180e0a0906f0019126e5a18603245a02ac7f3850910ae049c9808c0e823f126c08f48ffa2f20ccc42c88630fd61e8c10c830f139521ee60d8c1f09062d0c43d85fd128d086605a860b043123f6179907291f7311c4918bac91eb18b430d811291cf2da40728c708c07258c5a145d58baa180c33a48e58c86247a3fbcc1f0de22f12222cc710de22fa2165c8e51631026604c82cb02622c5c49c8c1c8597239c04c8c6b0262307422281fb04f21fdc63982cb03a6234462442cb90ae218c7f38fdf20ba1e8c7ea908b06be0dbc1658bea8fef026463588e7183a11141a7827903f6167c06681771fce215c13c81310fee074c6244445813204c46358c1d16d623cc62485a5088a316a479d22d1fce215c0e948e791ce0264635813118de120c60e91870b4a2ebc62d83310a6a3d32473c0990262312463585370fbe307246cc0b9176122e61808162813304c48d0809890531d545cb478d88fa47a44dc45898bc209ec04891448acb1e342b2409991b204c460c85390b12026460288e715de0cec2248c0f11e62e24414889f107e019445c855891e70cec2248c0f0132301403281a117f602ac23f850f0e31239e09888d91832162404c88d1180908f632b836304f207ec8f4823c813311e404c88eb15dd026623c853903f609e42ac885710b23f9c7ef8fef10522e241a188e7183e35bc04c48e79bde47945e24589983204c460d858911ce236c57748e7983204c460d84830a72239c2ac48ed84c2413c8f248e790b23fbc8c385a511cd23ae29c85592072214a473cb892112303a2c4c1311832301423c8c1b0c0e03542c448e58de22b7a46cc1311686275460c47a58f4a48b23a1c46301aa2362272c74309c9237e0fd8277231d21d62fe8982909b21d44264017802e26fa3c7c0170f1d003600b800c8f33005c3cc478b802e1e2a426c0171099159600b85648f2b005c869478d802e1e52365c0170f190e3e29e86cb071d236680b87e891a718a4064902a813302645e240d78c86035c7ad48d184f21fda466cb5508b3190c22c40e588da0392463c243102122e623f8bfa8c6711f431948ab8c86037c6e188ab123d22ce1a88fd921b91e6e0fd92a90f6a18f4066891e8aeb0d441998fd91c7514963cd8828889337d481c930087770f2c13843b388d6356a098c1310aea0ecc3048aa315420eec51f88bb151a45e443187a30a6e29cc1a7874108d636d41b7833105f222e452843bb8aea0ecc5508a73026218240c48aa287672a84552813107662a8c539834f066a4c145469177230e049c5288a970d9603821d9c131076628fc0fd857504f229cc2cf834f066a03348f688bc876729cc19a8359246222f2098caa108922a941a38a73069e28a42ba88c71546272c40888191fce20fc0bb9179019a2a344599301152e10c40988f4908d628fc2ad83632102143c0938a8123260e441dd87530d9a149424d91890056024c0898dc107660ff2459ca73069e28a455189cb103220fc40b887f08922a941a38575216e17f430c88b3147e0d8c23583710ce214d431e8453152e1ddc11f81270b96142421b8f90916722cc51448c788922a945148a73066615d43bf85e9151a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4adc08a90e11199017e84183430a8a049c0b780bf11f63fac7b4851b0da2024c1d8811500fa017c0b145278456149c2d5857b0b8b142c5388a9d0eaa293a2d5c50b153d15ee11585270b560ec428d851f0a3a45f440888570af516ae293822b0b561b9c08a87c50a3516ae8ba88ad115e20fc3d1857b8af6142c2c08a708a4f08ac01487831e36155c42b88591fce3f7c7f781ef22ea47d43738135022a0af4111851b868604947b48926857b147c83841ef94f62acc8b38a9e818b44ac52d858114d101ce1a180c500ea07bc2a2812700e507be066822b00523c6c2d581ef057a149c3f487d11fce3fbc40888570af6142c28d8a708b573da40cb80e68af74c0454e452794f62a5422f876888a744d47898806818b033411580291e360314229852390fa420c253cfcd1fd5114e53f81ef8aae215c7f384df0fd229ea062c0cd068603140f7887d0a8a049c8418feb02de3c4c05f88fb09ed07be11581ef057a1b9c27b814b0a1616aa15ece4514f62acc3aa8a5883df18ec3c181ee818b00a41a182bd017e03140b28f69088f23ec220c09322810e562b385bf074e0ff215ec1a1024a05bc28f851d09e613c40a5815502ae375c26582bd05163fd445c425d94e229bc2bd8a3680cf0a1c17840298052019c70e863122c245dc06483430f0e097482b911d0d3a1a5c7e2910684bb019c8b087871c3a18c4064854907620ebc24284430882103c2068395030a00ac0a2911880cf45843c38e1d0c6245dc06480672132429c9268527088d019e31891770192152424288d3088614ac2234029805245dc064822b230e1694091811706ca019c1d8825c837318bc30e811280cf45dc0a8802902b60324091811706ca06e40334365909e00aa0dcc1b500f9019e8bb8151022e056c091802900ce420401581b100f9019e11591870b4a16ac8bb815109ee019c08080290f06045c0ad812306860d941969217084201f40dc86670a163ef47ca84531c1508c69508a32814b14e429a8a9c805300a445d80e6805300a403a9177230e03242a4822b06861e0c13380a51f8a169409181170c76097401583af081e039c1188031077209dc2e290270a460c8413681c7094d17160cd8277022618748c742318462039a133c8d101cd09763c18a7f044718ec0f7ce571f8100a68bb8151230e033411583431f8a16940ad84f701ce07ec49e803104ee463c30e81ef04ba099c01441ef84ee066c0f785c504463b8c1a485ab23da215c980493d81920d0c118c1fb04ee08c221fc48b087e3e7422147818a162d8a154c03105510b7688982dd0f023dc2482c49d09e91f062ad87c101f1239e22e84009103358c70380eb1b29213e2108dcc8d73010c2844523893a1ae2010c021093e34c2115c8e7230e241411585390a6e23f42aa8c568457239c8c38f69024a08ac24b85452106068496780bf012623ec8a1422b91ce24143ef9187181a11e42ac88571fce48b45a588591fde305c1158c2b1bea0c14630422b8e7e1f2c494415f8606435c1948321024a06640af92190a12213c05f80c50f0e19f485b808d0c3608ac29181870b862202498c50b188524164738f69024a461c1a1883b0a6605bc05f80c5005624140928497259e045437391b2920b239c8c3883b0a6e14d448288e712333da40cbc1fb04ee40544988197123124de0a5805292630c0c13b8199011a43fa473c8e7126214dc49b85a5181a02e45cf49378a6a14e447e8c67182e2ea4198924311762d9a498c8e7068624c443e85450b4a049c1c1816f01561f7c606846d0aa7154c3a8493191ce24c249acbbb125e2ef2498c7df1722305c980885710b23f9c7f7922d21122d2c6158923125347945e648e7868624a441d85331262049c473816e926320ec29a8539125224d47e2917702b6032449880e7126e0394594493786620bec16a868f03b524d629b8535172a15ac19892a1248620445a98fdf12464af247dc14911f524c646888bb1fca318a497c33503ad24a61a1835d1252151409380f302dd24a61a1883b0a7214d48b48c15019245843188787137203945a0492782de233605f88cc92470d0c0fd835f09ca248c3c3910b216e18b437049238c4e021404085a90dc1248631389b8923f02a41cf48fd8a6a23f248dc28d1225246605f802a922b0ea427b49119816300c8448b84921f442c04086270f0d241e8958bca920b03945a9490183f609e411848fd8a6e310a3c6c27903f615341b1865712121bfc382878c91f7051401548d988ba1ea404983b107f522e645c870e8b572a7c54e8a4f0b5629822bdc45f0af638ea467c50b182921ee35d92848f73142c88b472382be3cdc15e444581ce03b21e9c4d322bd0e960d78301255d0b2e28686c70e6902be057844483cb0bec1d241d383ca109a057c3d30596074c057809902621ee41a887228f730d1c499887a8e47035472291990e46448a2aec50b16150f4e05780990596074c0988345126623448bb85a5024a035446c83d30a6a142c26f43d3810e2d7a165c1d30f72233c1a8813107a60b2c29b894316050b2e23687630ab215f442b88630aba3f9c7ef87a31faa422c1b781350dce23f416548cf83a61ee405780990c4e0d1409888cf137204c4473c0ab06a22232467c46d01aa1da429b859716aa47fc9218331172d1ee60e980af11ce026409883d3119e) (ReplayFast.packedGroup 6 0x38044b184c88043006c049820703fe00a42a5854d0e82017411280bf0192008420988cd0a62127412784f7022a0ea403783b500f616d447a8113010204142d4821d02ca058a10ec46d0a9a1d04179821d122e18f41b78811103220d441f82610a2a115210ec2f3052207ac10e836f0692482a127c7410a9a152c10380c900421824236848906861c24382925302f61db410e891303f6039c8e84225840e07fc2a683430a122244091815d02b6089427a911909ee1274118824f0842247a127c3b500f623d40898081020a16a40f64231a2b6039c3be865b097a23d480d42258a12056c0ae81230686224410381ff0a96153438486ff0e0a157c92988f502f60414040876d0b5206144898231084201ec27983fd04ba11b42da848705ba2dec0448d431b0e064c7a841ff82920514466837880bb006c0498207005218242a5854d0e8208240ff80bf01921224236802108262334298849d1cee3e8c12784f71f4201bc1da807b1aba044c7708f170b0a16e4169805d0449093e3a0854d0a9614c424e87090eda0a4410e8f1683ff18242a6850902b607fc12784f5093a0974244846d24a109761bb8e1c849f14240ae815b03fe0b54103854b0a9a0d0c38486ff0e0a157c08088f502f60414040876d0b520614489823103f6390427983fd06ee11b42438e59056907fe28486090a9a456c07381fb1176244c244846d1e2e12f448b81010ef9024e00d854b0a36052409280290a9a006427a911909ee12741da806f11ea14bc0b190b703fe0a9c3b885fa8033152c28d814900323da4092854d06861bfc382809f11ea14bc85b81ff0eda17ec153852b02c613cc0498d34844b089404442318abe04140f642078c36184404041b98a1630fa053c5f5014d006e014854d0686006c2a290830b4a21f40938feb03de0e5c0b780bf11f6425478f8f310762146a00dc0290686006c0dc878d046215ac07387df0c7615ac2a6806d08da081c06a8e05122e1a146e2423180521c9c00d83430f1a06e42b587df040f20ac12e41b9803608c40148549019245dc3148fc502a20494091811702b6099c1b281b9040e143c2a6824f01da110c343852b122e13cc1d882b4849f15342428685122e0ad2103c46d01920b14064869d040d06e600d802904ce45dc09180c9022e0d940ad812502a23f1431485490a9a371412f81b908ba11fc22182b50a5645520dcc0c9037222043448076837303242a691650ef5057e2858b40803700a43c48dc5046215343a08343037212240af81fb06c643bc32c865b065a1de42af824f1b42494c00d849f09e641844e185e3012a4a92127c0290a9a1e241188dc50372057c1b1877921de19642af84890ad6093c092837505e611b4773829a86eb24341b7415f8912093c3c4815f1e420ac431d8faf0e5218ec7d78f5503c21c947d342b18606486486b907f064215a43bc85950ef506e62a683430a9203248bb91870246045c0a881b906c643bc32c88df0ef218bc2af41b99b8a15343a080e706ca0ac419181b90ee6045488c843e8373269c0d6892b0abe1bfc0dc819b04710ac63bc877b02024b2212fca0922b6039c77f825f0ef5093e3c480d5049e461c31d806d1c2e456c073877b04be3cfa127c0d508da1e242b5848904c2381c42b915b1fce20d43bd91e50c7a4a6c5e0423180520d0c118878d049e0ac42b587de856315ac2ab885710b23f9c7f782b1245a2d248728b2685631c9c12ed22d23ca2cba127c231019245dc133815b04fa34ea118c0290f1208c4127415f890611e40af424f88da1efa118c54d019245dc0ad8d9b1ad203ac7058f2d097a43bc073422ba432435c04a907f0b360dd20afcc5324962d62036d041171e1b045c3405f890611e4604402980be01b41158029152a14dc53d85b710c61e8c1a782d714b23da40af406d845600a402f825d00da243c36686d30aaa420c1188537149a4a8419882fb010e21f409381ef10224a2c51d85090cf618f431f90a307d60ebc54888f504f21a8a118c22b0052017c12e806d121e08c4366855521060d4409381ef0a1202fc47d824f0cde422c3b386e70c7a446427b83af030623d4158424f949a4a8419882fb10321a3c945883f0ac508c602f806d0aaa0974014822b046214dc52692a1066201c417d88112516113c127423186a2155c7e1857b10c618f43d185270c964aa4118406d80be00a4115914b121e01b453f83950c3a17e4491850b010e28f22fcc5f90ccf142c53045f98bf235ba30ec50b15150e562a586cf024a146c0078149022a0ec40478163072a0bfc387406d845600a48a5825d00be155c43187a300da15ec29389230462452c2ab896910ad15ee37883c280db0974115802922960f0c02f854b0a36052409286e70de215ec17f82ed00da058a2bdc22b1232021c51a4527a542292212ec22b00be09740148a6f0a6e21f409383830a1216dc22f8405015622c212ec22b0a4e29c40148a6f0a6e017c285912b14b6248c12e4527845629c40148a6f0a6e017c39f850b2256296c3e5825c8a470d4442b881b10c5129e4668236844745ac3a640c594e229e48448a4a80bf00a402f8523018907be253887c818b017c3c1822b00523c6c53f855710b2218c7f787a303de0314111807385fe489a02fc0730686149c2a2908310fa049c7f585a702de02fc47d805f1e26)) (q (ReplayFast.packedGroup 6 0x201e36183390ffd1f7631e87dc8fcf4b94377850711521e7442245c38b8615a23e2c35f09c90f767bd8f9907ba357a3dfc3450c5a270a3dac1fb06be246a2ded2c3079a16f23cdcd3d1e0e0f7479143fb880217041fd478d86860a6a3bdc3d718051dce52f848317bd1c063bf864f0b8e139e2b384e68c4311b431042058e02134c1e3820489cf194c2734417912a105c44d43d38c9e1dfc1e9861f207d1dc68d58af28b731474484445f88be16e23b0c2010d111d6e199833115ad19be35d871285770c9c18e82ba883702ac20d866e8eaf09dc3cd458191d62ae226ec33506a24be42c088bd10263f7c7f784dd21151cb66e282250f110dc691283708e53182c61344138406104a391c33306622872386c2f910e51ae623c88ea8cab09ec32a92748d6f06bc0f646a7a5a629e2344c35f1cc919be85a85088cd706bc69987b4865b00c4196465f86662c9232ec77f06c9192e8bf8ae681ef03dc6b7433b8676112222ac8351fce101422a83a909e213dc247813510120c440ba41bf837e13c231fc333066a2c1a0d2c46d034910e63a0843883b314ac0ec42b388da23da03dc46d00f50aa615982a8874b0d7c1d246338606435a317c4fd25fd18a60a2870c877b0a641de45f9868a24822fac00f015d164e1af88ee8353164c0d445ef8696267a0b8c2f502e100de19980368bcf0d1c44845218a6a19aa041c5ef0105108e1a791a283b314840ec40398072108a2e5c3450c4e1d8228fc77f0c9e0d042e381870a3e1d6c30f83c70abe483a15ec46d0579171e1a081870eb91716235845f1811159629b8535187d09063038240870f0e241c385648b771e8c2ce45b986b20ed22dbc3851be116761a689ca882302d4930420586821b543ad41a588be29ba027c4110409012e0d2804f00961422020c0410d7116666e08568865b07ec196443f887e12b21cac5370729165638192ae8b0b45fc5234569820a179a262cab108ee2a52034c73f216e152c034439b8a820e6c262406980d223d22a1d03f0eb6150c894432d837615a4196457b8eae186c6984569851e06f431944ad8e8212b22b1c3550d6514b61d785bf09ed13ce28e90aa808f153448b4043808e010c26241bf837e13ca293c1990e45146e1d8807c8993415c69a82ec897b0fec1ff804d0bc60e9a255c8cd02ca05360a689bc894f0cb421f925309e9113e6de84f6887f14b435b832c884b14e429b8b5a88430f9c1ed8d4c87db142c60943b581be1aca1cac4770cb90de62858c1686ef24741b8437588d629da1b2c54d21ed0b7609688a2858b143c54442bd88be2a5215ac5cb0b7e0ffa158c5c109ed0a9e2a3852e84bf1b0458d425d880a117c22b424f88d6295211cc12f0ad908d628585d88463061488c422b8e12245c27b863d0752116a112c54d0fcd087627a84f1029220820d1c52b0879038e7908ddf01de3502054c50f14d9024e23c87a480ab0d3416b402988fe120c5e9401b86ca030c015400f868600a43a0854d0036003c24b85452106169443e81270a6207bc1c1816f080602ac05f88fb212a13cc32f83b107d2226409081630a3602a474182f321c2024c190905300aa14dc5378a91031228ea02ac07b0ab2015442b8fe7003101ee235845f152101562ac885910c620bc3d18425228e0cc4526400f8052006c2a68343001e245c3848dc502961c9c02a86090d0e19e405282250aae29fc15e84f5022a127c10e84a680ab00a4007872706c23714384854d122e0d0c3c4820700aa19840fd84e5022623d44e14055829600862e384f6801f00a400d8343046a461c8a5800f0c121e34010850b14e228f491c8a9c804301ec2ab885710c63f9c3d1801905f21a6c6e18a448033370c51b400f846a00a40078021003208c2010c029046a461c7b4800f0a96146c0928509017e1b6c46c8489003629fc36d81ff00323de412f80e2801f00a411a918709121e2401080550346146c00783b1011e0ffc1fd859d074d068e7b4854d0686147c27983b1119a0ac40fd90ef0b76068c11c909f0b4616648828161080101567b481250292146c466851f0a42055c0aa805509de08aa02ac54d0ef213c4191836300a9008601082358052006c12786090469093e014854d049e0a9c0ff820704621bfc382855f11ea041404081850b52469c24480c922ee3f1445d825d02b6430c279423183fe152c2a68343022a13d488c849d093e233410e8231123d0a9e00d82358b8a08d2127c029003629fc47b82350ab6216c431879d0f46093c15386e70dfe1c1447a80810d761cb439882b505f2175c53b42a7803629fc11a848b11ee156c43187a3049e07fc12f429b8e8207ec481425f9cee13dc7d082d320ae3b82127ca5b149208de1a782d6846b02942ab8225814a21644318fef0f4603141a7822505ae295a112ce57157d02a61a1802b119a02a210ec343119a1084054c12302dd00868c3801b14fe008202ac0e7043a02a402a88fa843b3fd41f590c281c7297c530838514b9024e2f2827d0d4e1dac351407b94b628d4037c0df09bd017611b8235009e1082010c789091a1ea47d1401b805215341a1801b0a9607fc0109095092e420c2d2887d024e26b4382809f09e607bc84383e90a1212ac1d880ab017e1db423680e320a639043ec83e907da035402e4059811205f402c92dd0f1d01766d38dc71a56) (ReplayFast.packedGroup 6 0xcfc092854902de02ac1ac800f12c6053c39382db084a145c29a8a2714c207d42ce833313060be440888150ae217f421187f10f3a0b34167808104921aec94a8a9a884b15646da886306661e8c2e88a1e85b7003c53b8f491441053e3c3814f109d0ab60888b27022228cc1568ab50e8a17d2156c11112722c9a121c6bb070e12ba117c34f1b650446088822f048614141a782ad015e3fac35d80e0855b0cd42248539036d090e3908110845f044411785050a1e057c2638b3d05ba2cfc51b85f508f21602117c1110e8e14e42ab88591fde215c7f38243055a1aec3a68305045d0ab619f8feb1dae36fc04c4243824a1d1c1568b4122ee17d451b8749167d06662418792822304440cc82430a0a143c2858b6b16a22d9416e8425056a2ddc41d8a44856b15343a0849705ba3da42a281a121e2003c90e853107321e5a121c5cf0aaa057c28f85551ed20d04287850b169a090c8ae81250a124a1431480c7090a0dcc0b186cf022a0bfc15a870e8487142c2aa81b78fbe28f20ccc111036e0b6c12181990f0214d429b8513015e19b443592e5115e1e8c442915d230e21ea442c88101fe2cc243dc4cd157521ae59d80ff16cd1e061a08891126645720ccc24310d60d3c7068341024a02bc434813f16760bfc07f8eb103321e02435c243069e383444882050c1202bc09f887a84872d0c121885725c618bc29b8b41167e1d7e448888084873f9c7ef8c7725ca2cbc1028b4a836f044416d875f069e147c2aa83411ed204942a58509001e1e04435887b050e0bfc46480490d9e013c29a915d1576031c4e581b5118d013e2ab8fc310ae18f412181b5036e00ac1e3804f0a5d21ee55b88a5166521ae89580f710f645723c0cac5114a2d9a3afc51f0aaa2d045a5853506ba08be44c91168223044411785cf8a0a02ba263c505168508be088822f05b72d243408a44845f02bc1178b47069e0b6c2ab8e0d10c604fc3d186b5099a0a1c3198ac085b7144c29a866d16c603fc35a422f8b9e0b6c05781250a961d7c11787810dae22141798873098e28d4247866c8f0345743c0422f824a14242a5834105fe3ac4110822f109d1e06057803f027e0d3c8918a348ebf1d7c07f8781147628d429b847711611e06439876f05f2218c3d1889a8ebf0d3c8ae88d90dbe21a41eb8333156e088456242dba30e0b6c07f88bc85b7461c16d8535147a2aec3aec76f085710ac26642db89be1b7c19982da84430bfc1438341024a14246f782b70092028411045cf815e28dc2418e4f10ba1ef451b81250a1202ac44c80f48223133c0888b730b9e143c2858b5116ca0b745ad917910c61e8c2fa88b88b9f2dcc0078a4510d622e2088c5550222234c3c085550f0e0d042a3875f0eba18640c388d505fe052c38582ed0b9e13da469c1110f0e003c13f8f2c8223155446981110f031e04007850b11b32d0451e8b5311fe2aea088c5550e4e234c8ae855710c61e8c007889b06aa445c7068061026e04445a389cb1581044643187a30ba221743de8859105e1fac4928b41146e2ae459f805f016a033c3058111042e03e4019878e91a7234c393855511ab142c5a08b33239628f2469c7270aaa234c5a38b6316720d3c29a82f90bb20ccc8c38ac091a71c9c00788bd88d6156c42b88631fce1e8c44d91e5146e133450d48b996921334561489b91362cba458c13f05c522a629c853516c9229619985350dbd226e2668ab68e4314e439042ad96822d2415684489133035451b45278ace4152113c851025a0cf418182270a4d22463bf88508573067c15c47f78dde1fda434c50510d1089e36b91ef044e376a3a4c4790e911ebe17c87ae91030d0444040f785f203da444c5470c62213a443c33324fd07f60fe8dcc91031b5c42892850f0d1ebe37b87ae8aeb289c2ba8a9e90d31bbc8b648058a1e142c619465f866a197a120ce85048109363618731110e22244218fef04991d2e141833710261d2c3fd92aa8a832354402886882571504095474b8e6e204440985711fde1d2a10ac3390e6e3fbc10a47f9802e03ec3e1810e88431fe41eac3d508420f721eac3d507c20f8c6a847f9a5b635722c3c53f0b0d1dde62f8f6c8eb318b4369808085cf0c8c193830105cd1c5619886f125561fe4845470191f6446234fc0470e4e26b489486110cc109be28e85cd04dd194e0438c24851b18943bf864f12661d6418c86530eee16fc34f411b851a046c7df46e58efe1c02273c77f0c9e139c372466b86ba3f9c7ef87e923ea033409a9115189e19aa2c8c7150b2204ba427c34112b91c162a382ff109e4a443828592909f0d041b186d5109d21c637389368987229c6db81bd0986415a427c6cf108a04bc76188a7037a061a422c547013e229c26947058c3218ac269446786c61534233877d0cb6196415381870c5621c411c4467868e152c37f8705013e08e4453862b054d0c1e2eb84670ce909460fa859d22a2094216cc30705b119ae1af866a80970d1c2a590c1009520c61c28f44903749c46d691c48e03442c894851d8c9e457c87b851d02f51b96327877f0eb2060c30f881b078d147e3bf88310a3d0816327877f0e021b94383820488e71e1c422412998be43ca088c4730221046608c81290055211685b84bf221511562a6846109da18f422a482b85b20c1c2114821914a133240dc4d31d5d))) (q (q (ReplayFast.packedGroup 6 0x49419f8f6906060a5c0998333078615240b780c702920b221e1c3c30a6a14dc44e8bd887870d7444e86b503ae199a1bac5090c52031c164c08d02c504ce01980f7052e04ca10bc3ed119e236c0274133860604942da86bf012a058c09a86f120d903de01f8125100a0c0c04a816306f2014e09a87a1099900fe092855d05920c0c04a81630aea04d40a58fd50ed21f5c4568d6f06e900ce07b803f0066014c43082e10a7214d40998297092500ce01f80f7024a152c284884f015602bc2fe803307860b8414b86fd0a6a1ad40cc8a60806702bc1498033052e1bf4387403f81ee202c057834f007e0a5c37e8add0a6a09ba07bc0f7042e014c43082e120be053a430c2e10cbf14e429a8c6680a7439c2ab885710b23f9c7ef8fef0b160d748b691f50dce04d4029890701e235bc35a458b985203c4615421781ee085c19983c3052e417c44e86b487870b8429a8a9f0eba319210bc2930f0e152c42783030bfa049428480ab1ed200cc14b82170a6a45a46098a71178618a40638437090606c473c4217a2560af2019cc1714f630a497f848310b2217488f87c10fd621fc06882170cea162c01985d7200903de07b84f10c96208c1e188710cbd208e29c8535161d197e32587210769192e5888b250cbe1122278caf721ce0d7496b887122d903de3c3910b0d76202c01f829709e214d407b8adc89e313c4895864a807f0c0c5888b23146214d4439803f05f204d4573828722e1202e57b8aed052e14d496b455d8a0a1572137c86915cd080e57b8aef03670d7443441878cae1dfc13792ee82333f7c7f3905d06fa080410181b30362061c08c82ba823b0d7c08e47f78aa22f0a3f8c2ff050e383488b8135019a41cc2cf831d09950ece1d98a768f8f0ecc60947b190762bda08ec1af0239151e14385930a8e45c23cbc45d05c51e0657a85390e890b2628582c88ed3142c56e47498a72155c42c8fef25b21d164768ad88e1f2f0c5e685350fee4b522a8c355027e19b42898e0c85bb0d7444642bd8aa22f32138c50f04e2156429b8d6f18760b7462b427184e211ac6b78c7b1876019415e46eba25629ea079c34f01e51b5623680d50d651afe2858bc28d57013c354d12323ca0c145e18df517951a8e09f84228cfb11b48ef46518a0a02622dcc5b902dd18fe44680a4809f013c53c45e384f6167a1ddc27b077516f629a862f09221ec22c0c50b180515d62858aec8ac714d443445519076296a033c1bd00cd151e09a88648a5320ec50f441d91b61072278cb2322562b8a20ec6b5076629a21e6c14f0ac61ad21c6c54d09ea13c425681350752100c8ac426384c606c433e4325a58616f41e68325071909c62368a6884d7195419f82b904d609c4328841d0db214a215cc32705720c7a298c3410c4a4a142a386d50d9e0f2c45386a30bba14ba27fd07d03e10bf617e91b089bb177c2f18112898f11ac54d424188ee0902249cc670dfa2f9a22fcbf5090629a2212c53710d10ed6249912b15c90cee2858a9c8593143c57c406f88ca2a1a008c0af055a0044024c53708bd004602482ad00de0b2400842cf8a16143c61642c9824a17d416484970aaa15140d0863f259e490c15a8f1b1526137454a42c9859218fc92182cd9526112454542c98a3e152c167404980de012415685551b023fac2fa81a10d7602ac164809314f228840fa860f20b10b2653781a50f49012603782ad002245a402482c9012617d4027ca21067629c2024d1690592012460a850b0c6e29e2024cf690a3e003c024850b14e21aa45764049824a14242a5833f06b218dc53d912b14b60a1c17f84ff00921b3c02742c9a2d2300c285863714dd04ce29c853518b501be03780ae81bf021c633406f859200441568425059a1e0c2fa80e700de125c16e8feb02661aec26380df1c161544703406f876a01ba166c2ad00220b3416444c781be370c3b487d11fce11947f78811157e167457e44938a162c3a220c50b144d0b362128359067e152476d82cd024a05bc05580c111f601bc220888d14fd11067b4844080df0d640378447a2460292212c5470a3e220416743b5810e370c7f388110b3a0dd62858b10859f0d04092800f02de02ac167808706ea16ac2a8896286eb021c3ef85aa859f0d64167806e85c30ccc36f42cf8a6a448c2ba42c9855a0b241ba878305c20b741ac80e7076a02a416780d308da21821dac0df1c150b8616d90e705c10dd644082db0a6a0b86285828485b7021c60b42c980220ab416682c8859f143c5ff42cd88720682164c51f21ce3b6c2a4833f050a16d47b4812502de0304223428586b206a606f9116829f14e429a8c62811f0b2453c408b89061e9202bc6bf09261bac14286aa807b370c235912080230ab4057800f04fe00f402b86390f123ce447080d31bbe004476681a10ad60b343d24057824a155428480ab00f60d644b1914b076900f6092833f015e3da42a48edb02de030406388fb029e1e2401e887d114610d41598f20807b1e247318e2b00ae02bc007803d059a0dd405282e10dbe29fc0479140807b03ec055841506b2258c79080a5086a1acc78580d9007a04343e187c701161e2c4118141118623c40d4880a829f003c2aa814f059a0dd41678a271e922a6a167c5350a1601ba166d22d09063f9c4088857049213349808b0c84934c04609414f8aaa) (ReplayFast.packedGroup 6 0x4b3c09a83cb04021954135859f0bca044c1a487830d421a940ba85fd08ba1f447f387d7105e3fbc42b88ad084e388c2ad827117c1014e035800b025a03dc145808f033e014c05792e30a72208422f8e4e80a7014c137419f801601ac09680f70516023c0cf8895054e02bc9718539033a2b92153c3031fd6085c35d8713164245e4583408f852e023c05792e30a0a14e42a88bca852f2bd45108af30a720eda145c85710c61e8c0cf84cd10ae067c7f3800b025a03dc035808f015e31dc131408f83421514181812d092e085c6c092cf056a023a0cfcfe7001604b407b806b033e0d3c7ea813504de02bc63b86b515ca287c29c892e84df06842a28303025a125c10b8163012a4b3a0cfc00b025a03dc0358781144103de19f830301ee00c4758419d8a0a15420c3c2b90da20aea035c00b03421b5c09683030de245cc15d8321051601ac3af8d7f077501ae005830322e61b5c09682bb0de206846ed832123de21443c3859123d207042bb806b1d0503de181833f050e44043b090a1062e00aa01fcbcd00670d5437e813f1216305a005c0f7015e00cc092833f007e14cc0b780ab030e0d3c0ce863f04f60cfc499862524ba4a1429886cf0d0a10b42a788a7205e14bc250800b0ca9067629b85350a6615ac282855117b20f4c14b8c42830f14d46f6916921ce24cc2a8870f052e305a08cc50505c100fe01f80f70232047619985cf0dbd0466019827b01ee02bc092833f1bda155c42b88591fce210c7f78c770232061c499811c830f03dc6f68303024a0cfc2c986aa823b14240c3921d1d0504666f683030e1e0a5c2a38c1681ef00fc08c833300660c0c08e819d0a6a14dc0cf82170ad62f6432e889d01ed067e29a834f088e0474199865d0d02298444e8a9e833b00cc13d8303007e0464199834f033e085c13782a714fe0cec16685e50afe0254475819d074e239a153c303066636d422e91270bca15fc04a819d239d09be181819f042e047401f8119066600cc32e86db01ee09bc3338a7f0a46179404a88e70ab109be2be845d224e17948d3419f807e0b8408c419d833a4a7a08cc11921ce013c08e82610daa215c42c83551fce3fbc35f86a882330c0c7b48033024a047408c837522d1046632e82bd0cba0c0c7b48125023216d41ba85e5012a1b6c0b18401026a1e5a08cc35522461baa01fc26f015e04644118033024a157413d855710ae21647f38fef18ee067c1a7803f0fe21da20cfc26f0aba02bc382819e84df04644118033024a0cfc181826f007e15341e6890909be132c06683270bc500fe411803f0c96155c14b8859076a3fbc19a85230ed109be08c8aed14422bd42ba84f10d821c9c3a4411980660cfc08c80af0aba0b241a782a7069e09ec26f8e0d019a04d409f818705fa09ba164c5d1033d0466019865d007e202c1a78119054f14d40e2d123144d0466019865d007e202c08e827b09be033432a81c5059204643128531054e1a1445342c98a522b9a08cc0330cba00fc2ab88571fbe04646b78b08823300cc32e8118838b152c85b86130b8d046609286db006600fc405834f1c1a04d42ab885704f60c0c19f8163012a04641648b1082333f7c7f3830302320df419081c503a213fa164caff05f220c2131cbcb14b6236c35a419f95ee1bf414b8ad8811f067c537808f14ed085e7b48125067e3b6c2a4816f0182031c47d82c8833f017c2ac88591fde20ec2c5413395ee2bcc7f28a20806700cc099821707860f343c485cf06060d8c3a08125067e3da4393854d257e0b3c3bc86591db615242af816f033e3b9c06080c704c6484a1e6c8230fbe11021e1c217069e04cc019812507860c0c1e682cf08ce173a167c333083a14d429b82cf17b20be404a921b0845107619981b914fe02540b1813508460be433341b986660d3c0eb86e303710f362ae844108ce124c36a4217826615d410b8133006604941e18ded0b6a1afc181809508ce058c8b481350b8a0b8a099c3cd02661c3420e4133883a0f340998033078602bc1708535104229843ae86b4883b0f341a781330066107441185571c1a21647f78135015e0c0c09f88390ed32b948b38adc883b0f340998033078602bc20e85350aa22b7220ec34f0aae383442b813f1fce10721e6c7a10ed2049419f83cd0606164e14384cb0b251e860998033024a142405580af07861e8429a87f68f43155c42b8fe718ee21743de8a5b13161ad23b4c13300661c162e888230aae21647f7885710863f9c05786ab0606151c57645d1815e154456c83c38e0a0882099c03302660f0c2e8870d869e111c17045d18e4e119c17085350a6e15948a5870d17b10f0e09980330a9a1c9c1b183c310461e242ab92bf0ef2216442d86590dce3fbc3ce855f0ba21aec378c303033e44122e8cabf15ca0be439843c3826600cc23383c3092714d429b8b0087871c9c2ab88571fce0f0c20ed1d5143d0f0e2ab88630f461742099c0330e4e04cc1e183cd809e11b489180d506aa0f3420e8bca878704cc0198727024a142423380ab22d20c0c2ab8859105e0f0c35a8a5b1782182c8d443c3a2d20d541e186d514ed0f0e8b4855710b220bc1e18a6f0c1642b21e1c3551c1a04d402f906b0f8104ce01987270266208c2ab885710b23f9c7f786aa826700cc3938467144245a43a240338066173c01980f7007e)) (q (ReplayFast.packedGroup 6 0x9ec18081af0b2a12dc022407194f601c49808a7100ca29b4054897480e3215c7f38fdf23ea45d46b781350dce296c1358018804f00740388075023e309c0138c28823f007403a812b00e101d63c38071003a42dc08f807504920d040d1c0af033311b4727407589063f942ad83791c9e01d208fc071003a215c7f3811f00e200743c390b70bfa002c02584831fca217443f86750ba6215c7f3922d1696175c60080951252061e18086b68257236c7f28c2a823f076c6144075868202ba038c01d14ee29ec15d8787216e442c35d8fa9115a20fc9808a71024e08bc1a08509015e10dc21d86fd0fce296c536811b06e60fea00ec01d00e201d408f81a3025601940f9820f033104ae03a834f025647640c3412b803a01c403a811f03460d3c005880f015e257c56985050edd047e03a811f0255066646082f082574764095411f803a01c403a811f0332019405c81f3801623045644199803a01c403a834f00161e1c85b8341015e4834198875b03322b4a095c34f030d047e0d1807580e200740058a1d00ea28c408f8755145e0d1c4078933015e23145164075803a002c50e872300e2049c2a481f3145e1cfc1a38509018209a444e92a105f602bc50f88112516228c24b86290cf6046c7f3863d03b204ac03a83b90986370c50d41f3803a047c03885390ab20d4c5168065057101c600e8071034602e400593011599068e8eb8856830f002c56a836c80e30074513834f00e2110497f411f869e01c600587231b65007649c801d0a92002c0f9812700e2153440784391fd6228c24b887d02de3c4c18c821d0ef901c60f9801d015e10ac03880af00df14142ad845d024e01bc14682b3023e0e448c9837303461004366861909b901be0c3806500dd07ce00e800b08560a7412281f306761d549808a4e83e7091453f854d0e820d3c2a483470c5224cc9808a4f15360bec16b91991022204c40b80cd1fce1fac3fd887f1b8611ac1b88a3d0a2e42040f986670e12446408a88830e3909162ab92ff04890a7663a80af0aae18bc122c55b014a0d1c49984c6841f0d1c49940718a0a0a7200ec939069e0ccc038820f1ffe049c451842b058a125c33d917d20ae13a42758333113a0d3c7ef87670c7a3f9c0bb80cd048a00742ad850f147236dc52e42c5858a25d4544420f815e083c038422f868e42dc30c823e841f0d3c199822f06923ffc7f38fdf048a083c2ad43499c9e0d242328065151101c621584cd10223f9c6e1833300163f9c7ef8fd5026a0dd454f8a4f147a2274122908b00e2199c373826a86eb4bfc86282450b5507560ea862e869311ac5584341824e21f421d8508864f04144224321971206745bc431797222e0c4d98b7886072e1c5c8835d0f710bf61ae835916950bd660a87c715d9050e09a814b0c4202ba08dc143023508d617d8234848b3f9c7ef824485e31d5457e421b81ba04f410d42cf866208ba0bac2fb02e90b367f38fdf041f13548fa420d85ea1a8a0f9c2fb06620a0c2b881f304ea18f43388673041e083439290ca84eb0d8c27682750dce069c40142c986c20bc20d1c1a320950aee51083b314f10ae62328a22856b09a452d424f88da093a153cb67182e1164632428b971e24444298ac6850b1c241354271922a115a135c30121f1067e6158c1f09fa0dfa0cacc01032a2efa0c3c46b155d00a601490c4825b30ac37e8bca806700cc5e14029a5ea19d2005c2930016004428280290526061c096800b002204440cf85390a6e0cfc0d080ab04d609c417f8eb1031609bc53c8d8112c611fc2418bff00ca309a138c4cf00d60ccc0ce924314d109ae5178af5160e490c4b1847f0906404c0328b20838b1f3c9164029830e47bc2fe829301fe002c0088111034202ac01485370a0a0712014c187034202ac8f785fd0526002c00881110052260c0ce80ff14b62f044b1926f08fe2efa014c187034202ac149800b002204440ce80ff143e2b6c4b1926f0ebe00a20e2c3590c6e155c7068859027e1fac52d9103143d061e0e2829300160044267811104d619440c3426b9046439c3db80a4830f0a4c00581110022061c17f8287038a155c31b8863009e1e8c7b1859d0d761ccc51741c58526002c00884cf022207142ae8c750f6e37b20e2c3410526002c0088111030e0bfc0cf8535038a04942848eb10156062c1378a7104d6258c2418205182509be2ce9151110d09ae5388c17042f034c83a41c5833e14d4005811106b207120cfc00b050a04420c3c1870a6a067c0ce8a610f6e2f0a0cfc19d15b9061e1ac8e0d0aae18dc0c3813f10c616ec52d418786b2133c2ae86371c1a04fc50f4175a44a4b8a047c505189101ae60e819d1795014e56c819d15dd002e035800b025a014c07b808f015e05d497185390a6e393c282855117c229a4032847f17a905d60ba834f011e02bc005812d01ee0cfc029827b060601ac42b885910c63f9c7f787a318ee05dc0668655030e178c3888f2704d60c847b186bb0e2613345724175811e02bc005812d01ee01ac0ba819f0a2614e45e585cf0cd9067e97180ae82eb023c057800b025a03dc0d0805304f60c0c03588571fce3f7c63b8a5b179614149728749179a1aec1b18657057647a2047c00b034202ac09680f70a8a014c13d830300d6125c43e8feb042e09bc1c1804d0d761b6436880cb1d9a) (q (ReplayFast.packedGroup 6 0x452a058c4fd174d01d649c8007001602bc215807500e202761348a4c80eb2a54038c53725c5009e28289b4803b142c61e4007801600740138007158e01c457a833900ea02bc04e80f108922bb204ec007003a01c457a800b158e0a5c27c885880eb001c00e807115ea002c3978ac680e3009c003801d041e2bcc5108071101e2bb429a930110ae20d4314854d090602c43a24071803a001c5108027041e2bcc24180af1c9e21743de8075000e00745108027041e2bcc24180af1c9e2164114850500162b1c576853509221b1c259806f820e14240558a2115e6120c4964007804e0074005800700de083c03880f1045e002c013806f00e203c4107801d009d01c6013806f041e001c00e80af00e201940d18a7914da14e4281855680e302bc317820f21ce0984538406f804e1d0400e854900de153403882bb013a049c45184971a4e0acc1cd840d01aa157c1c6409d803a01c415d8007045d01c600e800700de009c407862900e2002c23690c50ab209245c385171e922d0404e82851785027619b835505060bdc8f2923f0fa202ac3fd87910a12082c9584071a60229c2037c01d000e02bc0378199057501be00380af004e00740cc87470c5e01bc5384007804e0074005885710b23f9c7f78007041e01c404e80b301e3153410787411fd621f4693839d1e26103c38040b3a45a002c873806d25b247945a48225179502765258a79018a0cdc29c822280e302bc42b8fe70016007401388591fde001c1078071245a19a442188350ec6027405980650b9e03c43978bff01aa050c1d591dd0a32136c373826b169103c6005893b171e419c5c180d50a721d3c3a683ab08d2477430686010d7a146426d86f30f2a21dc32640b3803a009c003820f015e002c42b8fe710b23fbc038922d013a19a4421876321ce01b431d8ded25b2086c06a846d18c22e3c4cc8b49182a05cc29083110cae124487d81390216102420586cb10ee46b45ff8fbb0756193437984da813b31dc5e5872f013901c6525872f14f1001e42b8027003a001c03880b3106a3f9c23680d523ca05cc09a82630a9a08aa059c071000e009c00e800b0c52153442b88351fce11b405980d523ca08ac5e440b388da18a4407854d10ae20d405680b181aa08aa056c8571fce027405691e5178502b629a850b0d8e0cdc42e887f0f7a216411487fb10ae3f9c06a8c6123ca262c6ea8173061a255405580ad0162142408384b3054a03f41088307016502768f28b7880e3007401388571fce21647f78a7701e229e4003880f14e218a400588c31496153400c8057050a296a02bc46b0d8e142c29a833710b61e7442c87fb10ae3f9c41f835505ee0b8c02b817725561cc409d813701b61b9c37a84ed031a18f40fc85ff081217b2003c01d015e01c4003885d0f7a215c7f3800b01aa05cc09e8139013a049c08f8b8d0e5e309a08fc4a311b626644c580ad01621e2c3e1810f0f12141471c409d815e0074038800710ae3f9c06a8173027204f4630831110ba002c87382f521f6102c04e8b8d01530754613409d815e007417a84fd08da21fc3de800b11b626644c580b10f16207c3c4806d0c7616f47d7903309160efc0a9400780e221743de846d000e049c08f850880eb049c0958508800f0074038846d015e002c42e87bd10b208a40038b8d1826035429a85b1020e19942844007803a009c0388ded08da02bc005885d10fe1ef420a800700ea02a442e87bd0a6a0272054c0a9025702ac4c540a990ba1ef442c82290a12041c2d8809d92fa262c6ea8621015a02c409c80b280eb0efc2eb8051091619d43398f991e2e17f431e81050ade09fc27984ec800f217443f87bd10b208a449d8b87131637543108535092202ac05680b1000e04e4284878b020e207c80684b10d761b1470f80810bfa0c1a038c0af10b23fbc42b8fe7004e00740058a77149603c463b8a7914b6012c1a38071024e10c408d8509018e01d413f827280eb051c422826a80e321647f78a7701e229e4057822914e214d42d881070a1202ac29a8859045216c4084810b09fa1b1c2de88c314ee216c3ce8863082a11ac10d8071013a1e6403a8827086e4274044409d81b607dc205809c80eb1e644138e1f213a181475a4071877e175c24591c70595009e00e8027144201d442b807111ba2bd2038c071015e01d442b801d004e2bdc0f98a2080e301d442b8071003a009c510862f10aa2bb40328ae880eb00740138af706ba48245104071803a04cc013c01d0016009c03880750152076c1228065043a11b41ae85590ab6145429c8bff01aa04ac09a915907a21a0a122c00b003a009c0388075015208be873826083b7076c057421d9856300429c847f0ab1076e00e8027001601c403a80a9034711b413088dd0ab6439c281806517fd02a603888571fce076c42c8fef172243946154075803a009c03880750152068c0f9c62902570d7406a846d18c2098472287d50a2a1b9c3cf827081534c0460b80651182300203ac027003a01c442b8fe703b60074013807110ba1ef403a81270151047e05591de80eb0074005802700e2215c7f3922d1696047c1a3928523ca01d45e6411f8bd202bc0ce8bcd023e049c08d8509018e03040a383010122449208fc0af10ba1ef442c8229068e4a1435d8c170a6a403408380a98a1202ac33e407586be) (ReplayFast.packedGroup 6 0x49c00e800700162e14282850f015e2fdc43e8399007e30240358d811816439444f81a51a5901ae537850910be02ac16e8c0c807f125c537854511b6302c28480cb014612b47f28c0c806b00d4035803e809f122474187d8807f00d429b8029024e151400e855710ae21647f38fdf105e3fbc35383470a1202ac01f8a77009e01d6057805990fa0e0c3a8404f833a4b94056403f8a6e155c42c882f00ad00d6014801d000e002c5378143006a00fc057885f07ee303201fc19d1782139c60681a50f2500d60038029024e002c00e81430a1202ac537805f0e3100a600e8007001645a40148ded0b6a0efc2c0850b14e22e1c23c80930d7215640af88cf10b221743f587bd006a0fb432e8118806b11e405a860b006900a600e800722d2002c03a8029009e18ec036812b08f223ac0498b4904f63ca2014c0750016007400391690052012c36d803f099e022402c80b50aae216441788571fce024c07080b310762d2a059d1ad23ca0af202cc55710ae3f9c5258a7100b229ec32e801880b3155c42c822900b2230c42b8fe706ba3f0c8fa87e922da1bb403086e90c8a036c0c683871d4102262ab8859105e215c7f38089016a02cc04980e11682305c13d912b0cd62f0a059c479016a08a441780e101661b1c02c922f07120e144b8819518020b0c8fa87e9019e034430140b381260c5c5c882ad06060d743ee8fc2811308a45258a7114da1b1c2388385107a0f3c917403f801600a403a801d000e11cc035803e806b02cc07c80f5031e00d2035c479016a1c6202cc6c7092a042485f40578c1610a201fd1690aae21644178a4b14e229dc305803f015610a201fc6c71186155c42c822910ae3f9c2a68509020e0544259848f09ea0064384805714b500a603a801d000e45a400580af0aae21641148fef10a600a4027806d0516305423c80930b7a14840358337021204dc5a4838917fe02248d68c268053007400391690aae216441788571fbe3f9c05780750016152c025834700b200a463b92e5015a02d4049803f01c31dfc85b85fd215900fe01f91ad169502b652d8a7b07a60062014c00b000e007403a804b00b20efc8b4855710ba21fc3de8859105e00a45388c13016a11e430584270baa03e407a803581a200d2014c00b003a001c8b48075009601641df855710b208a441780af092202b401483370d8e16c42de810b021202243b884190e75022623c80b50aae21743de88590fd6182c10c80f901ea38fc0c080d10f1d00a60498479016a155c42e87bd171a0c84156860b01f200a403f8088815b02bc0058a4b14ee1b1c30580e12159016636d83470a9645a42ab88590452215c7ef8fe7015e31dc02c92e5028e02b45388bc3182e024c09e414794da2efc600809307a62cf2056c137070a2e443bf8f8480b31b6c8b4855710ba21fc3d4848d1a163de402c8bf91826182c8c640598aae21743de8859045212441c28ebd14da2e0c203841b0b6203e407a810900b101d600e800722d2002c53781430c6e2cfc0a38075000e00740058143028e29bc601930110b208a442e87bd22d22e143638c0908e615340a980ab0a12041c0a884b3091e13d438480ac82a730244c58a6e80eb197403a414798064c0442e87bd10b208a442b8fdf22d229bc31b8b3f068e002c2a58b85015e1dec2d892e51782041c606850907a602ac4c58c08828736045c28525181504f61e98b40825718e43c4812b1f7104ee36382f70a8104de36388008267069447540a98152304a095c60f0e5104760ae8508823320ec60b40e1815602d42848a71020e13f42de841f0a4102ce23b81d322f102262e98186807f00fc60f40759076303200ec089003a0b3c45f401d8a6e007403a4089869e0074003800b144a257c565407b859a3ffa03ac00b0fbe287200ec01d099a206441f88be803b007403d8feb0d76001c03a834f01c20d3c14f8a9280f7002c0038075066615ac03d82e10a16022204bc34f046902263aa8c4080f72e742248b9480eb007419980070016152c025834f00ea128c0938feb092e21f428486cd009a02ac0658ecd03de025c05180a1095a02cc03d82fb05ae20447f3817701124a2c33d863d075e060c1e385fa8113035454a407b8f0e01ec2448e071c6e02240be829900761fe421140b3869e22345264075803a001c00580b300ea046405c914a8233002c1a7833305c20464498854d0c9e1dfc85b910b0c3e0db4370855f10221abc7f381aa82330d3c199850b0d1e318454540b38666001c0599007229502ce17081b90c3901d61998b950a6a26c200ec01d0a6e047200ec0070016007403a80b281fb2a4c9218b5a80eb0074003800b00ea1d541a7808f22462a4a03ac333173a14e438b401d803a01d41998007001602bc095834f06da20447f38c770232139c07e412b803a001c0938509243a0d1c03a812b0efe147474186548257002c00380af0233046408fc07b25d104665cd8a4d0a0a1d7207ecb312486297a00ec01d015d02ce4148c48803b001c00e856b02310076057801d0a6e0ccc05982e109fa31d492181b6816700741a38075000e002c3728537016606e463a40b38a6e0b8200ec34f00ea0ccc003800b0166165c5cb801d136902ce003834f0666002c28280b31b924574921914a816714141a3854b05c214d45ca819d05f62f641e98c3f10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6600e800b230e01b429c801900060ab400e800b0bea141431b819d14b501b600182ad003a002c2fa803d0c12060200cc003055a0074005803d040a050c0d2855910ae3f9c3d28018803b033c00e8007007a09e432b904d019a01b42fa88d10686051c828856b0a0a137a067c01d000e00f413c8657209a03340fd8fcb00da17d4007800302862e3c190850525c6445c42c83051fde11243a78b870bfa046c1a188cd20350076003806d00060ab406781370006047c007801c826f000c156806d2472295a00ec5a5069a492c00e411f91e6492c5ce40cf800e000c5258143011f0d6436a406d8c1200f6036800b0e8200f41b19233032e002a036c003019e29540478bb90a721f7c03640cf800e003c047806d00060d3c06785a5049e1a3400eca57003a448a067c06d069e000c0678539066a4c140eb8a4c819f01b41a7808f0006295c5ce85370da9023e01e80cf00da000c0478b9b09362952047c007068e047c82880ab007a01b41a7888d0006293429b808f22f1047e01e815f015e01b4001813725c6023e42b8fe7106a057c057800318ee1f7c5268757149101b6001808f171e14e45c68a4b0906236c2ac8ac710b23fbc36a8305260a1d345c285a500d9023e0018b8d007a023c067c8bb000d023e0018a4b02be2e145c4853722f2215c42c883502a500f600182ad007a001c2fa811f011e461c06785050275033e0678a56811f001c2fa800f02fa4b8c29b85391e36023c3b78c5282fb0ab400385f502fa215c4318fe70f4648b463b8dab00e629a20bec17d0a6e14e45ce417da5c605f442c808b1fde29343f28a56823f001c08f803d00060ab40ca8535031a06242d28ba4832b17d400182ad007a0d3428281a882fb05f452a411f807a000c00385f5023e14dc0ca8b9b0aca03fc0ce86b4832b0ab400383450bea0d340ca8199245a120c1ad41998a6e452c07f819d14bd065629b8a4d026e034c2418a03031f02ac828411f80060ab400385f5123a4b8a01ec13d023e000c156803d000e06048c3853902fa292a01ec03d00060ab49168fe710ae18bc0c68175170d06368c3800a8303050c53c817d8a0a18da08fc003055a001c2fa85c51c9e215c7f3922d003103f629a804f8c5e124427e822c805f21140dd8db7111e0b22001c0fd009e0bec08f8007082a082445d85f5019245dc282811d02b6039c6c48d451bce0b5400187ab005d047e00380fd0a96225c027815f023e02ba02fc50505f60cc48a5834f0bb1013e003818101fa013c0be815f015e152c44b805f1c9e216442b8835033a3f9c916818f0eb214141a38195031a2f020cad05101560a6c0fd836302361394466812f03760f142bb418f967e063629b81528303001c02780fd02fa057c057818102be02bc0ce80fd0526081c8b492e310ae20d442c8153031a2f043df84d2804b1efc012418d8c42054c09a826b178106068b485050c6e4b8c42c8857106a054c59f417d82be02bc537853725c6215c41a8fe70a96001c44b8a77033a296c3ab8018809f03f4107803d02ea001c45d800f0bea45dc6f6810708da156c027885724ca2d020bac5a5000d00f653b80070b4a22ec0078ded007a28da0b9c34f0a6e009a0afc00f000d03f6003800f015e1cbc07e414783f60d8c32b827923d103f60038147001e02bc17d850501fa057c29b81730d022a4a0b9c8d11f8a1e247ae415f801e05d405740fd866205d429b815f0b4a03f20afc53516ca490c0524147801e02bc0a192e310b208a442b883514f2051c605815381aa1b54310840504ba0c4426b87b2828f45dc2d281070b6230520a1cd810b4a439a012d2a9035e009209ec5f5000d04ee91686371fce14e442b876f177104de29b8535172902de64d80b682671224200412b860206bc8b882e9008a052c73f411984f240b2085c3311dc9042631586190abd03de47d90e3005501ee03d86de81c30d3401340d18ed613d2059c3450c4e1dfc2a180b2819f141439040c389fa16f205ec53f048101a61a180688177049407b40b38efe1472058c34f05f902b61568b2c81270824003401185260042044c0c303f901d639f857a80df1514229406b8a7a097a001c0bd000602ea02cc2f7050643548f24053833a29a2027c5350fc216c201fc6e7221900d69728a5880530a442c1401d81622eba003c00b000e00740148aeb158e14dc01a8a2108f2156442c882f1fde439457a804f15de141401f404f824e14240558058807f00d40938029003a002c563800715d6288423c85370ab221647f790e515ea1424101805309ce00fa01ac01d0052001c575853700162b1c5768575006a013c51084790126235c55c8af50cba1ec2027c035003a00a42ba8aed000e2bac29b800b158e2bbc248813b15b2013c57a854b068e2884049820307a62ae2027c6c70a6e1cdc872841711ad00d600e80290aea001c5758af308ee00d401fd21d009e288201ac00b000e00a400e8aed158e15d45758af308ee235c57a8473006a153486288590452288436385370a12041c0a884b3091e13d43848744806b00a400e800715d62bb40058ac70aea2bcc23b88d715ea1b1c577806f0a4100a60148035007e14dc03580b508f2156442c882f0a0a01d2035c007003a00a401a803f024e1414057887d070601ac0998a7880d714dc28480ab034a154a01fc0350052) (ReplayFast.packedGroup 6 0x14d429c80350dfa01245ec8be11782013c8ff826916f9013e09e80350dfa007429b87730f25012600c803500164ab4003403d90222064166832e806b007429b80070686000c47e905101e6303200ec13d03660072013c1fb06be13941e58026803b1f7c00e402784f207ec1af84e5023206f4196847d0465007609e80030daa11b406a826106223cac42b801d080a303200ec8351012135c22b40198032009c09e8035003a05d478d81b2803b000c3c1813d000e1414052855710ae345c00e40358016001c0fd8343027a000c52c8ab314f600f40928733065200c415f4027803204f4013835d006a05d478d8868806b02944344027804e012200cc019068e1cfc0058003000e04f40fd88bb007a007442b80350f4e01c452640358a0a452c2ab401d8016000c7f38fdf003a1f2c01a403d8016000c52c8689033a29aa00cc13d0032009c0058003000e05d43ac890f0d9a013c1e592a90dfa0ad2013c293000629ec01e813c803304f402480270526000c00c862f10ae3f7c7f383470a96002c00385cb040e07ec0429129003a066c3e28112804f000c3c38053004e04f2029c0030f0e42dc53d8007027a18c402f404f84d229dc53784770f2500f60ba833102e600f2024c003153e29ec29a8331012d009e88582932252000c00c862f10ae3f9c7ef8007001607ec034835f003b09946c2401186a20722005c011003a04f4003801100161694013922d0fae22b497288f30006315c9258c0c804f0d0c1ac8f1b10d2000c5598a7b00921ccc0ce86bb1dae29aa005c011001600761568003000e05d42fa80b1003a009c13480030162009c59f84790f25009e156800316ba2d2c29b8331004d00765238269146d002e00e80e5003a48b47f3881111e600440058003000e05d48ff8b9f046e303200ec01100160074001800702ea17d48ff804f0a6e00f4537404f800e17d41ac8868803b00440058003000e05d42fa91ff152a29ec52c853706620382008c011003a014c02788a91075014e008801d245a3f9c42b8003000e17d431780df24960b6a027c003009e0ab45bb8b6703aa04f2027d22d1fce215c4088003000e17d43178c171b56037a00ec0070022007402785f5010e014a027c003153e2acc00380030bea461c0ea8a58803b057c04c801d009e014e1568a3d03aa2912027c15f01320d74052804f14e22a7419a807a809f001c1a1815f01321bf41ae8739014a18bc24884fd10b23af488b8e0d25c23f0c1148fef013617ac03081390df61be4027812500aa1c8454988f100a629a202aca6f14b6230c029c2431191013e05280c50e421b7c1988a56803b057c04c80a500062a7c5238ab3000e075431784fd06b20d0c52c88591c1a04947f7813f14d623243378a7a802300440058625031a020435d8007000602c42fa800f22ee041c07e8019003a085c1568269168100760018c5d224500665278a9f04d229c2008c15f015e152c0058003000e172c05886bb0022006410b915d10d1006600180b1229621a2008c15f000623f462e855710c61e8c008863700d9004600188fd02be31742ab88630f4602bc0588e0d0272445c54f8a9514f623e452380c3009e08dc06c8389002e1f0c086400b803a044400883590032014c91688f31fce1f5c42b88ad0c5e3e24005800318aa363463240538032007408880110016014c02a8d8d153501560018ab106b2158a029c01100062ac40888359084a2a4200cc01d022200644c6808b055e14d4049805280330444008800b00aa006437e839521ba22b441f8d8d001601e478d92e280f303fc4238a5e80330154008800b000601e45598d8d00062a549828335003101e6005800301fe211c5358a95098a04fc07440558022044402a839521ba22b441f862f151601e454e835314e10156088801100062a7c31788630f46015403c8ab31b5629ea03cc00b0006222202ac003002213f454a8055156602f400c40558006004429a811106b213f4706813f14d60a1c17f800b067a000c092854b1ec63ac491d884e803b007402a808f00f20274067817516c5033e29a883a813b01e47f2805480f3023c001801d00aa2dd403c817516cd01e629a8078811f01540728055003a000c04e808f0a6a05d4632409d80aa00740458535012705d400182a680ab007402a8a43012614d40ba8a3c8127000c2c24055810e00740018ab10006001c1bb85350b4a2a7a00ec01d00aa024c04e8fe516b102760af80af0a6e06ca049c00316ba2dd429b8079855a000c05881c9169501b61568003046e2d2a02ac15f000648b447980d30fa21f5c7f788ad00aa1d1c29c82af01321e9462a8b9b139a391486c833901261be437d86470e9a1d3c364884d00f1015606988f300a6263472286ef188d014e91687d50f7a034c479800318ae31540458483000e23f407a8345031d012629c80030e5e21a452c401d82be04c400180b1003200f429b8869003a291a01ec09d152900760af813100064b8c434886314b21e8c02a4019800629ec53b8a6f072a28da001c01d00160cf401e874100060d8c32b823d0c4607ec13c81190c2e47a42c689010b9a0aa42dc4003803a002c8c38003055a00641a6801d001617d428287e3003a002c2fa8003055a00641a6873d003a002c2fa8003055a0124029801d007a18240054049803a00f410280491525)) (q (ReplayFast.packedGroup 6 0x2aa45478607091211842bc4033800600b419c87470d8601540198c2500fe301c3ff853d182201945fe850707560f0203fc53f100d00ce019802d0e8e0154003807b8cae0d8c13d81af0602126470c826d0e0e08042c4831e80e3228400340558f120062016c02d04d2000c0178a748023152c88590b722520484008402f8dde46ca016c003005a00bc02a8c25043e2c7a02ac055017200ca02ac00300aa308c10f8b1c80ab012c05c8003000e0d1c2a583d318422bc419b80551822414405591b913160c3c3dd87eb043201c202ac00315e20cdc00383470a960f4c610849100aa01c66038347060201c4284815b02a21adc193826a80e30c0488083470182031c0488103064e1ada02ac46f016a182c29d842912de20cc18a87ef043100be001802d24d2001c1a1802f18f213ec04285f909b2066c05f802717e500be0178003000e1e3495982810172000c0bc8bc68067000c26c8bc6805f000c01780b9184500be00380b31176122405c800301660d0c1b181fb09ca301c610847b01aa00bc3ac812f255100be00184cf18221b1c280800318221b6c1a1836303f613946038f9f1ef237fc89484bb070a21e408283f917f900b60018aab14ea2ab4016804b005e1364532402f800628ac19882fb068e152c1a78007099e0f4c55481e51026205c40a882f10fe1e740198a9920a2046c2119199026a033402a80c7086200ba02ac00301562aa45158a8f243a122430584610556109c5418383012a4122019c0030d8e140439a85d30bae0c0435b8095150500b60018a75066200b41068a64805b000c53a8007068e0a6c17d87b5051e00b48288759119a04bc0dd91d30aed00b61a3829b051e081c8bd87bf0225003e0018634800f000c003800f015a0014520401d800629d403d8a98801f001c00780610065003e0018007001e007402a833f024a0a1c17f88c91d62062c0168069000a18cc038402d80061aec0038055001e128c03f8335000a00b203fc00700d90076001806d003a0cfc092828705fe3ac4039818b15561424055826f0c6628aa00ec00314a6085c5db400f800e003c00e8033800600cc02a8069000a01f6001833500f3299417c86a28067000c0368033024a01cc5558a9900be14248f78a2b015621d2039c0030009017e0018aab044e2a62019c00314a62dfc95986f705b200ca00ec003003a003c003805f00aa0cfc09282ff1d62062c034800500e3000c19f8a2b153201f482840698006190202ac00300aa2e2a02fc01d000e01b4039805580060cd49218a52803b003c003807900da00748c3805e803b000c1a68343176a2e8c30485a520a202ac02a400f800e003c034800314a600745bf400f801e001c03c807100d901e6003806d00f2000c09282ff067e3ac40c58635000a1424515807d815609ba03cc00315a21edc529400f800e003c03c806080f7000c3d78a6480f3000c0398b8b00e30d34035406d800629d40028b8a801f001c007806180c201a6001800507ae2992030c00307ae2dfa007c0030946001c0078061230e294c5da92430c120c249398bb2801f000c6118b8b0c12461c00740618006017c030860917690186001849100be294c5d98bb5173214040699243245a14ec18587d10faa08a43d987bd0836458a02fc003044218d202ac00314a62ecc5cc80d31c5d014e8448a98802337a41e340078022001c1a7805306721302029c0030022001c1a7833914820bec8a7404985f6112a016c00315322ab429e87fe800f000c5a28a7501a6001c83a8c24800f000c0088b4514ea001c0248af1005a304400186c303ea42e4603806517fa0d6406983390e6e48b426c87d10faa1f4c5e392c10fe61e7c412836106020c4c12381350dce1382016c00314ea1b0c5a28af103ea42e4603854906b247ec280853d092207d436183390e6e1fac1148215258222d480684af0bfa0a542018383005a084a024c00300222d1453a804918221694027cc07245a14fc874404980062d1453a91fb0006140429e84910d8608a47f788b5201a12bc1c78107083245dc603400780062d14001803500220124610800701ae2bc2003c3430b4a414405580068093004401a8003007b30440e29088806b000c53a4033869a45349164011802200cc0018331200e2902019c011069a0cc491b40118006004453a8217168900460018c23000600446128003041e29d45a28c2106b2034c91687d50f7a1fcc3cf80e70e3646e423786431baa2bc4055845b049601fc8bb8089073e0ea40d3815100f90076069881a8033000c0048a748023000c0058c22801f000c0738c0714ea2d146088c21091203542318405092214ec05b88e48017000c6038a75168a22ac6e18c210faa002c3de841115e1002e00186091849001e0018c0718422d1423d89628007002c003813d003200747e28175230e45dc46888bb020e048c08b800f06ba000c00885350a72053c5d38483066200f41b64011827a05d40058007230e234445d9177020e003c37e811702463f1401986b506a600445c04033806a033c5d288b718c5000e09e86fd000e000c0a18049006a2de401981d5025901260548b8c806b0d74003800b09064bec35986e7019a040c00d400f800e003c09e8003006a0d3c32f8003126a000c0e48c7b03aa319201ac003182e067c5c8401d827a001c00c801d0a6e) (ReplayFast.packedGroup 6 0x21f40b1804d0c5223ec0f780a3095a40bc3c384eb00ea0ffa00fc003000e012c2a58005015e0184959814b03e207b40c38163036a09fc0918165022e00ac349869d07161b6c200804900760f5417d801f17310186003804b068e152c00280af00c21b6c0288629077e0e4c0b1816500da18942429285219a110c308823080db1e1c01e827f00d900f611c856d093a00f2036cef51dee1c94036406180c201e43bf807d0d3a01ec02e407f80062ff45418c3912b22d3a03ec007009607c203dc42107aa3d5c1ef8f4480f3001c02583470e7e001405787870a9a07c413f8363030e07b412d82570efa04040ef4061800e012c00280af08020ff41d883af00c201d634e81f080e3000c406406da1a23a3469b81931af9018600280af0f0e12242a6862902c6048c0b281170056103c81a875308a1017e69b8eef07b23bca02ec00317fa2a0c0c88c3880b3000c6088b4517fa301c06984750b6d015662f8efa80a7000c1a787231482453c027c00314a60bec53a404980062ff417d8b92807f079c2e181f0807b1534068403b8006301c5fe83d5003d00de0018c3717fa2d3c9238c38804347540108fe7066a3fe2013c00314824a24556401d8006294c0298aaa8037000c6038743184900360018a41151e253c5544007800a02bc003800d00361e0c00e802f11a209e401383430c76420c828887d03de02fc78985a7022a4adc07b40279fd6009200ec003001a001c5298a75155600744688587151d0076001800d1556294c53a834f00fe1134547401b801a001c1a18005015e0a6c2a6872d003a00bc00d401d84f2195c484817f2099006e0018aab14a61b0c00280af0e5a299453a807f01162a3a006c003000e0d0c00e800d003613ec48780850bf216a405f8027000602e45db91cd16fd006e0038005015e07fc2a68037040e006c040862d0abe13b4482812e806f0014057854d06c61cfc0fd8343092e4144884827723d10036001801d000e22ec1a18a5306620bec006890f155a1aec00b80850bf2062c2d480bf0e2a009c532401780062ab43ba8aa8801b000c52982fb151e001405786090a9a2aa42448461001a442c0408feb0c5a186c54c855f0d8e13b47a9812f023a127405f8074801b000c1a1829b050218245548a5311c6152c0fd8005015e1aec2a6834f05f60cc411b84231022204c7f387fb02ee0a8c15080cd01ba036c07d803b002e00343e1906f021e050429d8455013e09d200ec003000e22ec53a8c07080a118c06a801d184a0d7441b863d255242f45e3401d800629d400380d51176301c2318b8b000a02bc3048489003a000c2a6854b01023fac316861b1822157c36384ed1c0a04bc053849d09590076001860918420d0c00d9051135a02ac93e401b86860a6c35887bf0dc1003e00280af01ce006a003c007001e00bc00e85a504ce00cc01b80b9015900de001863b18be00bc13e85c88067000c5a28b8b007a308a010c003176a2fc48ec810a803b001c007802f003a1e0c01080e723aa3f9c408827d250208dc0564025800604a2010c003168a2e2c6118c07184a0ce4361853f1f2e404200ec00f000e001405780e7003a006e1a78003005e0084959895b003500860018dc5008e26b43438c5f0c7617240568b6f00922d8200ec003168a2e2c0278c228037000c0568b57166e2dbc29f8840801f001c00280af03fe003c7e280c90b4a45dc70e85e7040e44a408381230d76039c00d801d005a000c01092b3004900b600186531689007600186bb0c121a7c33092b3003a0096001895b015a2cdc1988058803b000c5a28c2101aa37aa007c003000e003c959802d003a256c012402d801e001c3b1800b8016000c95991da804b000c0568b711f622cda00ec003168a49545e3400f8006001405781ff000e003c00e84fb0c4e47547f3881104fa00945078020804b0d0c25585090bce0172010d1d51fce20440018237015a2edc069803f1c89007600280af03fe26b430480470e12081c0108660801f000c5a286530ec6002a003c00314ea294c17d833114820d348a7400580060074002801d004a003c00380bb005900be0018784805b000c03e8a74804b0074149800700da02ec001801d0e8e01cc39f802514560ccc03c4025803a01cc14980070f96018402f401d803a00940018b7f027e1bdc5c592b310550096001801d1716000c00e8a53004a24e45684025800600740128a5300e200bc5db4025800600745298009000e2e2c3c4878706c624e456881fb122600941408b7f25661342012c0031716294c8ed82f3004900760018033005a015403d92b3006e022400e406386721d2c1b4401d8006007453280650dee04fc5418507049900de01686c3000600b4019807b2566023c031800306720d3c048803706d21d2c5ee409180062b8437b924e80c7000c03d92b300aa00cc0168339000e133c1a7809100c6408c1b5409186860ce43c68281028e24044dc818b0bfa0a843fe8e46811f000c5478a650d86022e29f88ca80f700b43618055006600b403d808985f6476434d407b8006001c17d834f235a01ec5418aad0a0e1bbc6dc40378c1e02d401b8852808b0d7c13d81af060201ec3c18f3f008a04ac35885e10db90156019802d0d86015403fc0030e8e1e2400482fb0d862aa41a78b0514563f142d290b280ab000c3a387890012))) (q (q (ReplayFast.packedGroup 6 0x3bea017c0031d7e3bec768869d0c923d4c16883e117fa2bec5c98063186d00b604a801a805701bc84a401b800600040038005015e006c959804f029600bc0b18165024e18ec62f802b1b4a35cc075804501ce385a015c003000a02bc00d92b30296058c093816502d20004027802f0f06449402387090066003c342867902cd006e0018001000a02bc00d802b0006006c0008007004e0014057802d007a00fc7ae863b0656372c2cd812710fa3dbc2b981631d1605240a588e9006e09ec77f40379a9200dc82a83e3075a3d5201fc003000a02bc00a802a807b001405780070002006c01385e5005900562a687410c761514093849710fa12e42d3801503b100b60018f5d005a00ee31d8776805b3d84093806f0e3e3dba015cfeb0eed00a62a687410c761514093849710fa01bc1cb8065097200540d687c902dd009e00180190012294c5158aa915560d3c36191828037000c0008005015e3b2c3c48783004e006c33f869900523fac02a40298a9a18ec195812710fa12e43be831903b1006e0138005015e00043c187890cd23b2c003801b0052000c0b1814b1fd6317c7ac8d471ebe38b41f38bfd172630c461b8bd1094a232a014c1630296153431d8545092e21f425c837b1d16158448490c28037000c0b281270c76317c6c58f591a8e3d7c1f3801a804f00043c485e5000a001c00087890f06009c0a880af000605140a58149077e19a4014863b18be351c7af801b1b16031c0158e8b009a07c40f683a704f6149a015cf5f1eb20ff4277871f1ed500a62a6887d00de3a2c11d890903da0ebc82a402780060efc334816302ca049c31d8c5f1b16351c00d8f5f003f1a6477d401b84b20bbc4378e6d0ed63d9c2d781c311263a747458f468003000c00280af0036442c85b85a100024acc027814b001217a400f8163008202540f78026803f000c00d90b70002013c0048613000a02bc959814b221616841a3854b02ca049c89486e102f61ac41d2911905da0bac0da832301ce247a000c01b221642dc2d08005015e00040aa815b0a12007c01387cd10f9007e04a80018036000400f802b02a200a48858005015e42dc28487cd10fa44a40158145029642bc0a4800700960d1c39f807d03da095c82a402ba16e184c885800700960d1c2a58005015e058c093912902f613dc82b81ed0792079a00fc01b0002007c014c3c91dfd007e00d90b70002184c2f48347000a02bc03e8695219a100411f86da8023153442f80108003000c00d90b70bfa001c00c800900e22aa41a783671eba352477f881704fe21fc0008a830bae0f8c33a4001800600240038f5d221642dc2d083470a96001405783bf00021eb44258511094644a430886e1097e05ec1d286291ede13dc25a88e88037000c00280af0036041400f92b3009e052c0148e9b008e1e1c34b868b0d321774040802b004e060c02081d1005a07ba015c005015e052c0b18165224a1112014c14b0bca1e1c02382850cee1a7c040401f8036041400280af003e1dfc345867f010200a4020815500560744013887d03de402427b85bf247a0614016c2e72125009e89486e10d5a009a015c5db07e20fd427b887d247a1c0c37040298036007c3458081020a0d1c00280af005200ac028909920a2058c0268629074500ae014801b003e1a2c04086990cfe1a5c3bf8105000e012c00280af10fa1b8435681e7034e00ac24c81b1089e05440168eee8057017c03f40298036179400fc01b020a0d1c39f8007000a02bc3c3854d003e073413f81e306c616646e08029022e054414284a70056094c28d402986c615341a3854b0e7e058c284814b0075007e00280af0f0e153400d8105000e012c1a3873f007a025400f83f307d6177c0f3803f036206bc1b1802b02c614243148145097a00a43668fea807f0fac08285df03ce06fc2958497093a1b6c3708450807b04142b4856f0b8217dc01f401f800a02bc3c3854d00360414003804b068e152c39f8095003e0d8c6e081e7036206bc01581630a1200ee31481450052127437f84ad0f921df2015c3470e7e048c08b815100560804253402d80063bd40b18e21026a12a45d18c1112fe2f8a00fc005015e025443e800700963a347778ef5077e34dc00f816502a235f4729805b03260b94868401f8006333477a81631c4204d40a584a917c62e8c608817116c1006e001800700960d1c39f8005015e007c020815502b61424024801b2566013c0a6808d018e00ac0f78ecd07420284016803b0d3a09ec02c807105f6490c056403b80064acc0f482df1bf500b63c38709050a09fc6fd401b8092007c0ad8509000e0014057803d0efe006c0288feb0da6219c01d827b005a0dbc4088fe723aa014a01dcef51dee01741f08ef2803700f43bf8049003e056c2848005015e21f401d85b32252072c0ad8155000a02bc13d808d00364784013c82d09ed006e055814d05da031c373801b23b6009a01ec049003e010400280af0f0e00f4028880f03dd00f600280af0f0e1534024801f02b614240aa8041000e0d1c39f808d00c209fc1b182850026031c01e849f0ace1fb2030c01f02b6001401d40138026032c05084a680773bd477b8eef07b600ea024c095003d006e001801b14e900ee0018ef51dee3bbc710881d0952212200fc00700960d1c2a58005015e007c093849720a2) (ReplayFast.packedGroup 6 0x71c31e87830d410076034800080370d7c38580668007000c474401980064aca00bc00314c900560018a408027000c554401180062a3a007c003153100360018a2a8017000c555400980062ab2003c0070c660a240cb4001800a02bc000800b001a00240078005015e001c000815702c2002c006800905e6009c00885e50c76372c195887d0ae613dc18081e100360b0401680e3213601da008c007001600041798009004e003400280af002a003e7f581e100490026006800b0002055c08e8009216e442c1a3854b000e001405787cd10fa44a4308856902f617a427b921d20c1002600685e500060014057800102ae0584005800d023a003c00c8009060200b2007c00322161aec6e28011003200240e781e114a629947648e6305a617ba006c013001a000418082f300360d3c010802c801b000c003800b00020bcc009802702c200140578dc5002a3fac62f800d1f8e35cc7e083e7003d003600280af0016004c003800105e6009c00a8feb02c2003c001836501ce317c6e28d731c2e00347d780ef00a5003e005800700020bcc0098027090a00140578001000e002c1798027002a3fac6e28365001a003c02940138006002c000816102ae0bcc0038005015e152c025811d221642dc009849710fa1b341a087cd024212b400e90cd078e00640048071002d007624487db08660f1c27b85cd03d5004e001800b221642dc000811d068e152c0b08157000e001405791290c22392c0bd84f70026418490e85e9086e00240118a828027152c005910b22520d1c308817b000242dc08e8e4b02c200a420086951e5a3d0438f8f328017000c000816102ae05741798007000a02bc00587890f061534009802b0c76317c00e86970cfe1a64023801f1a7e3ca41f18f1c803b000c009800b000205840ae82f3000e0014057863b18be0c0400e801f005e00cc6b583e11ac100ce1f383e31f4900be6b38fb307ca3e7a00fc00317fa2bec5c98c3717a20d3c031401d8006317c31d87830f121a44342869d003a3a2c00f802f00062bc46088bfd0a1a1fd2017c34f005e3cbc69f83e71e51007e21a9084803b000c62f863b0a9a19a400e803700723ca43cd83e71a7d0076001845d18be02ac0b68487085a00cc56a834f06d6204c40b8fef0f7a007400f802e8067000c53a8bfd0066138c192402f80062bec5c98c3700c62f42009c00b0f121794001800b000a02bc000815d02ae1e0c2a6802b18be18ec3c48ecb02c2001c180802f002643341ff83b1007600f42a49137072605bc18d831d01ee18542078113093a40da01ec0030076001405780070002055c0b08ecb00161e243c1815d0a9a00ac31d8c5f06020034179834f15aa0dac4098fef003a00bc009800f04f6466c07685a325960e9a01dc003000a02bc0008161000e055c765800b0f121e0c0ae854d005618ec62f8301001a0bcc1a78ad506d6204c7f7801d005e004c1ff83b102da392c8cd800f085e490406340139d160efc2a686910d3a0fa424284f70eda004c6c18f351a7e064c74a401382d60134009402f8006002c00280af000205740ab87830a9a00ac003878902c218ec62f8301001a0bcc1a78ad506d6204c7f7801d077e19a420083fd0d221a1434e8485001e00bc01b80399e123cd479d80391e5d00de6c88d9d1aee368c6cc85af10d900be1b1816d23d2138c0508412801b000c53a8b8b1822308c5e3927b2111002e005800105e6001c006801b00e20d3c1b588111fce4754016c00314a629947d88aac8037000c00d8a74803f1e6c07c83e707be3c1200dc0032491003618080008017000408e83471d96055c0038005015e1534005887d101e26b484a804d0eda004a005c77f0002055c00280af0016003408285690ade0ac2006c00b0002047400d80811c961dfc00280af0156001c025816102ae0c040068109091a00b421083d5003e0f741ec8f7e803f0f94901400d8a9a13dc88c801f09da196c83084512439002e000811d00360204725877f068e152c0b08005015e00a4082830100161db42af85f30be210fa005c001000a02bc0b0811d010200a40828157060214b42a6876309ee446427a811507de114424e8e83010613b4005800c805346ec200401ba2521dfc000815d02ae0584765811d003615a402887530d76001405780ab000e152c179830100521b9c3b5802f077200b401b842d091900de1ea803700e20d3c1b5888b102900de0018a751842120476e402d800600b2017c003064a00b65418bd1247e30d2014c4f72232122c830843d2439007e13f8e108037184400280af0a9a152c00d810509ba157c88c8de8803718448948005015e15342a5801b030a0ff420083b9085a122200dc3470a9600140579119022a37a49208159018e04ca000c003000a02bc000801b02aa056c00f8029256602540178feb10fa3c4c016402f800618ec62f8e3d1f823a1c3958fc703ba074475c83bd1dd900a600f801b02aa000400280af005e3fac43e85a71e261b7427b8573070100560148014805f000c01d401f8006006c0aa8001000a02bc3c1801f25661c2404a802d899213da00fc0010f061e2400d8005015e00b400f8545092e010c07881ee803f000c00087890c76317c00f800300360554000863b18be39ac7ac815b1c5a00b400280af0f061e240038f5f1cda1c247af802f04f6)) (q (ReplayFast.packedGroup 3 0x4c0038009006a0d5c00180190eca163c45780150f46007a003c013002e00d400c8007246a0052003c0010a9600142aa800f231602ac1a58467002214ec00f8813105e001c02b800c803f272c003800c800b001409840138026007c3bf80218006002400c80350cc645d200fc019006a004c00080050a9604c42d6851f001a0024001833321d9004e0008073002500761948031056d006600c801d00021c9c00280ae803300640108068803b007400f802180320be40398016803f000400e82f3050e01cc0048125067e18cc05d8eb1001a00540c583330b3a07d4128826f102217f405588b3058e095428480130382) (q (ReplayFast.packedGroup 2 0x2c367800706be006c2c140078002000c0028727000e0022006c003000200143938009006a006419a869b21da20443738fe7126e370c00a4003806a005c1a5800300160cd400c8001001a003c1b588131fde068401080051fd610e435d8b1300210036001800b006a005c1a5806a800f021c00a4003802e) (ReplayFast.packedGroup 0 0x100e6000419f8003050e001417f81251ec6052c00e9197001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32156 : (runProg 6 (evenMask 217) (s32156,get4 s32156 0) p32156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z4696 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R Z5716 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2743,Z7146,Z2743,Z2743⟩⟩,⟨⟨Z148,Z3830,Z148,Z148⟩,⟨Z1254,(R Z4862 u72 72),Z1254,Z1254⟩,⟨Z2049,Z5988,Z2049,Z2049⟩,⟨Z2872,Z7386,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5474,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u60 Z2245 60),Z6580,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3038,(R Z7643 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4527 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7749 u108 108),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R (R Z4802 u72 72) u96 96),Z1127,Z1127⟩,⟨Z1940,(R (R Z5743 u96 96) u112 112),Z1940,Z1940⟩,⟨Z2772,(R Z7227 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,(R (R Z4889 u72 72) u112 112),Z1329,Z1329⟩,⟨Z2133,Z6156,Z2133,Z2133⟩,⟨Z2888,(R Z7524 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z495,Z4370,Z495,Z495⟩,⟨(R u93 Z1489 93),Z5504,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z6700 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3061 60),(R (R Z7666 u24 24) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z926,(R Z4550 u96 96),Z926,Z926⟩,⟨Z1760,Z5632,Z1760,Z1760⟩,⟨(R u113 Z2553 113),(R Z7030 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,(R Z7801 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,(R (R Z4821 u72 72) u112 112),Z1161,Z1161⟩,⟨Z1973,Z5800,Z1973,Z1973⟩,⟨Z2796,Z7312,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z282 78),(R Z4002 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1359,Z5427,Z1359,Z1359⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,⟨(R u60 Z2958 60),(R (R Z7571 u24 24) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4430,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5535 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7687 u24 24) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1016 84),Z4595,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,(R Z5654 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z7095 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,(R (R Z7831 u64 64) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,(R Z4842 u72 72),Z1186,Z1186⟩,⟨(R u39 Z2033 39),(R Z5846 u112 112),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2836 u103 103),(R Z7341 u24 24),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4028 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1402,(R Z5449 u112 112),Z1402,Z1402⟩,⟨(R Z2215 u47 47),Z6500,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2996 u124 124),(R Z7605 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4491,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5567 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z6860,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3209,(R Z7722 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4656 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1835,Z5678,Z1835,Z1835⟩,⟨(R u84 Z2667 84),Z7118,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,(R Z4704 u112 112),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5721 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2749,(R Z7155 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3859,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1286 93),(R Z4867 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6008,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2876,Z7490,Z2876,Z2876⟩⟩,⟨⟨Z469,(R Z4328 u96 96),Z469,Z469⟩,⟨(R u29 Z1470 29),Z5480,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2253,(R Z6600 u64 64),Z2253,Z2253⟩,⟨Z3044,(R Z7649 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4531 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R Z5602 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2525 49),(R Z6985 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7761,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z4807 u72 72),Z1135,Z1135⟩,⟨Z1948,(R Z5749 u96 96),Z1948,Z1948⟩,⟨Z2776,(R Z7236 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R Z244 u77 77),Z3883,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1341,(R (R Z4894 u72 72) u112 112),Z1341,Z1341⟩,⟨Z2151,(R Z6208 u108 108),Z2151,Z2151⟩,⟨Z2893,Z7540,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),(R Z4379 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z5514,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R Z6736 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3068 60),(R (R Z7670 u24 24) u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z957 u20 20),Z4562,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z5637,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z7046 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,Z7810,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1170 u24 24),(R Z4826 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1981 39),Z5805,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u39 Z2803 39),(R Z7325 u108 108),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4008 u72 72) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z6440,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2964,(R (R Z7577 u24 24) u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z547 76),Z4447,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,(R Z5540 u96 96),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6838 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3179 u64 64),(R Z7696 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4603 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1823,(R Z5659 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z7100 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3418,(R Z7842 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R Z4847 u72 72),Z1193,Z1193⟩,⟨(R u39 Z2037 39),(R Z5853 u112 112),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2840,Z7347,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4032 u72 72) u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1408,(R Z5454 u96 96),Z1408,Z1408⟩,⟨Z2232,Z6516,Z2232,Z2232⟩,⟨(R u60 Z3000 60),(R (R Z7617 u64 64) u108 108),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4500,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5573,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3237 u47 47),(R Z7729 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u84 Z1037 84),Z4670,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1845,Z5694,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z7122,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z5733 u96 96) u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,(R Z7166 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3866,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1304,(R Z4872 u72 72),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6068,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,(R Z7504 u24 24),Z2880,Z2880⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4347,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1476 29),Z5493,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2264 u12 12),(R Z6640 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3048 u124 124),(R Z7654 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4535 u96 96) u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1749,(R Z5607 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6998,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,(R Z7775 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z4812 u72 72),Z1142,Z1142⟩,⟨Z1960,(R Z5769 u112 112),Z1960,Z1960⟩,⟨Z2780,(R Z7256 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z259,(R Z3990 u72 72),Z259,Z259⟩,⟨Z1349,(R Z4900 u72 72),Z1349,Z1349⟩,⟨Z2158,(R Z6248 u24 24),Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z7544,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4402 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6770,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7676 u24 24),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4568,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1800,Z5642,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z7057,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,(R Z7817 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,(R Z4832 u72 72),Z1175,Z1175⟩,⟨(R u39 Z1989 39),(R Z5810 u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2817,(R Z7331 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u15 Z305 15),(R Z4014 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1377,(R Z5438 u112 112),Z1377,Z1377⟩,⟨Z2197,(R Z6456 u24 24),Z2197,Z2197⟩,⟨Z2982,Z7585,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4462,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1557 29),Z5549,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2446,Z6842,Z2446,Z2446⟩,⟨Z3183,Z7707,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1025 84),Z4607,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1827,(R Z5667 u112 112),Z1827,Z1827⟩,⟨Z2626,(R Z7107 u24 24),Z2626,Z2626⟩,⟨Z3462,(R Z7850 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,(R (R Z4852 u72 72) u96 96),Z1198,Z1198⟩,⟨Z2041,Z5859,Z2041,Z2041⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7361 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z366,(R Z4041 u72 72),Z366,Z366⟩,⟨Z1412,(R (R Z5459 u96 96) u112 112),Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R Z6532 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3006 60),(R Z7634 u24 24),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4513 u96 96),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5580 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6877 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3246,Z7733,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1041 84),Z4679,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1854,(R Z5700 u112 112),Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7129,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z4732,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1930,(R (R Z5738 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2768,(R Z7172 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R (R Z4884 u72 72) u112 112),Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z6136,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2884,(R (R Z7511 u24 24) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z488 76),Z4362,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1484 93),Z5498,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),(R Z7661 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4545 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,(R Z5620 u112 112),Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R Z7019 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R Z7797 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,(R Z4816 u72 72),Z1146,Z1146⟩,⟨Z1968,(R Z5782 u112 112),Z1968,Z1968⟩,⟨Z2784,(R (R Z7277 u64 64) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z269 u14 14),(R Z3995 u72 72),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1355,(R Z5420 u96 96),Z1355,Z1355⟩,⟨Z2170,Z6288,Z2170,Z2170⟩,⟨Z2942,(R Z7565 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u15 Z525 15),Z4422,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1507 29),Z5528,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z6821 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7681 u24 24) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z972 84),Z4584,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1814 u103 103),Z5648,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z7087,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3392,(R (R Z7826 u64 64) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R Z4837 u72 72),Z1180,Z1180⟩,⟨(R (R u39 Z2001 39) u47 47),Z5839,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2828,(R Z7335 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u15 Z314 15),(R Z4023 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1383,(R Z5443 u96 96),Z1383,Z1383⟩,⟨Z2209,(R Z6476 u24 24),Z2209,Z2209⟩,⟨Z2992,(R Z7598 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z599 76),(R Z4472 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5555,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6850,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3205,(R Z7715 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z1029 84),Z4620,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨(R Z2651 u20 20),(R Z7113 u24 24),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,(R (R Z4857 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2045,(R Z5868 u112 112),Z2045,Z2045⟩,⟨Z2868,(R Z7376 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4045 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),Z5466,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),Z6548,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3011,(R Z7638 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4519 u96 96),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5587 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,(R Z7741 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1051 29),Z4691,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1865 u108 108),(R Z5710 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2726 113),(R Z7138 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R Z4701 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z5718 u96 96),Z1871,Z1871⟩,⟨Z2746,Z7148,Z2746,Z2746⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3840,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z4863 u72 72) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨Z2873,(R Z7387 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z446 65),Z4318,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5475,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2247,Z6584,Z2247,Z2247⟩,⟨Z3041,(R Z7644 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4528 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R Z5598 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6979 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7750 u108 108),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z4803 u72 72),Z1128,Z1128⟩,⟨Z1943,(R (R Z5745 u96 96) u112 112),Z1943,Z1943⟩,⟨Z2773,(R Z7229 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z4890 u72 72),Z1330,Z1330⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z2889,Z7531,Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4374,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1490 93),Z5505,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3062 60),(R (R Z7667 u24 24) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z927,(R Z4551 u96 96),Z927,Z927⟩,⟨Z1761,(R Z5633 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z7031,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,(R (R Z7802 u64 64) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R Z4822 u72 72),Z1166,Z1166⟩,⟨Z1974,Z5801,Z1974,Z1974⟩,⟨(R u39 Z2797 39),(R Z7320 u24 24),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z283,(R (R Z4005 u72 72) u96 96),Z283,Z283⟩,⟨Z1360,Z5429,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R Z6424 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2959 60),(R Z7572 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4434,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5536 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2361 109),Z6831,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7688,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1017 84),Z4596,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R Z5656 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z7096,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3412,Z7835,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1187,(R Z4843 u72 72),Z1187,Z1187⟩,⟨(R u39 Z2034 39),Z5848,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2837 u103 103),(R (R Z7342 u24 24) u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4029 u72 72) u112 112),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1404,Z5450,Z1404,Z1404⟩,⟨Z2229,Z6504,Z2229,Z2229⟩,⟨Z2997,Z7606,Z2997,Z2997⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4492,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1594 93),Z5568,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R Z6862 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3211,Z7725,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1034 84),Z4666,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1836,(R Z5688 u112 112),Z1836,Z1836⟩,⟨(R u84 Z2670 84),Z7119,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1101,(R Z4706 u112 112),Z1101,Z1101⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5723 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2750,(R (R Z7157 u64 64) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3860,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1287 93),(R Z4869 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6024,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2877,Z7493,Z2877,Z2877⟩⟩,⟨⟨Z479,Z4330,Z479,Z479⟩,⟨(R u29 Z1472 29),Z5488,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2254 60),(R Z6603 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3045,(R (R Z7651 u24 24) u64 64),Z3045,Z3045⟩⟩,⟨⟨Z883,(R Z4532 u96 96),Z883,Z883⟩,⟨Z1735,(R (R Z5603 u96 96) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6989,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,(R Z7767 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z4808 u72 72) u112 112),Z1137,Z1137⟩,⟨Z1950,(R Z5752 u96 96),Z1950,Z1950⟩,⟨Z2777,(R (R Z7237 u24 24) u64 64),Z2777,Z2777⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1342,(R (R Z4896 u72 72) u112 112),Z1342,Z1342⟩,⟨Z2152,Z6212,Z2152,Z2152⟩,⟨Z2916,Z7541,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z500 76),(R Z4380 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),Z5515,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3072 60),(R (R Z7671 u24 24) u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4564,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1770 39),(R Z5638 u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z7047,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3353,(R Z7811 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),(R (R Z4827 u72 72) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),Z5806,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),Z7326,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4010 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨Z2965,Z7579,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z548 76),(R Z4450 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),(R Z5541 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6839,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3180 u64 64),(R Z7698 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4604 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,(R Z5661 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z7101,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3422,Z7844,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,(R Z4848 u72 72),Z1195,Z1195⟩,⟨(R u39 Z2038 39),(R Z5855 u112 112),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2841,Z7350,Z2841,Z2841⟩⟩,⟨⟨Z354,(R Z4034 u72 72),Z354,Z354⟩,⟨Z1409,(R Z5455 u96 96),Z1409,Z1409⟩,⟨Z2233,Z6520,Z2233,Z2233⟩,⟨(R u60 Z3003 60),Z7625,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4507,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5575,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6871,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,Z7730,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1038 84),Z4672,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1847,Z5696,Z1847,Z1847⟩,⟨(R u49 Z2693 49),Z7124,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),Z4718,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5734 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,Z7167,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z182 76),Z3868,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1307,(R Z4874 u72 72),Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z6080,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2881,(R (R Z7505 u24 24) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R Z483 u12 12),(R Z4350 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),(R Z5494 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R Z6644 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),(R Z7657 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4536 u96 96) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1750,(R Z5612 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R Z7009 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3324,(R Z7776 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R Z4813 u72 72),Z1143,Z1143⟩,⟨Z1962,Z5773,Z1962,Z1962⟩,⟨Z2781,(R Z7258 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z260,(R Z3991 u72 72),Z260,Z260⟩,⟨Z1350,(R Z4903 u72 72),Z1350,Z1350⟩,⟨Z2159,Z6252,Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z7545 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z504 78),Z4406,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1502 29),Z5525,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6798,Z2329,Z2329⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7677 u24 24) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z4576,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1801,(R Z5643 u112 112),Z1801,Z1801⟩,⟨(R u49 Z2579 49),Z7060,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3370,(R Z7820 u108 108),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,(R (R Z4833 u72 72) u112 112),Z1177,Z1177⟩,⟨(R u39 Z1996 39),Z5812,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2818,(R Z7332 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u15 Z308 15),(R Z4015 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1380,Z5439,Z1380,Z1380⟩,⟨Z2198,(R Z6460 u24 24),Z2198,Z2198⟩,⟨Z2989,Z7589,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),Z4466,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1564 29),Z5552,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6847 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3195,Z7709,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1026 84),Z4615,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1828,Z5668,Z1828,Z1828⟩,⟨Z2628,(R Z7109 u24 24),Z2628,Z2628⟩,⟨Z3463,(R Z7852 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R (R Z4853 u72 72) u96 96),Z1199,Z1199⟩,⟨Z2042,Z5862,Z2042,Z2042⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7363 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4042 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1413,(R Z5460 u96 96),Z1413,Z1413⟩,⟨(R Z2237 u108 108),Z6536,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3007 60),(R Z7635 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4515 u96 96),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5582,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6882 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3255,(R Z7734 u108 108),Z3255,Z3255⟩⟩,⟨⟨Z1042,Z4680,Z1042,Z1042⟩,⟨Z1856,(R Z5701 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z7130 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),(R Z4799 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1931,(R Z5739 u96 96),Z1931,Z1931⟩,⟨Z2769,(R Z7176 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1322,(R Z4885 u72 72),Z1322,Z1322⟩,⟨(R u109 Z2116 109),Z6139,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2885,Z7514,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z489 76),Z4363,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1485 93),(R Z5499 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6664,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u60 Z3055 60),(R Z7662 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4546 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1755,Z5621,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3331,(R Z7798 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,(R Z4817 u72 72),Z1147,Z1147⟩,⟨Z1969,Z5788,Z1969,Z1969⟩,⟨Z2786,Z7285,Z2786,Z2786⟩⟩,⟨⟨(R Z271 u14 14),(R Z3996 u72 72),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨Z2171,Z6372,Z2171,Z2171⟩,⟨Z2946,(R Z7567 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z529 15),(R Z4425 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1509 29),Z5531,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R (R Z6822 u24 24) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7682 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z979,Z4587,Z979,Z979⟩,⟨Z1815,Z5649,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z7088 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,(R Z7827 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,(R (R Z4838 u72 72) u96 96),Z1181,Z1181⟩,⟨(R (R u39 Z2002 39) u47 47),Z5841,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2831,(R (R Z7336 u24 24) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4024 u72 72),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1395,Z5445,Z1395,Z1395⟩,⟨(R Z2210 u47 47),(R Z6484 u24 24),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2993 u124 124),Z7599,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4474,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1568 29),Z5557,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6855 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3206,(R Z7716 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z1030 84),Z4651,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1832,Z5674,Z1832,Z1832⟩,⟨Z2660,(R Z7114 u24 24),Z2660,Z2660⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1234 84),(R (R Z4858 u72 72) u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2046,Z5871,Z2046,Z2046⟩,⟨Z2869,(R Z7377 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),(R Z4046 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),(R Z5468 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨Z3016,(R Z7640 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z830,(R Z4520 u96 96),Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5588,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6960,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,Z7742,Z3261,Z3261⟩⟩,⟨⟨(R u93 Z1070 93),Z4692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),(R Z5711 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z7139,Z2731,Z2731⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),(R Z4702 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5719 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2747,Z7149,Z2747,Z2747⟩⟩,⟨⟨(R Z164 u20 20),Z3854,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1267 29),(R Z4864 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2068,Z5996,Z2068,Z2068⟩,⟨Z2874,Z7390,Z2874,Z2874⟩⟩,⟨⟨(R Z455 u77 77),Z4322,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),(R Z5476 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2248 60),Z6588,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3042,(R (R Z7645 u24 24) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4529 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R Z5599 u96 96),Z1723,Z1723⟩,⟨Z2522,(R (R Z6981 u24 24) u64 64),Z2522,Z2522⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7753 u64 64) u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z4804 u72 72),Z1133,Z1133⟩,⟨Z1946,(R (R Z5746 u96 96) u112 112),Z1946,Z1946⟩,⟨Z2774,(R (R Z7231 u24 24) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1332,(R Z4892 u72 72),Z1332,Z1332⟩,⟨Z2149,Z6192,Z2149,Z2149⟩,⟨Z2891,(R Z7532 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4377 u96 96),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1492 93),Z5508,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R Z6712 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3066 60),(R (R Z7668 u24 24) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z934,(R Z4552 u96 96),Z934,Z934⟩,⟨Z1762,Z5634,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z7035 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3341,Z7805,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z4824 u72 72),Z1167,Z1167⟩,⟨Z1975,(R Z5802 u112 112),Z1975,Z1975⟩,⟨(R u39 Z2801 39),Z7323,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4006 u72 72) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1363,Z5430,Z1363,Z1363⟩,⟨(R Z2184 u108 108),Z6428,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z2960 60),(R Z7575 u24 24),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4435,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1535 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6832 u108 108),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7690 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1018 84),Z4599,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,(R Z5657 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7098,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3413,(R Z7836 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R (R Z4844 u72 72) u112 112),Z1190,Z1190⟩,⟨(R u39 Z2035 39),Z5849,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2838 u103 103),Z7344,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4030 u72 72) u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z5452,Z1406,Z1406⟩,⟨Z2230,(R Z6508 u108 108),Z2230,Z2230⟩,⟨(R Z2998 u124 124),Z7610,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4494 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5570,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2505 49),(R Z6863 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7726 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4667,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,Z5689,Z1837,Z1837⟩,⟨(R u84 Z2673 84),Z7120,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R Z4707 u112 112),Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R Z5724 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R Z7162 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3861,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1292 93),(R Z4870 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u72 72) u112 112),Z6052,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2878,(R Z7501 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4342,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1473 29),Z5490,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2256 60),Z6616,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3046 u124 124),(R Z7652 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z900,(R (R Z4533 u96 96) u112 112),Z900,Z900⟩,⟨Z1736,(R Z5604 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R Z6991 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,(R Z7769 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1139,(R Z4809 u72 72),Z1139,Z1139⟩,⟨Z1954,Z5754,Z1954,Z1954⟩,⟨Z2778,Z7245,Z2778,Z2778⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨Z1346,(R (R Z4897 u72 72) u112 112),Z1346,Z1346⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7542,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4386,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5516 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2323 109),(R Z6747 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7672 u24 24) u64 64) u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),Z4566,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨Z2575,Z7055,Z2575,Z2575⟩,⟨Z3355,(R Z7814 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R Z4829 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),(R Z5807 u112 112),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2809,Z7329,Z2809,Z2809⟩⟩,⟨⟨Z300,(R Z4011 u72 72),Z300,Z300⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨(R Z2188 u108 108),(R Z6451 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2978,Z7580,Z2978,Z2978⟩⟩,⟨⟨Z554,(R Z4451 u112 112),Z554,Z554⟩,⟨(R u29 Z1555 29),Z5544,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6840,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),(R Z7704 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4605,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,(R Z5662 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7105,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3427,Z7846,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R (R Z4849 u72 72) u96 96),Z1196,Z1196⟩,⟨(R u39 Z2039 39),(R Z5856 u112 112),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2843,Z7351,Z2843,Z2843⟩⟩,⟨⟨Z357,(R Z4035 u72 72),Z357,Z357⟩,⟨Z1410,(R Z5457 u96 96),Z1410,Z1410⟩,⟨Z2234,Z6524,Z2234,Z2234⟩,⟨(R u60 Z3004 60),(R Z7631 u64 64),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4511,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5576,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6873 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3244,(R Z7731 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4675 u112 112),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1848,Z5697,Z1848,Z1848⟩,⟨Z2705,Z7126,Z2705,Z2705⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),Z4720,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R Z5736 u96 96),Z1924,Z1924⟩,⟨Z2763,(R Z7169 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3873,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1315,(R Z4875 u72 72),Z1315,Z1315⟩,⟨(R u45 Z2090 45),Z6096,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2882,(R Z7509 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4351 u112 112),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1481 29),Z5495,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2299 45),(R Z6648 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u124 124),(R (R Z7659 u24 24) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4538 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1751,Z5618,Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R Z7015 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R (R Z7781 u64 64) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R Z4814 u72 72),Z1144,Z1144⟩,⟨Z1963,(R Z5779 u112 112),Z1963,Z1963⟩,⟨Z2782,(R Z7264 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z263,(R Z3992 u72 72),Z263,Z263⟩,⟨Z1353,Z5418,Z1353,Z1353⟩,⟨Z2160,Z6260,Z2160,Z2160⟩,⟨(R u113 Z2934 113),(R Z7547 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4414,Z512,Z512⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7679 u24 24),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4582,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1811,(R Z5645 u112 112),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z7061 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3373,(R (R Z7822 u64 64) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z1178,(R Z4834 u72 72),Z1178,Z1178⟩,⟨(R (R u39 Z1998 39) u47 47),Z5813,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2820,(R Z7333 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4016 u72 72),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨Z2199,(R (R Z6468 u24 24) u108 108),Z2199,Z2199⟩,⟨Z2990,(R Z7596 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4469 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5553,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6848,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3196,(R Z7711 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u84 Z1027 84),Z4616,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨(R u60 Z2639 60),(R Z7110 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1200,Z1200⟩,⟨Z2043,(R Z5864 u112 112),Z2043,Z2043⟩,⟨(R (R Z2866 u24 24) u64 64),Z7364,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4043 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,(R Z5462 u96 96),Z1414,Z1414⟩,⟨(R Z2238 u108 108),(R Z6543 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3008 60),(R (R Z7636 u24 24) u108 108),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4516 u96 96),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5583,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6889 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,Z7735,Z3258,Z3258⟩⟩,⟨⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z5703,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z7131,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,(R Z4800 u72 72),Z1124,Z1124⟩,⟨Z1936,(R Z5741 u96 96),Z1936,Z1936⟩,⟨Z2770,Z7207,Z2770,Z2770⟩⟩,⟨⟨(R Z218 u13 13),Z3877,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1327,(R Z4887 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6140,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2886,Z7519,Z2886,Z2886⟩⟩,⟨⟨(R u78 Z491 78),Z4366,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1486 93),(R Z5501 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3056 60),(R Z7664 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4547 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z7024,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3333,(R Z7799 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R Z4819 u72 72),Z1148,Z1148⟩,⟨Z1971,Z5796,Z1971,Z1971⟩,⟨Z2787,(R Z7291 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z273 u14 14),(R Z3998 u72 72),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1357,Z5425,Z1357,Z1357⟩,⟨Z2179,Z6408,Z2179,Z2179⟩,⟨(R u60 Z2947 60),(R Z7569 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4426 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1531 93),(R Z5532 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z6823 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7684 u24 24) u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨(R Z1817 u103 103),Z5652,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R (R Z7829 u64 64) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1182,(R Z4839 u72 72),Z1182,Z1182⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨(R Z2834 u103 103),(R Z7337 u24 24),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4026 u72 72),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1396,Z5447,Z1396,Z1396⟩,⟨(R Z2211 u47 47),(R Z6488 u24 24),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z2994 u124 124),Z7603,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4476,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5558,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2490 49),(R Z6856 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3207,(R (R Z7717 u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z1031 84),Z4652,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1833,(R Z5675 u112 112),Z1833,Z1833⟩,⟨(R u84 Z2661 84),(R Z7115 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,⟨(R u84 Z1240 84),(R Z4859 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨Z2870,(R Z7381 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z421 1),(R Z4047 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u84 Z1441 84),Z5471,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2243,Z6572,Z2243,Z2243⟩,⟨Z3018,(R Z7641 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4525 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5589,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6971 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R Z7747 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4694 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),(R (R Z5712 u96 96) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,Z7142,Z2734,Z2734⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1091,(R Z4703 u112 112),Z1091,Z1091⟩,⟨(R u45 Z1880 45),(R (R Z5720 u96 96) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2748,(R Z7151 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3858,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1281 93),(R Z4866 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6004 u108 108),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2875,(R Z7396 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z459,(R Z4326 u96 96),Z459,Z459⟩,⟨(R u29 Z1469 29),Z5479,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2250 60),Z6596,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3043,(R Z7646 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4530 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R Z5601 u96 96),Z1729,Z1729⟩,⟨(R u49 Z2523 49),Z6984,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7758 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z4806 u72 72),Z1134,Z1134⟩,⟨Z1947,(R Z5748 u96 96),Z1947,Z1947⟩,⟨Z2775,(R Z7235 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,(R Z4893 u72 72),Z1337,Z1337⟩,⟨Z2150,Z6200,Z2150,Z2150⟩,⟨Z2892,(R Z7539 u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4378 u96 96),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1493 93),(R Z5510 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6719 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3067 60),(R (R Z7669 u24 24) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z7045,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,(R Z7807 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u24 24),(R Z4825 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,Z5803,Z1976,Z1976⟩,⟨Z2802,Z7324,Z2802,Z2802⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4007 u72 72) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1368,(R Z5432 u96 96),Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z6436,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z2962 60),(R Z7576 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4442,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5538 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2363 109),Z6836,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z7694,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4602 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R (R Z5658 u96 96) u112 112),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7099,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3417,(R Z7841 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R Z4845 u72 72),Z1191,Z1191⟩,⟨(R u39 Z2036 39),Z5852,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2839 u103 103),(R Z7346 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4031 u72 72) u112 112),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1407,Z5453,Z1407,Z1407⟩,⟨Z2231,Z6512,Z2231,Z2231⟩,⟨Z2999,(R Z7611 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4495 u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5571,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),(R Z6866 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7727,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4668,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1838,Z5691,Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R Z7121 u108 108),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z4708 u112 112),Z1105,Z1105⟩,⟨(R u109 Z1906 109),(R Z5732 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z7165,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z176 76),Z3864,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨Z2879,(R Z7503 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4343,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1474 29),Z5492,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),(R Z6632 u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3047 u124 124),(R (R Z7653 u24 24) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z901,(R (R Z4534 u96 96) u112 112),Z901,Z901⟩,⟨Z1737,(R Z5606 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R Z6994 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z7770,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R Z4811 u72 72),Z1140,Z1140⟩,⟨Z1957,Z5757,Z1957,Z1957⟩,⟨Z2779,(R Z7247 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1348,(R Z4899 u72 72),Z1348,Z1348⟩,⟨Z2157,Z6244,Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z7543,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4398,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1500,(R Z5521 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6766,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7675 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4567,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1799,Z5641,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z7056 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3357,(R Z7816 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),(R Z4831 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),(R Z5809 u112 112),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2815,Z7330,Z2815,Z2815⟩⟩,⟨⟨(R u15 Z302 15),(R Z4012 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1376,Z5437,Z1376,Z1376⟩,⟨Z2189,(R Z6452 u24 24),Z2189,Z2189⟩,⟨Z2979,(R Z7581 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R Z564 u79 79),(R Z4452 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5546 u112 112),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6841 u108 108),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R Z3182 u64 64),(R Z7705 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4606,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1826,Z5666,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R Z7106 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R Z7848 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R (R Z4850 u72 72) u96 96),Z1197,Z1197⟩,⟨(R u39 Z2040 39),Z5858,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R Z2863 u24 24),(R Z7352 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z360,(R Z4036 u72 72),Z360,Z360⟩,⟨Z1411,(R Z5458 u96 96),Z1411,Z1411⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R Z7633 u24 24),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4512,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5579 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6876,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3245,(R Z7732 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4676 u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1850,(R Z5698 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7127 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),Z4730,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,(R Z5737 u96 96),Z1925,Z1925⟩,⟨Z2764,(R Z7171 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1316,(R Z4883 u72 72),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z6128,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2883,(R Z7510 u24 24),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4352 u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5497,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2300 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3051,(R (R Z7660 u24 24) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z908,(R Z4539 u96 96),Z908,Z908⟩,⟨Z1752,Z5619,Z1752,Z1752⟩,⟨(R u49 Z2532 49),(R Z7017 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z7789,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R (R Z4815 u72 72) u96 96),Z1145,Z1145⟩,⟨Z1966,(R Z5781 u112 112),Z1966,Z1966⟩,⟨Z2783,(R Z7271 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z268 u14 14),(R Z3994 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1354,Z5419,Z1354,Z1354⟩,⟨Z2162,(R Z6268 u108 108),Z2162,Z2162⟩,⟨(R u113 Z2939 113),Z7559,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4418,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1505 29),(R Z5527 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z6818 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7680 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z971 84),Z4583,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1812 u103 103),(R Z5646 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z7062,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3375,(R Z7825 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1179,(R Z4836 u72 72),Z1179,Z1179⟩,⟨(R (R u39 Z1999 39) u47 47),Z5816,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2822,(R Z7334 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u39 Z310 39),(R Z4022 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1382,Z5442,Z1382,Z1382⟩,⟨Z2204,(R Z6472 u24 24),Z2204,Z2204⟩,⟨Z2991,Z7597,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4470 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5554 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6849 u108 108),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3198,(R Z7712 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z1028 84),Z4619,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R u60 Z2645 60),(R (R Z7111 u24 24) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1228 84),(R (R Z4855 u72 72) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2044,(R Z5865 u112 112),Z2044,Z2044⟩,⟨Z2867,(R Z7370 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4044 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),(R Z5463 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2239 u108 108),(R Z6544 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3009 60),(R Z7637 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4518 u96 96),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5586,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6914,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1050 29),Z4688,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1863,(R Z5708 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z7137,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z4801 u72 72),Z1125,Z1125⟩,⟨Z1937,(R Z5742 u96 96),Z1937,Z1937⟩,⟨Z2771,Z7219,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R Z4888 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z6148,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2887,Z7523,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z492 78),Z4368,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1488 93),(R Z5502 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3060 60),(R Z7665 u24 24),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4548 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1759,Z5624,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3335,(R Z7800 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z4820 u72 72),Z1160,Z1160⟩,⟨Z1972,Z5798,Z1972,Z1972⟩,⟨(R u39 Z2795 39),(R Z7308 u24 24),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u78 Z281 78),(R Z3999 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1358,(R Z5426 u112 112),Z1358,Z1358⟩,⟨Z2180,Z6412,Z2180,Z2180⟩,⟨(R u60 Z2949 60),(R Z7570 u24 24),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4428 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5533 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2337 45),(R Z6826 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7686 u24 24) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z988,Z4594,Z988,Z988⟩,⟨Z1818,(R Z5653 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z7094 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R Z7830 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R Z4840 u72 72),Z1184,Z1184⟩,⟨(R u39 Z2032 39),(R Z5845 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2835,(R Z7340 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4027 u72 72),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨(R Z2212 u47 47),Z6496,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2995 u124 124),(R Z7604 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4486,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6857,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3208,Z7720,Z3208,Z3208⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4655 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1834,Z5676,Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R (R Z7117 u24 24) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4861 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2048,(R Z5984 u24 24),Z2048,Z2048⟩,⟨Z2871,(R (R Z7382 u64 64) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1442 76),Z5472,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2244,(R Z6576 u108 108),Z2244,Z2244⟩,⟨Z3037,(R (R Z7642 u24 24) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4526 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6974 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3292,(R Z7748 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4695 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R Z5715 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2738,(R Z7145 u108 108),Z2738,Z2738⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32156 ok32156)
