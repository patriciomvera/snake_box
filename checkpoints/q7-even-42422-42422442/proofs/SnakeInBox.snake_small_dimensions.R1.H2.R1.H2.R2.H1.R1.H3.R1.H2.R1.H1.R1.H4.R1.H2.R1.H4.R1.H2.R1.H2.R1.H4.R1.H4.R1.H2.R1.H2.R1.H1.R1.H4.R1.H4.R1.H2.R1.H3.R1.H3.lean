import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s25035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277704) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 810743601713020968) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57730333745223) (lf 101164197019656) (lf 57730333745223) (lf 57730333745223)) (lf 1639370194458083372)) (node (node (lf 13356032135) (lf 6346382602065745772560) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 819754093060210740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206733) (lf 7969669057857863204878) (lf 15101206733) (lf 15101206733)) (lf 3195139)) (node (node (lf 2080514063) (lf 783713206781853720) (lf 2080514063) (lf 2080514063)) (node (lf 1466419) (lf 10403037198) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 7674728322658879438870) (lf 53332287348761) (lf 53332287348761)) (lf 3342701)) (node (node (lf 117108525670533) (lf 819750800162471964) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416524441) (lf 1130511269750145062) (lf 12416524441) (lf 12416524441)) (node (lf 123709890961617) (lf 1153022670682914852) (lf 123709890961617) (lf 123709890961617)) (lf 810737553593761820))) (node (node (node (lf 1597575) (lf 1008905283517022260) (lf 1597575) (lf 1597575)) (node (lf 990895282651873420) (lf 1008898681950765096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15772262603) (lf 6789149491433807593480) (lf 15772262603) (lf 15772262603)) (lf 958579)) (node (node (lf 6198790635083801870468) (lf 8264852992934283558928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 7822338321638029361206) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933972369429) (lf 7969885230639977381902) (lf 48933972369429) (lf 48933972369429)) (lf 3326229)) (node (node (lf 1187857) (lf 774702703623634968) (lf 1187857) (lf 1187857)) (node (lf 522448346657734692) (lf 1130494775867523092) (lf 522448346657734692) (lf 522448346657734692)) (node (lf 123709622493337) (lf 101166210285606) (lf 123709622493337) (lf 123709622493337)) (lf 734172510832263184)) (node (node (lf 100615582834835) (lf 963856087936204828) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 1130517868833275972) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1153049059096592422) (lf 1876163) (lf 1876163)) (lf 819744752982736926))) (node (node (node (lf 4630683653) (lf 117653516124227) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7527091331768779194412) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 8707745983091911983112) (lf 114912724082829) (lf 114912724082829)) (lf 134705544077493)) (node (node (lf 24740152582149) (lf 819750799357165584) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745468587) (lf 1130481580922486792) (lf 11745468587) (lf 11745468587)) (node (lf 121510330671253) (lf 134150351650836) (lf 121510330671253) (lf 121510330671253)) (lf 3277113)) (node (node (lf 14026940553) (lf 819738699897421848) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424645268) (lf 1130531059885998102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 118760409858116) (lf 1728715) (lf 1728715)) (lf 954842291477438480)) (node (node (lf 7896026205551489900690) (lf 7527046288075924013086) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630403) (lf 1130533262801600592) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1153035866970128452) (lf 7315693637) (lf 7315693637)) (lf 95668787241000))) (node (node (node (lf 2617319431) (lf 1008923970718318627) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 1008905284255219764) (lf 1368103) (lf 1368103)) (node (lf 663567) (lf 81373255860236) (lf 663567) (lf 663567)) (lf 140753864818904)) (node (node (lf 95117487743109) (lf 954842291477479440) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218149) (lf 140754333794312) (lf 15906218149) (lf 15906218149)) (node (lf 396364601467912214) (lf 8560262109091584475156) (lf 396364601467912214) (lf 396364601467912214)) (lf 3162467)) (node (node (lf 29139004465157) (lf 7822131141761518780444) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825655849) (lf 14496235547) (lf 3825655849) (lf 3825655849)) (node (lf 15101305037) (lf 127557845188696) (lf 15101305037) (lf 15101305037)) (lf 89620398800920)) (node (node (lf 396347555212083220) (lf 7527091324072197799966) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 5839069255) (lf 8559928836122088685576) (lf 5839069255) (lf 5839069255)) (node (lf 127558852591782) (lf 1153049062452035672) (lf 127558852591782) (lf 127558852591782)) (lf 810742501865848876)))) (node (node (node (node (lf 548875) (lf 116559910174787) (lf 548875) (lf 548875)) (node (lf 1286299) (lf 1008901985317683240) (lf 1286299) (lf 1286299)) (node (lf 57729796874309) (lf 118756383326216) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676)) (node (node (lf 40133852274697) (lf 7526974222785304559632) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 954862082686779444) (lf 57727112241189) (lf 57727112241189)) (node (lf 123159329734800) (lf 107761669537806) (lf 123159329734800) (lf 123159329734800)) (lf 3285391)) (node (node (lf 96216999387275) (lf 7526983234382605828120) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 1130504671069667342) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 8560226081394077073430) (lf 48933972287513) (lf 48933972287513)) (lf 3228021)) (node (node (lf 7822122132367603810436) (lf 963865988238589980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 1130531060959739942) (lf 1564861) (lf 1564861)) (node (lf 9445746397716005191888) (lf 8560262117887677497380) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 918820090991370268))) (node (node (node (lf 1335443) (lf 963870386754863158) (lf 1335443) (lf 1335443)) (node (lf 2080587790) (lf 8265105207707556298792) (lf 2080587790) (lf 2080587790)) (node (lf 59928551710733) (lf 8707610875103090622472) (lf 59928551710733) (lf 59928551710733)) (lf 1126034063570387122)) (node (node (lf 756688309946753158) (lf 756683907067609104) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447402121) (lf 954875276826345544) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 8560262105793049591822) (lf 64327135043605) (lf 64327135043605)) (lf 3195173)) (node (node (lf 44531361882121) (lf 8264916047727113371672) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 1130517865612050452) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 118758396592166) (lf 761931) (lf 761931)) (lf 756694357259911184)) (node (node (lf 118208171548823) (lf 8265060165114212745244) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 1130537660042870852) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 1153029269094957112) (lf 1892547) (lf 1892547)) (lf 918823944785068062))) (node (node (node (lf 11074084997) (lf 123158389325896) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 963864884029227052) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 8560181037701221892104) (lf 114912724033677) (lf 114912724033677)) (lf 712759)) (node (node (lf 42334217707533) (lf 963865987433283600) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 16845438984) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 7969732111551181389844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227973)) (node (node (lf 10134659219) (lf 954846689523990552) (lf 10134659219) (lf 10134659219)) (node (lf 3825655831) (lf 11007123492) (lf 3825655831) (lf 3825655831)) (node (lf 1810525) (lf 17181474884) (lf 1810525) (lf 1810525)) (lf 1008885487811190800)) (node (node (lf 1253401) (lf 810743601041932318) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1130537661385048152) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 7969930297422576746566) (lf 6778560549) (lf 6778560549)) (lf 92369916067880))) (node (node (node (lf 2617434119) (lf 5829855753602429288464) (lf 2617434119) (lf 2617434119)) (node (lf 10846928731713944436742) (lf 963870387493060662) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (lf 140753059381432)) (node (node (lf 95118293049477) (lf 7896125277042280857616) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1130494775330652172) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 107762206408726) (lf 119311441649815) (lf 119311441649815)) (lf 3309923)) (node (node (lf 99516071190675) (lf 7822176177757792567324) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 16846225512) (lf 3825639449) (lf 3825639449)) (node (lf 14832738461) (lf 17181769832) (lf 14832738461) (lf 14832738461)) (lf 918817891968114712)) (node (node (lf 119307280507029) (lf 954849988058873886) (lf 119307280507029) (lf 119307280507029)) (node (lf 126458200121538) (lf 7231790284410349322248) (lf 126458200121538) (lf 126458200121538)) (lf 1621353596925313064) (lf 107213927022636)))) (node (node (node (node (lf 1106053) (lf 123158389964896) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 7896017203845363302440) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 17180983304) (lf 57729259970569) (lf 57729259970569)) (lf 17248919761)) (node (node (lf 79791760605864921497911300) (lf 6346391609265000529936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 7896125296833490157620) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 127552879132686) (lf 14430150867) (lf 14430150867)) (lf 3178761)) (node (node (lf 96217938911371) (lf 6641584554839210524696) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 1130531059349127182) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 107763145932836) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211639)) (node (node (lf 1237015) (lf 7822230220953321111580) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1130512370469748792) (lf 2056381) (lf 2056381)) (node (lf 1153045214564909264) (lf 8560118003799113007142) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 1008895937198424092))) (node (node (node (lf 872488965) (lf 1008913531129298998) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 918829993038544940) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59929625468997) (lf 7674674271766769500168) (lf 59929625468997) (lf 59929625468997)) (lf 7852564533)) (node (node (lf 9597722763) (lf 783720902826491920) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 1008922871206674504) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307530389) (lf 7674521155976508391444) (lf 119311307530389) (lf 119311307530389)) (lf 3162407)) (node (node (lf 43981606060040) (lf 918829991696367640) (lf 43981606060040) (lf 43981606060040)) (node (lf 103915996881045) (lf 1130537656821645332) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643)) (lf 819744752043212816)) (node (node (lf 100615985488019) (lf 6715371534432717832222) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 1130522267014070342) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 8707908139066776682552) (lf 1990851) (lf 1990851)) (lf 954849988058832926))) (node (node (node (lf 13221601413) (lf 963882476215304259) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 8265060173910305767468) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117504253868195217548) (lf 8707800026287440527368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248985273)) (node (node (lf 81000834017446539126980612) (lf 7527082309176361648144) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1130511267736879112) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 7674674278363839266836) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 1220629) (lf 8265060162915189489688) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 16845832248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 129755660517446) (lf 6510321693) (lf 6510321693)) (lf 734173610880778264)) (node (node (lf 31337759301641) (lf 954858789118050334) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377247941) (lf 1130537662727225452) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8707836089169320017990) (lf 15906676933) (lf 15906676933)) (lf 954855490918711336))) (node (node (node (lf 10134560903) (lf 6715299469142098378768) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 117659421818952) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223433) (lf 17181016076) (lf 6510223433) (lf 6510223433)) (lf 7852630109)) (node (node (lf 6346382602072256233604) (lf 8265105194513416765456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433773) (lf 1130517865075179532) (lf 1433773) (lf 1433773)) (node (lf 972895731106496662) (lf 134150485868566) (lf 972895731106496662) (lf 972895731106496662)) (lf 3228009)) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974313) (lf 2097403) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 6789149506826970382372) (lf 1843297) (lf 1843297)) (lf 963853888912908312)) (node (node (lf 101715094446217) (lf 7896125284738862252062) (lf 101715094446217) (lf 101715094446217)) (node (lf 1035945575395639430) (lf 6051207670890045292552) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15638257833) (lf 963864884029186092)))) (node (node (node (node (lf 1597573) (lf 918833290969448500) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 8264961092519480180776) (lf 103914386137229) (lf 103914386137229)) (node (lf 57730333745161) (lf 7969732104954111623176) (lf 57730333745161) (lf 57730333745161)) (lf 2105577)) (node (node (lf 84122371432583) (lf 711647910793822224) (lf 84122371432583) (lf 84122371432583)) (node (lf 252224121671548936) (lf 918834384642572342) (lf 252224121671548936) (lf 252224121671548936)) (node (lf 14430134419) (lf 1153011674090078222) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 783705509597364358) (lf 7822176175558769311768) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 9932333076) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272279) (lf 127554355527716) (lf 15101272279) (lf 15101272279)) (lf 3187075)) (node (node (lf 47832447000599) (lf 7822239228152575868956) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 1130533261190987832) (lf 2056383) (lf 2056383)) (node (lf 1594336946963365922) (lf 8707800042780114944038) (lf 1594336946963365922) (lf 1594336946963365922)) (lf 774708756708950046))) (node (node (node (lf 1409392645) (lf 116559171977288) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 810742495758942252) (lf 319523) (lf 319523)) (node (lf 3984911095072614334476) (lf 7305793433487435923464) (lf 3984911095072614334476) (lf 3984911095072614334476)) (lf 16443662517)) (node (node (lf 1155085) (lf 7822194185559232315408) (lf 1155085) (lf 1155085)) (node (lf 8560118005452542083208) (lf 8265105227498765598796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134704738771141) (lf 108861583835156) (lf 134704738771141) (lf 134704738771141)) (lf 3244331)) (node (node (lf 114908697059465) (lf 6715425574329711493144) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 1130504671606538262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 129754720993336) (lf 1827027) (lf 1827027)) (lf 107212047974416)) (node (node (lf 118208171532423) (lf 783720903766016030) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 140750776483867) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 8560181070686570725444) (lf 7852597349) (lf 7852597349)) (lf 1008893184392585246))) (node (node (node (lf 7231862348606289805445) (lf 963886874261880899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 98967724032052) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8707854109071898083468) (lf 8707908112678497615880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17248887001)) (node (node (lf 95118293049483) (lf 7527091316375616405520) (lf 95118293049483) (lf 95118293049483)) (node (lf 59376648142860) (lf 1130531058946473992) (lf 59376648142860) (lf 59376648142860)) (node (lf 5973401623) (lf 7674728321559367811092) (lf 5973401623) (lf 5973401623)) (lf 3342675)) (node (node (lf 29139004465171) (lf 6346391615862070296604) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096552431766) (lf 13288824902) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 761933) (lf 127557308317776) (lf 761933) (lf 761933)) (lf 774702703288090648)) (node (node (lf 48932092846101) (lf 7527082316872943042590) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026932878448541828) (lf 78074452492296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 8707836094666878156880) (lf 15369543845) (lf 15369543845)) (lf 1008898681950724136))) (node (node (node (lf 11208351879) (lf 7895891089861657165840) (lf 11208351879) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 1008918478394753100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388905489) (lf 7969930265536739541004) (lf 44535388905489) (lf 44535388905489)) (lf 7785513052)) (node (node (lf 7527046286980976582788) (lf 7526974227183351070744) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417385) (lf 1130533258238197772) (lf 1417385) (lf 1417385)) (node (lf 53332287348821) (lf 7969732112650693017622) (lf 53332287348821) (lf 53332287348821)) (lf 3178861)) (node (node (lf 99516071190661) (lf 7822194192156302082076) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639145) (lf 1130512369127571492) (lf 12416639145) (lf 12416639145)) (node (lf 6510280784) (lf 1153012775078117412) (lf 6510280784) (lf 6510280784)) (lf 734173611149213724)) (node (node (lf 972861642219094152) (lf 8265105202209998159902) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 40136939708425) (lf 7969669054559328321544) (lf 40136939708425) (lf 40136939708425)) (lf 1126029664986939562) (lf 1008913530458210348))))) (node (node (node (node (node (lf 286725) (lf 13087653960) (lf 286725) (lf 286725)) (node (lf 237595) (lf 95668786495528) (lf 237595) (lf 237595)) (node (lf 48933166964745) (lf 107761266884616) (lf 48933166964745) (lf 48933166964745)) (lf 15906726093)) (node (node (lf 1122313) (lf 783712106733338640) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 7527091336166825705524) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 90169483231246) (lf 123709085556881) (lf 123709085556881)) (lf 3219847)) (node (node (lf 2080497675) (lf 6641539518842936737816) (lf 2080497675) (lf 2080497675)) (node (lf 3691421747) (lf 16845488142) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 8560172038198548529174) (lf 48934106505241) (lf 48934106505241)) (lf 3285391)) (node (node (lf 117110136348821) (lf 95667981189148) (lf 117110136348821) (lf 117110136348821)) (node (lf 833265998702641304) (lf 1130512369261789222) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345474265) (lf 7305793448880598712356) (lf 141302345474265) (lf 141302345474265)) (lf 89620667236380))) (node (node (node (lf 1204363) (lf 1008905279020490804) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 8265060171711282511912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758980235) (lf 7674593206973476683784) (lf 13758980235) (lf 13758980235)) (lf 942163)) (node (node (lf 684626317392527492) (lf 783718703803203600) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416524455) (lf 7896125297933001785398) (lf 12416524455) (lf 12416524455)) (node (lf 64327403610181) (lf 8560181040999756775438) (lf 64327403610181) (lf 64327403610181)) (lf 3277079)) (node (node (lf 9346855575561) (lf 7527046284777389129752) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1130504671472320532) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368537) (lf 107763280150566) (lf 14564368537) (lf 14564368537)) (lf 734173610343907344)) (node (node (lf 118207768879251) (lf 1008892084880998428) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 1130522266879852612) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1153051258119880742) (lf 1876131) (lf 1876131)) (lf 89620801454110))) (node (node (node (lf 4630814725) (lf 117660831105096) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 8264961094718503436332) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 1153029265873731592) (lf 112713566560397) (lf 112713566560397)) (lf 1103514964915290292)) (node (node (lf 42332338626565) (lf 95667175882768) (lf 42332338626565) (lf 42332338626565)) (node (lf 11611234443) (lf 1130484879457419272) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 17181081620) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 936828446616682632) (lf 7822239225953552613400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 1130533258909286422) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 127556503011396) (lf 2056403) (lf 2056403)) (lf 963859940119330832)) (node (node (lf 7896026202252887867526) (lf 7822194193255813709854) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 1130537660848177232) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 8560262135479863541828) (lf 7315693605) (lf 7315693605)) (lf 810740302842593320))) (node (node (node (lf 4764803079) (lf 1008923970718318659) (lf 4764803079) (lf 4764803079)) (node (lf 30239321546759) (lf 100067235659830) (lf 30239321546759) (lf 30239321546759)) (node (lf 614415) (lf 90169349013516) (lf 614415) (lf 614415)) (lf 140753864818872)) (node (node (lf 112709673787525) (lf 963849490866438160) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 1130481581190922252) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748167) (lf 9002983966861419020308) (lf 119311441748167) (lf 119311441748167)) (lf 3195235)) (node (node (lf 46732801187861) (lf 8264852999531353325596) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 14496784472) (lf 3825655833) (lf 3825655833)) (node (lf 15101304989) (lf 17181638744) (lf 15101304989) (lf 15101304989)) (lf 83567716098072)) (node (node (lf 396347555212083208) (lf 7822239229252087496734) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 5839052807) (lf 8707502788712033533960) (lf 5839052807) (lf 5839052807)) (lf 1908841) (lf 810742495423397932)))) (node (node (node (node (lf 286739) (lf 123156980039715) (lf 286739) (lf 286739)) (node (lf 1302683) (lf 6715425583125804515368) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 127552476479496) (lf 44535120437257) (lf 44535120437257)) (lf 17248919785)) (node (node (lf 40134926016521) (lf 7822122127965194256400) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 963869282075738164) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 87420906365063) (lf 7822131139562495524888) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 1130511268139532302) (lf 16308936883) (lf 16308936883)) (node (lf 53332287234073) (lf 8560262110191096102934) (lf 53332287234073) (lf 53332287234073)) (lf 3277173)) (node (node (lf 7822230220957885309074) (lf 1008901984512376860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 1130533259983028262) (lf 1548467) (lf 1548467)) (node (lf 1013431976714764496) (lf 8707908128071660404772) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 954852741669879836))) (node (node (node (lf 1597587) (lf 1008906378532012067) (lf 1597587) (lf 1597587)) (node (lf 105014031999119) (lf 810743601981456428) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928820162629) (lf 1153012773199069192) (lf 59928820162629) (lf 59928820162629)) (lf 2007157)) (node (node (lf 756688309946753156) (lf 7527028265980833103888) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416524453) (lf 963882476215304264) (lf 12416524453) (lf 12416524453)) (node (lf 4280059004650550607940) (lf 8707908115977032499214) (lf 4280059004650550607940) (lf 4280059004650550607940)) (lf 3260709)) (node (node (lf 9346788458504) (lf 810743600639279128) (lf 9346788458504) (lf 9346788458504)) (node (lf 134702859493557) (lf 1130522263658627092) (lf 134702859493557) (lf 134702859493557)) (node (lf 761883) (lf 127554489745446) (lf 761883) (lf 761883)) (lf 774708755769425936)) (node (node (lf 100615582834823) (lf 7896161312436369653788) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992669) (lf 140750642249755) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 8560181064089500958776) (lf 1892515) (lf 1892515)) (lf 918821190502998046))) (node (node (node (lf 13221568645) (lf 954875282128011340) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 1008900880974020652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306960629957) (lf 1153030365385375752) (lf 130306960629957) (lf 130306960629957)) (lf 205616325509174)) (node (node (lf 24740957888517) (lf 1008901983707070480) (lf 24740957888517) (lf 24740957888517)) (node (lf 1417261) (lf 1130493675550572552) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 8560027921910960783380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260741)) (node (node (lf 14161191059) (lf 963853888912949272) (lf 14161191059) (lf 14161191059)) (node (lf 3691405335) (lf 16845668388) (lf 3691405335) (lf 3691405335)) (node (lf 6510321749) (lf 114362497499206) (lf 6510321749) (lf 6510321749)) (lf 1008913528579162128)) (node (node (lf 13745439023113) (lf 819750800296689694) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1130533264412213352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 8560226107782356140102) (lf 15638241477) (lf 15638241477)) (lf 92363809120296))) (node (node (node (lf 4764917767) (lf 6346364587667236257808) (lf 4764917767) (lf 4764917767)) (node (lf 1324087979878400006) (lf 1008906383766847542) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 5436448841) (lf 114358605185036) (lf 5436448841) (lf 5436448841)) (lf 1153055660596461752)) (node (node (lf 112710479093893) (lf 8265060158517142978576) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452175) (lf 1130504670935449612) (lf 11745452175) (lf 11745452175)) (node (lf 999917878962176198) (lf 108861718052886) (lf 999917878962176198) (lf 999917878962176198)) (lf 3342691)) (node (node (lf 117108257235091) (lf 7895963154052764991516) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638497305) (lf 16846258284) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101321431) (lf 134156257230956) (lf 15101321431) (lf 15101321431)) (lf 954852741401444376)) (node (node (lf 101715094462601) (lf 963857187447832606) (lf 101715094462601) (lf 101715094462601)) (node (lf 117661100425350) (lf 7305577260705321746440) (lf 117661100425350) (lf 117661100425350)) (lf 1621353596925313064) (lf 918841537910636588)))) (node (node (node (node (lf 1138821) (lf 819754099167117364) (lf 1138821) (lf 1138821)) (node (lf 50579481247764) (lf 8264952085320225423400) (lf 50579481247764) (lf 50579481247764)) (node (lf 57730333810761) (lf 6125057697579801018376) (lf 57730333810761) (lf 57730333810761)) (lf 2105581)) (node (node (lf 79791760605869319544422404) (lf 783713206244982800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 8265060178308352278580) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309199059) (lf 129751902421006) (lf 16309199059) (lf 16309199059)) (lf 3211529)) (node (node (lf 96217938911367) (lf 6715371531134182948888) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 1130533258372415502) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509781) (lf 108862657576996) (lf 123709622509781) (lf 123709622509781)) (lf 3252619)) (node (node (lf 30238247673875) (lf 8264952078723155656732) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564851) (lf 1130517868027969592) (lf 1564851) (lf 1564851)) (node (lf 1153045214430691536) (lf 1153022670817132582) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 1008892084880957468))) (node (node (node (lf 1409359877) (lf 112155286896675) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 954858790057574444) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 59928551661581) (lf 8560117987306438590472) (lf 59928551661581) (lf 59928551661581)) (lf 7852433461)) (node (node (lf 13624254603) (lf 6715389541134645952528) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 1008923970718318664) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319301) (lf 91269397528596) (lf 134704470319301) (lf 134704470319301)) (lf 3260711)) (node (node (lf 79724190736521) (lf 954858788715397144) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 10403102742) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635)) (lf 79169669324816)) (node (node (lf 118208171532435) (lf 756691603649003550) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015575691422) (lf 1130531063107223622) (lf 105015575691422) (lf 105015575691422)) (node (lf 1990819) (lf 1153049060304551992) (lf 1990819) (lf 1990819)) (lf 963859941058854942))) (node (node (node (lf 11074183301) (lf 1008918477656555596) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8265096202707324796972) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 1153035862943596552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443580633)) (node (node (lf 86321394720907) (lf 7822230214356251344912) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 1130512367248523272) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401683) (lf 7969822183543728963604) (lf 5973401683) (lf 5973401683)) (lf 3260743)) (node (node (lf 15944596496403) (lf 7896161310237346398232) (lf 15944596496403) (lf 15944596496403)) (node (lf 855785096552530086) (lf 13153894427) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6241820749) (lf 134153707094086) (lf 6241820749) (lf 6241820749)) (lf 711652308504789016)) (node (node (lf 48929945346057) (lf 963865988372807710) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 140754334613612) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1153040265150922822) (lf 15906676901) (lf 15906676901)) (lf 963862690173468712))) (node (node (node (lf 11208302727) (lf 684626313029550096) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 123156980039752) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416017) (lf 7969876222341210996748) (lf 5436416017) (lf 5436416017)) (lf 950380)) (node (node (lf 7526974222789667537028) (lf 6346382606463792283672) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745435793) (lf 972862741059141644) (lf 11745435793) (lf 11745435793)) (node (lf 999917878962077846) (lf 17181098006) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260777)) (node (node (lf 86321931657349) (lf 6715389547731715719196) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 1130494776941264932) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332488683600) (lf 7969741127546529169444) (lf 53332488683600) (lf 53332488683600)) (lf 1008895936929988632)) (node (node (lf 119307280490633) (lf 8265060166213724373022) (lf 119307280490633) (lf 119307280490633)) (node (lf 44535120453701) (lf 7231799291609604079624) (lf 44535120453701) (lf 44535120453701)) (lf 1908965) (lf 1008900880973791267)))) (node (node (node (node (lf 1138823) (lf 918833285130903604) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 918826688061177896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3246987285079943315464) (lf 8560027915313891016712) (lf 3246987285079943315464) (lf 3246987285079943315464)) (lf 1908945)) (node (node (lf 92919001325703) (lf 7526983229984559317008) (lf 92919001325703) (lf 92919001325703)) (node (lf 468405150323884040) (lf 954863182198407222) (lf 468405150323884040) (lf 468405150323884040)) (node (lf 8929188018558074372242) (lf 7305793436785970806798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3244301)) (node (node (lf 783713206245908618) (lf 7895963151853741735960) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864341) (lf 10403086356) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509721) (lf 129753378816036) (lf 123709622509721) (lf 123709622509721)) (lf 3219847)) (node (node (lf 47832447049751) (lf 8264961085922410414108) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 1130537659237564472) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1153035864956862502) (lf 1892581) (lf 1892581)) (lf 774706001822973982))) (node (node (node (lf 2483134469) (lf 116553870278723) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 7527082324569524437036) (lf 352291) (lf 352291)) (node (lf 3984911093423145517068) (lf 7674728314962298044424) (lf 3984911093423145517068) (lf 3984911093423145517068)) (lf 16443547861)) (node (node (lf 15944059559947) (lf 7895981161854204739600) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 8265105231896812109908) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 118757188632596) (lf 119311307415701) (lf 119311307415701)) (lf 3326251)) (node (node (lf 9731940489) (lf 810731500642664472) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 1130511268676403222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 17181376568) (lf 1827019) (lf 1827019)) (lf 918813493921341456)) (node (node (lf 118209782210711) (lf 6641602572536254922782) (lf 118209782210711) (lf 118209782210711)) (node (lf 614467) (lf 140754334302278) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1153030369411907652) (lf 7047258181) (lf 7047258181)) (lf 1008913529518686238))) (node (node (node (lf 1105927) (lf 963886881576763476) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 918833291707646004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663627) (lf 1153049057083326472) (lf 663627) (lf 663627)) (lf 17248886969)) (node (node (lf 112710479093899) (lf 7822239221555506102288) (lf 112710479093899) (lf 112710479093899)) (node (lf 59376648093708) (lf 1130533257969762312) (lf 59376648093708) (lf 59376648093708)) (node (lf 5839151175) (lf 7969876226739257507860) (lf 5839151175) (lf 5839151175)) (lf 3211609)) (node (node (lf 29139004497941) (lf 783713207050289180) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 16845946950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241755165) (lf 129756331606096) (lf 6241755165) (lf 6241755165)) (lf 810737553325326360)) (node (node (lf 48932092846089) (lf 7822230222052832739358) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026937276495052932) (lf 7231763262812585050120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 1153040265822011472) (lf 15638257863) (lf 15638257863)) (lf 1008913530189774888))) (node (node (node (lf 13355835527) (lf 8264825971336519286800) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 963886880167477332) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750395921) (lf 1153035863212032012) (lf 53331750395921) (lf 53331750395921)) (lf 2105569)) (node (node (lf 1171471) (lf 7895909108658213191704) (lf 1171471) (lf 1171471)) (node (lf 1417361) (lf 1130537656284774412) (lf 1417361) (lf 1417361)) (node (lf 48934106603593) (lf 8560027923010472411158) (lf 48934106603593) (lf 48934106603593)) (lf 3195245)) (node (node (lf 117108257235077) (lf 7895981168451274506268) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 1130522264732368932) (lf 12416639129) (lf 12416639129)) (node (lf 123710025179345) (lf 7305739405685070168100) (lf 123710025179345) (lf 123710025179345)) (lf 711654507528044572)) (node (node (lf 972878684850667668) (lf 6641602578033813061672) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 48933703852103) (lf 8559964864919107715080) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 98967723868195))))) (node (node (node (node (node (lf 548869) (lf 112161864310860) (lf 548869) (lf 548869)) (node (lf 253979) (lf 918829992770109480) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (lf 15906676941)) (node (node (lf 13745036271623) (lf 6641530507245635469328) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174565) (lf 8264961099116549947444) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432081) (lf 91268994875406) (lf 14027432081) (lf 14027432081)) (lf 3227907)) (node (node (lf 2080497671) (lf 6715326495137909162008) (lf 2080497671) (lf 2080497671)) (node (lf 3557187603) (lf 1130493675953225742) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 7969885235038023893014) (lf 53332287332425) (lf 53332287332425)) (lf 3178869)) (node (node (lf 117110136283269) (lf 918829991964803100) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1130517866820010022) (lf 417835) (lf 417835)) (node (lf 141302345474257) (lf 7969876235535350530084) (lf 141302345474257) (lf 141302345474257)) (lf 85766739353628))) (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 7896161319033439420456) (lf 1302559) (lf 1302559)) (node (lf 1053954476615417994) (lf 7969741112153366380552) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 942131)) (node (node (lf 756683911430455428) (lf 6641584550441164013584) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766217) (lf 8265060179407863906358) (lf 11342766217) (lf 11342766217)) (node (lf 48933972254741) (lf 1153030365788028942) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 44531361898509) (lf 7822194189957278826520) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 1130511268542185492) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 108862791794726) (lf 15101272217) (lf 15101272217)) (lf 711647910458277904)) (node (node (lf 87421443301511) (lf 7822338307344378200092) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1130531062973005892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 7674728341350577111096) (lf 1925351) (lf 1925351)) (lf 86866250981406))) (node (node (node (lf 9463472261) (lf 123151745351715) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 918828887084433452) (lf 1466531) (lf 1466531)) (node (lf 121510062301381) (lf 7674737322161552801800) (lf 121510062301381) (lf 121510062301381)) (lf 942167)) (node (node (lf 24740957921293) (lf 918829991159496720) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 1130485978969063432) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834406084) (lf 6789140490831622602772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178821)) (node (node (lf 1204243) (lf 8264961083723387158552) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1130537656955863062) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 129755526299716) (lf 2056395) (lf 2056395)) (lf 963849490866397200)) (node (node (lf 7896026205551489900678) (lf 7895981169550786134046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1728707) (lf 1130531064315183192) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1153040265016705092) (lf 7852564549) (lf 7852564549)) (lf 819747502097350696))) (node (node (node (lf 1543626759) (lf 1008923977362178134) (lf 1543626759) (lf 1543626759)) (node (lf 1324087979945549858) (lf 918834391219273782) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 581647) (lf 91268860657676) (lf 581647) (lf 581647)) (lf 140753864687800)) (node (node (lf 95118293082253) (lf 1008885487811231760) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 1130484879725854732) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748119) (lf 90170020102166) (lf 119311441748119) (lf 119311441748119)) (lf 3228003)) (node (node (lf 83418980840614172431630340) (lf 6641584557038233780252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 16846094424) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832804045) (lf 129757942218856) (lf 14832804045) (lf 14832804045)) (lf 107212584845336)) (node (node (lf 396347555212066824) (lf 8264961087021922041886) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 12027664485213765386246) (lf 1152999579059339272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 197919140249672) (lf 94568939323436)))) (node (node (node (node (lf 548883) (lf 123156980588640) (lf 548883) (lf 548883)) (node (lf 1269907) (lf 810740296735686696) (lf 1269907) (lf 1269907)) (node (lf 57730333745221) (lf 129751499767816) (lf 57730333745221) (lf 57730333745221)) (lf 15906709713)) (node (node (lf 40134926082057) (lf 7895909104260166680592) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 1008905279020531764) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839167571) (lf 114358739402766) (lf 5839167571) (lf 5839167571)) (lf 3326211)) (node (node (lf 96216999387271) (lf 7895918115857467949080) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 91270471270436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3342709)) (node (node (lf 7822230218758660702340) (lf 810733699665920028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 1130537658029604902) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 1153049058962374692) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 954848888547205148))) (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 819750801236213804) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535388872717) (lf 7231952413996934955016) (lf 44535388872717) (lf 44535388872717)) (lf 7852679253)) (node (node (lf 1006739467) (lf 7822176171160722800656) (lf 1006739467) (lf 1006739467)) (node (lf 11342749833) (lf 1008918473160097864) (lf 11342749833) (lf 11342749833)) (node (lf 3394597273064513765396) (lf 1153051256509267982) (lf 3394597273064513765396) (lf 3394597273064513765396)) (lf 3309861)) (node (node (lf 43981606076428) (lf 819750799894036504) (lf 43981606076428) (lf 43981606076428)) (node (lf 101716973625493) (lf 1130531059751780372) (lf 101716973625493) (lf 101716973625493)) (node (lf 50583038410778) (lf 17181229094) (lf 50583038410778) (lf 50583038410778)) (lf 95668451541008)) (node (node (lf 118207768879239) (lf 8265096193911231774748) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819292335) (lf 140754334285892) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1153030368606601272) (lf 1925315) (lf 1925315)) (lf 954849988058570782))) (node (node (node (lf 10000375941) (lf 954875276826345539) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 7822338316140471222316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793800333) (lf 7969930263337716285448) (lf 121509793800333) (lf 121509793800333)) (lf 17248985321)) (node (node (lf 42334217805837) (lf 6715425569931664982032) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1130494775062216712) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 7231952420594004721684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293509)) (node (node (lf 14161207443) (lf 1008889885857742872) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 16845684774) (lf 3691307031) (lf 3691307031)) (node (lf 6510321741) (lf 118760544075846) (lf 6510321741) (lf 6510321741)) (lf 734172511369134104)) (node (node (lf 31337759301653) (lf 95668115406878) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115941660810297348) (lf 1130537662458789992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1153035867104346182) (lf 15638241445) (lf 15638241445)) (lf 918826688060915747))) (node (node (node (lf 4765048839) (lf 783709907710050320) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 112161863598152) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223437) (lf 118756651761676) (lf 6510223437) (lf 6510223437)) (lf 2056435)) (node (node (lf 112711552835717) (lf 7896161305839299887120) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419407) (lf 1130511268005314572) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 118757322850326) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178857)) (node (node (lf 99516339626131) (lf 8264898035527627112476) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 16846323828) (lf 3825541145) (lf 3825541145)) (node (lf 15101321375) (lf 17181802604) (lf 15101321375) (lf 15101321375)) (lf 954846689523949592)) (node (node (lf 119307280507017) (lf 1008893184392626206) (lf 119307280507017) (lf 119307280507017)) (node (lf 126457193447558) (lf 7674512142180183867400) (lf 126457193447558) (lf 126457193447558)) (lf 197919140020264) (lf 954857689941966892)))) (node (node (node (node (lf 1204357) (lf 98966985834548) (lf 1204357) (lf 1204357)) (node (lf 50579481247756) (lf 819747495990444072) (lf 50579481247756) (lf 50579481247756)) (node (lf 48933703852041) (lf 6789140484234552836104) (lf 48933703852041) (lf 48933703852041)) (lf 1941713)) (node (node (lf 79791760605869320014209030) (lf 6641539514444890226704) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 8265096207105371308084) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 17181032462) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 6420178585566483398790) (lf 756688305114120216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412501) (lf 1130537656418992142) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384981) (lf 114360215797796) (lf 14564384981) (lf 14564384981)) (lf 3277175)) (node (node (lf 30238650343447) (lf 819740898920677404) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1130522266074546232) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 8707755006783841157158) (lf 942181) (lf 942181)) (lf 1008913529384468508))) (node (node (node (lf 2483101701) (lf 112155286896707) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 963865989312331820) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3394561239868911419404) (lf 9002839845076273135624) (lf 3394561239868911419404) (lf 3394561239868911419404)) (lf 13724904574675183108148)) (node (node (lf 13624270987) (lf 774698305577123856) (lf 13624270987) (lf 13624270987)) (node (lf 12416524425) (lf 7896161338824648720460) (lf 12416524425) (lf 12416524425)) (node (lf 117112149942421) (lf 101165002326036) (lf 117112149942421) (lf 117112149942421)) (lf 3309863)) (node (node (lf 9731956877) (lf 963865987970154520) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 16845553686) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 118759604551736) (lf 2056413) (lf 2056413)) (lf 89619861930000)) (node (node (lf 118209782145171) (lf 7822176178857304195102) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 1130533262130511942) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 7674737355146901635140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 963857187447791646))) (node (node (node (lf 13221666949) (lf 1008918473160097859) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 8265105209906579554348) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132620) (lf 8560262102494514708488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443580601)) (node (node (lf 95117487743115) (lf 8264952072126085890064) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741830492172) (lf 1130517864806744072) (lf 24741830492172) (lf 24741830492172)) (node (lf 5973401671) (lf 8560117993903508357140) (lf 5973401671) (lf 5973401671)) (lf 3293511)) (node (node (lf 29138736029715) (lf 8265096191712208519192) (lf 29138736029715) (lf 29138736029715)) (node (lf 855785096552530070) (lf 13154607172) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 761941) (lf 17181491270) (lf 761941) (lf 761941)) (lf 756694357796782104)) (node (node (lf 31337759285257) (lf 1008901984646594590) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026937276964839618) (lf 140754334679156) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547845) (lf 1153049061244076102) (lf 16443547845) (lf 16443547845)) (lf 1008898681950502947))) (node (node (node (lf 13355786375) (lf 7526956208386795044880) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 954875282866208844) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223377) (lf 7969885229540465754124) (lf 6510223377) (lf 6510223377)) (lf 950364)) (node (node (lf 7527046280383705464964) (lf 783712107270209560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433769) (lf 1130522263121756172) (lf 1433769) (lf 1433769)) (node (lf 999917328870719638) (lf 6125057705276382412822) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309929)) (node (node (lf 99516339658901) (lf 774704902646890524) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 1130504672546062372) (lf 12416639157) (lf 12416639157)) (node (lf 6510313560) (lf 8560036937906308562980) (lf 6510313560) (lf 6510313560)) (lf 1008889885857701912)) (node (node (lf 119309428007049) (lf 7896161313535881281566) (lf 119309428007049) (lf 119309428007049)) (node (lf 48933166964805) (lf 7305586267904576503816) (lf 48933166964805) (lf 48933166964805)) (lf 15638241449) (lf 1008900885470511148)))) (node (node (node (node (lf 1204359) (lf 954862087988478004) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 954855485617012776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3837283095438648967176) (lf 8707601867903835865096) (lf 3837283095438648967176) (lf 3837283095438648967176)) (lf 2105553)) (node (node (lf 84122371432581) (lf 7822131135164449013776) (lf 84122371432581) (lf 84122371432581)) (node (lf 468405150323867656) (lf 963870381587365942) (lf 468405150323867656) (lf 468405150323867656)) (node (lf 1744981) (lf 7969876223440722624526) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 783713206245908614) (lf 8264898033328603856920) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 16845537300) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 134151425392676) (lf 14564384921) (lf 14564384921)) (lf 734170311808974864)) (node (node (lf 84023517546404981246148614) (lf 918820090991411228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 140754334187576) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 8560262118987189125158) (lf 1925349) (lf 1925349)) (lf 95668115103774))) (node (node (node (lf 4630618117) (lf 116561319460936) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 8264952087519248678956) (lf 417827) (lf 417827)) (node (lf 3984911095072614285324) (lf 7969876220142187741192) (lf 3984911095072614285324) (lf 3984911095072614285324)) (lf 16443547829)) (node (node (lf 24740152582155) (lf 8264916043329066860560) (lf 24740152582155) (lf 24740152582155)) (node (lf 3020251147) (lf 1130480481410842632) (lf 3020251147) (lf 3020251147)) (node (lf 134704738771093) (lf 127553281785876) (lf 134704738771093) (lf 134704738771093)) (lf 3178809)) (node (node (lf 114908697043081) (lf 7896017195049270280216) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 1130512368188047382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 108864805060676) (lf 2056415) (lf 2056415)) (lf 918813493921603600)) (node (node (lf 118209782145159) (lf 6715389548831227346974) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 1130522267685158992) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 7969930296323065118788) (lf 7047258149) (lf 7047258149)) (lf 774711497837576227))) (node (node (node (lf 1006706695) (lf 1008922871206674499) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 954862088726675508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436432399) (lf 1153051256106614792) (lf 5436432399) (lf 5436432399)) (lf 17248755897)) (node (node (lf 112711552835723) (lf 8264961079325340647440) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234469) (lf 1130537656016338952) (lf 11611234469) (lf 11611234469)) (node (lf 5839151127) (lf 7674737328758622568468) (lf 5839151127) (lf 5839151127)) (lf 3277145)) (node (node (lf 46731190542357) (lf 711654507863588892) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 13959913552) (lf 1515577) (lf 1515577)) (node (lf 761885) (lf 134154378182736) (lf 761885) (lf 761885)) (lf 810731500307120152)) (node (node (lf 252215324504653832) (lf 8264952079822667284510) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 8412670172895966150788) (lf 7305550239107557474312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1153049061915164752) (lf 15638257831) (lf 15638257831)) (lf 95669055676460))) (node (node (node (lf 11208417415) (lf 5829873768000938803216) (lf 11208417415) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 1008922876441264212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750363153) (lf 82472901722126) (lf 53331750363153) (lf 53331750363153)) (lf 3162371)) (node (node (lf 1140973579) (lf 8264843990133075312664) (lf 1140973579) (lf 1140973579)) (node (lf 1384593) (lf 140754333827084) (lf 1384593) (lf 1384593)) (node (lf 48934106603545) (lf 7305739397988488773654) (lf 48934106603545) (lf 48934106603545)) (lf 3244397)) (node (node (lf 117110136316053) (lf 8264916049926136627228) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 1130537657895387172) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490649) (lf 7969822192339821985828) (lf 141302345490649) (lf 141302345490649)) (lf 756694358065217564)) (node (node (lf 7969822186296669536392) (lf 774711499716657192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729796874311) (lf 90169080578056) (lf 57729796874311) (lf 57729796874311)) (lf 7315693613) (lf 98967724777524))))) (node (node (node (node (node (lf 548871) (lf 112161863598147) (lf 548871) (lf 548871)) (node (lf 221203) (lf 963865989043896360) (lf 221203) (lf 221203)) (node (lf 48933703852101) (lf 114358336749576) (lf 48933703852101) (lf 48933703852101)) (lf 15906480301)) (node (node (lf 22541666230281) (lf 702640711539064848) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 918833285130944564) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206673) (lf 101164599672846) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 87420906365067) (lf 711652308840333336) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 1130494775464869902) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 8560181045397803286550) (lf 53332287332377) (lf 53332287332377)) (lf 3195253)) (node (node (lf 6641530511650192507012) (lf 954858788983832604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3355787290) (lf 1130522264866586662) (lf 3355787290) (lf 3355787290)) (node (lf 141302345441489) (lf 7969885242734605287460) (lf 141302345441489) (lf 141302345441489)) (lf 107212853280796))) (node (node (node (lf 1597579) (lf 954863182198366262) (lf 1597579) (lf 1597579)) (node (lf 2080587798) (lf 8265096200508301541416) (lf 2080587798) (lf 2080587798)) (node (lf 1679437) (lf 8560036922513145774088) (lf 1679437) (lf 1679437)) (lf 16443662547)) (node (node (lf 756688309476966532) (lf 6715371526736136437776) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335497) (lf 8265096208204882935862) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327403610133) (lf 7969930266636251168782) (lf 64327403610133) (lf 64327403610133)) (lf 3178789)) (node (node (lf 44531361898505) (lf 7895981166252251250712) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 1130512368053829652) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008925627905638552) (lf 114360350015526) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 756683904920084496)) (node (node (lf 100615985504407) (lf 7896125283639350624284) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 1130533261996294212) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 8560172056890246201400) (lf 1990887) (lf 1990887)) (lf 107212987498526))) (node (node (node (lf 10000343173) (lf 123151745351747) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 954857684640268332) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7969885227341442498568) (lf 130306155323589) (lf 130306155323589)) (lf 942135)) (node (node (lf 42333143965709) (lf 954858788178526224) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 10402988040) (lf 11745452171) (lf 11745452171)) (node (lf 8117540287063797563540) (lf 7231862348601457147924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195205)) (node (node (lf 1543675923) (lf 918817891968155672) (lf 1543675923) (lf 1543675923)) (node (lf 3825655847) (lf 11006148635) (lf 3825655847) (lf 3825655847)) (node (lf 9224371956932425629850) (lf 134153572876356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1008885487810928656)) (node (node (lf 7896026205551422750854) (lf 8264916051025648255006) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 1130533263338471512) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1153049061109858372) (lf 7852564517) (lf 7852564517)) (lf 92363808899107))) (node (node (node (lf 2617368583) (lf 5756068777307456864272) (lf 2617368583) (lf 2617368583)) (node (lf 1324080283297005574) (lf 954863188238303286) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 43985431740430) (lf 101164465455116) (lf 43985431740430) (lf 43985431740430)) (lf 134155989614776)) (node (node (lf 112710479126669) (lf 7822338300747308433424) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 16845471756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881991) (lf 101165136543766) (lf 122610110881991) (lf 122610110881991)) (lf 3260771)) (node (node (lf 86321931657363) (lf 756690504137375772) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 15570526312) (lf 3825639465) (lf 3825639465)) (node (lf 14832803997) (lf 134155988795496) (lf 14832803997) (lf 14832803997)) (lf 918823944382414872)) (node (node (lf 84122774184073) (lf 918821190503039006) (lf 84122774184073) (lf 84122774184073)) (node (lf 127008023044231) (lf 81372987424776) (lf 127008023044231) (lf 127008023044231)) (lf 197919140249640) (lf 94562832375852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156980039747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 7822230227550390878248) (lf 1269899) (lf 1269899)) (node (lf 48933166948361) (lf 134149546344456) (lf 48933166948361) (lf 48933166948361)) (lf 1941737)) (node (node (lf 79790579942186610048679940) (lf 8264843985735028801552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 7822338320538517733428) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 118756785979406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3350935)) (node (node (lf 96217938927759) (lf 8264852997332330070040) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308953267) (lf 1130517865209397262) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565912) (lf 101166076067876) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162487)) (node (node (lf 7822230220957885309060) (lf 7527082315773431414812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548443) (lf 1130511270958104632) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 1153051257985663012) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 963856087936163868))) (node (node (node (lf 1089541) (lf 1008906378532118582) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 95669054930988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 59928820162573) (lf 7305739390291907379208) (lf 59928820162573) (lf 59928820162573)) (lf 7852679221)) (node (node (lf 2885787659) (lf 8264898028930557345808) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 963886874261880904) (lf 15637749925) (lf 15637749925)) (node (lf 119311307530437) (lf 82473304375316) (lf 119311307530437) (lf 119311307530437)) (lf 3326245)) (node (node (lf 43981606076424) (lf 95667712753688) (lf 43981606076424) (lf 43981606076424)) (node (lf 134702591025317) (lf 1130533258775068692) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 107764488110136) (lf 1827037) (lf 1827037)) (lf 810737552788455440)) (node (node (lf 118209782161559) (lf 8265105201110486532124) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 1130517868967493702) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 8560226100085774745656) (lf 1925283) (lf 1925283)) (lf 954852741804097566))) (node (node (node (lf 11074117765) (lf 963882481382768716) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 7896125292435443646508) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 8560226073697495678984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17248985305)) (node (node (lf 81000833945388945089052676) (lf 810727102596153360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 1130504670667014152) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002018649834291348) (lf 7305739396888977145876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 7896125281440327368728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 12349300792) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 127556637229126) (lf 794717) (lf 794717)) (lf 702645109250031640)) (node (node (lf 48929945346069) (lf 918829992099020830) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115943859833552900) (lf 140754334580840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 8560262136579375169606) (lf 16443613413) (lf 16443613413)) (lf 918826693899681832))) (node (node (node (lf 9597689991) (lf 6641512492847125954576) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 116559910174792) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448785) (lf 127552744914956) (lf 5436448785) (lf 5436448785)) (lf 2056427)) (node (node (lf 112711552966797) (lf 8265096187314162008080) (lf 112711552966797) (lf 112711552966797)) (node (lf 855780147877691534) (lf 1130512367516958732) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917878962176150) (lf 127553416003606) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211625)) (node (node (lf 117108525670547) (lf 783720903631798300) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511025036863824265240) (lf 2097307) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038111) (lf 17181868148) (lf 14967038111) (lf 14967038111)) (lf 963859940656201752)) (node (node (lf 119309428007063) (lf 7822338308443889827870) (lf 119309428007063) (lf 119309428007063)) (node (lf 1035945575395639430) (lf 82472499068936) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1908967) (lf 963864889196724268)))) (node (node (node (node (lf 1335429) (lf 98960878886964) (lf 1335429) (lf 1335429)) (node (lf 414347110381682700) (lf 7527091329569755938856) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 57729796874249) (lf 7305649318299359805448) (lf 57729796874249) (lf 57729796874249)) (lf 17248886993)) (node (node (lf 79791760605869320014209028) (lf 6715326490739862650896) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 8265105214304626065460) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 8707601871202370748430) (lf 16309215443) (lf 16309215443)) (lf 3326217)) (node (node (lf 711647915559436422) (lf 7527028270378879615000) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 1130485979774369812) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764505) (lf 118758262374436) (lf 119311441764505) (lf 119311441764505)) (lf 3342711)) (node (node (lf 47830836387863) (lf 7527091322972686172188) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564827) (lf 1130531062167699512) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 8560226090190170095654) (lf 942147) (lf 942147)) (lf 756694358199435294))) (node (node (node (lf 4630585349) (lf 112163272884296) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 1008901985586118700) (lf 303139) (lf 303139)) (node (lf 3984857050227617071116) (lf 1153022668803866632) (lf 3984857050227617071116) (lf 3984857050227617071116)) (lf 16443662549)) (node (node (lf 7453250302387237781643) (lf 7527046280379342618640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637749897) (lf 8265096220299510841420) (lf 15637749897) (lf 15637749897)) (node (lf 121510599237781) (lf 107762072190996) (lf 121510599237781) (lf 121510599237781)) (lf 3326247)) (node (node (lf 9731956873) (lf 1008901984243941400) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 1130494776001740822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 127555697705016) (lf 1810587) (lf 1810587)) (lf 79169669586960)) (node (node (lf 100615985488007) (lf 8264898036627138740254) (lf 100615985488007) (lf 100615985488007)) (node (lf 565315) (lf 1130537660177088582) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 7969885260326791331908) (lf 7315726437) (lf 7315726437)) (lf 1008893184392323102))) (node (node (node (lf 13221798021) (lf 1008918479804039244) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 819754099905314868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854107422429315212) (lf 1153040260990173192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443449529)) (node (node (lf 112709673787531) (lf 819734301850910736) (lf 112709673787531) (lf 112709673787531)) (node (lf 59376648142884) (lf 1130522262853320712) (lf 59376648142884) (lf 59376648142884)) (node (lf 48934106488855) (lf 7305793440084505690132) (lf 48934106488855) (lf 48934106488855)) (lf 3244369)) (node (node (lf 46730922074131) (lf 8265105198911463276568) (lf 46730922074131) (lf 46730922074131)) (node (lf 828762948696850582) (lf 16845930564) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 118761215164496) (lf 6241820701) (lf 6241820701)) (lf 774708756306296856)) (node (node (lf 48929945329673) (lf 810734799177547806) (lf 48929945329673) (lf 48929945329673)) (node (lf 954875284410613892) (lf 76974940848136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443547813) (lf 8560262142076933308496) (lf 16443547813) (lf 16443547813)) (lf 1008898686447255592))) (node (node (node (lf 10134610055) (lf 7822104113566684741648) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 963882482120966220) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1153030365653811212) (lf 53331750395977) (lf 53331750395977)) (lf 884828)) (node (node (lf 7527046286980976582794) (lf 702645109585575960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433745) (lf 1130531059214909452) (lf 1433745) (lf 1433745)) (node (lf 1777753) (lf 7305649325995941199894) (lf 1777753) (lf 1777753)) (lf 3342697)) (node (node (lf 117108525703317) (lf 7527046286976412385308) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107875993) (lf 891802896575283236) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510313552) (lf 8707610890496253411364) (lf 6510313552) (lf 6510313552)) (lf 1008913529116033048)) (node (node (lf 828746454143238280) (lf 8265096195010743402526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259987013) (lf 7674521149379438624776) (lf 57729259987013) (lf 57729259987013)) (lf 1908905) (lf 1008900880973979692)))) (node (node (node (node (lf 1335431) (lf 963869282075697204) (lf 1335431) (lf 1335431)) (node (lf 990895282651873428) (lf 963862685005971496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 630859) (lf 1153011673687425032) (lf 630859) (lf 630859)) (lf 140753327947984)) (node (node (lf 92919001391241) (lf 7895918111459421437968) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 1008906378532159542) (lf 11342766245) (lf 11342766245)) (node (lf 64327403610195) (lf 8560172033800502018062) (lf 64327403610195) (lf 64327403610195)) (lf 3277077)) (node (node (lf 783713206178758790) (lf 783720903363362840) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 252230719546621972) (lf 1130493676355878932) (lf 252230719546621972) (lf 252230719546621972)) (node (lf 15101272277) (lf 17181212708) (lf 15101272277) (lf 15101272277)) (lf 684626312694005776)) (node (node (lf 87421443301523) (lf 954848888547246108) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 1130512371275055172) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 8707908129171172032550) (lf 1990885) (lf 1990885)) (lf 810737553727979550))) (node (node (node (lf 2483200005) (lf 117658683621448) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 819749695013699628) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 8560172030501967134728) (lf 114912724082885) (lf 114912724082885)) (lf 16443416757)) (node (node (lf 24740957888523) (lf 810743600102408208) (lf 24740957888523) (lf 24740957888523)) (node (lf 1342096881098178570) (lf 698136016694919176) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 134705007206597) (lf 129752305074196) (lf 134705007206597) (lf 134705007206597)) (lf 3211577)) (node (node (lf 14026940557) (lf 8264952076524132401176) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1130522263792844822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 114362363281476) (lf 1826971) (lf 1826971)) (lf 954852740864573456)) (node (node (lf 7895918115861830975622) (lf 774706002158518302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1614019) (lf 1130531063778312272) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 8560226106682844512324) (lf 7852630117) (lf 7852630117)) (lf 774711505823563816))) (node (node (node (lf 1543577607) (lf 1008922877850550356) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 963869287981432884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663623) (lf 78074720927756) (lf 663623) (lf 663623)) (lf 15638143161)) (node (node (lf 86321394720901) (lf 918813493921644560) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611185293) (lf 140746615382024) (lf 11611185293) (lf 11611185293)) (node (lf 5839052823) (lf 7969885233938512265236) (lf 5839052823) (lf 5839052823)) (lf 3318163)) (node (node (lf 46732801155093) (lf 7526983236581629083676) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 16846028880) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 17181573200) (lf 15101305045) (lf 15101305045)) (lf 819744752580083736)) (node (node (lf 396330512580509704) (lf 819741998432305182) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 1630279) (lf 7969633025762309292040) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1153051260938453072) (lf 15503777959) (lf 15503777959)) (lf 95669054890028))) (node (node (node (lf 13355901063) (lf 6198808649475800924176) (lf 13355901063) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 1008923975952891990) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396644407632368042000) (lf 7305586271203111387150) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3187075)) (node (node (lf 1140973575) (lf 6346391613663047041048) (lf 1140973575) (lf 1140973575)) (node (lf 95669055717520) (lf 1130485979371716622) (lf 95669055717520) (lf 95669055717520)) (node (lf 53332287348809) (lf 7674674279463350894614) (lf 53332287348809) (lf 53332287348809)) (lf 3260781)) (node (node (lf 99516339626117) (lf 810743600907714588) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 1130504672680280102) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 8560118002699601379364) (lf 141302345490641) (lf 141302345490641)) (lf 95668451639324)) (node (node (lf 972878684850667656) (lf 8264916056523206393896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120453641) (lf 91268592222216) (lf 44535120453641) (lf 44535120453641)) (lf 7315497005) (lf 11677532195))))))
set_option maxRecDepth 524288 in
private def p25035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1424d4257847e095a117c20b045d08d61058234845b082c11643d9877e0f621eac3bf07a9388e0408e229c7b0efc71e4f0388920f6208ec241023a069c13c4f01833e00b277fc2a5026e029277ec2b50276028235ec40d0d79391e0f582b51c8d3bee2b3818c9df316ec77bc6cd1d593bd60398241054a0bb413e4ef3856a04dc05043eb878213441f54ead80823ab2703c3ad1c0d3bc6188818c8d6f1b0c35b4269851a09a2777c53109d53bae0f980471dd53bb630982e69d67012c1ac46cd9d661b3235ec0410d7a38647564e9d851a3a72775c073054a029a774c28d089a3b9e72e85ea9dcb004c08c4e8b8ad23a2a771c6210c961c5438186f30bcd3ab61db85bb1d593b661dc8ed88c4f189c2a3814d09353a160408e248983130474243cd876e0f32134c23904d13b6626b83e49d9f02cc2a3471b8b7217aa38bc1f11db11c4635b85990d861baa258c4b10a8d1a8e03486a28dc7159426446a58bb60fb61e0807507d9067614580611d9d002e32587110e2e1c6c36186e30d4a1664005819c9dc3075418d8edc8df71c6c37d4edf8b8a12a431a4edd85160d1c358844c9db707cc76cc047014d3b5e2e58ec389763b0a76ac3a7067d3b4e0f98047014538761208e1c9d9f1134310864b1d9e1ada267c1e7014d132e2658531099d0f6e1df83da9ccb159c10e4269868a09a2226c2391cc9110e22684430a8d3b460318ebe9d9f1b0c38b4ecd8e361b8c2cc427f848209fa387c7190e1d3b2e05881350231025e11c80611cc9025604a8001012d3b261db803707993b0e1df8ec29d8f0b241d24ec5806e13ca761c05507b53b0611c82689d7f0ee426a83e49d7b07d415a80a88def1bdc35b4e9d868a0c6c3588e9c9d6b0d1474e8e5d1d693aee25d81889d731b54759ceb30bc93ade29d844e9d6b16dc2f54eb38dbe1bd2279c3b70b8a128c1e644f189e214e42794eb180aa07da717c0811c5d3abe24884ee9d5b12941e64eab8baa12e472b4df7877e37da754c34d1d391bde36186f70bcd3a9e26f83e49d4b17ac03186f501261a5636f869486b307b403880a686af0d5c1c983589d4701140998e769c9708dc7254e9d84723a72750c239068e0a341348e5d0bd93a7e00881be9d3b01a413443e987820fa2351c239028e07341a28269033a1acc38186a2868301ec1f6433d86820e2c19e4e1d8102387274dc1a90ade13ba74cc1770ace132274bc0450142006c07a41c5838a32d40eb8d34838b07540ed8cba8383071400e81c09d2b3a5474b8d19052234da74bc295052e343a74acc0b18020a4c5fe4e939ade347c18e8cc29d232f9c607831d17f93a3e11f804f04ad3a360a481869d17008c06d8dfe9d130bd408c4e878bb2097a742c4b50a8d3a0e05880f084670e3c1c4856d04653a061d683509cff19ec2c8424b819226a201dc23700760b4c1254e7d8292063273dc183067539e605881189cef02c407a4e738a7a0e922c9c16f1ce516462c9852f0b2139d61df85d507ba159c2618de69ce7159c6f3422184120882738c56d0b1539be05880f29cdb083c10480f29cd7124c31447078e361c1a734c0b1022d399e12182c3005939961a382689cc71aac385c7030e15398618383a49cbf07b472346919bea1a42272c14d09ca126a72ecdf50dd9396e20b83fd15a539665cd83171661395e1df804b07b50f2e1db83ca8da31c643684e55868e2852729c2370495394603880a29c9f21e4438819b10d1189e33686269c9b0edc2dd84090795189e31385469c970c5c2de803f04991af62dd840d0bd51ac61b786b10e321af207cc1a90ade08d207bc0f7002603e26fcc3af1bf1089e1028195044d39262ff8676887b153c2bb4231841608c221bc4370a5210f20c7c2030aea129c109418b831600540c740ab847e01242eb832f05620972054c0ab002202a2723c07101511a0e02a83d68d03003c3418680897f172c1ea44b3896612fc2a34e458aca1152721c63f0ccd0fbe1e085db07dd1b7618383528d7f01540c646898d521afa288c6890dba144271ac2091c691b0638186c09c730f0471c4e418922151a225c5d108960f5271fc6a90ddd38f62ec805707b11aa638d86a89c770d7c4884e3989d20faa357c5db1c611a3e34786ae8d431a3c35040b7841e02da71bc7030db938d62a38391044538ce1e083ea9c630f041f64e2f8782177c1f6428184820a026f5c5631bd538b61d5821e9c5706040b7802c9c5305ac0bd802c843f159c10f4e278aca131a1f8c3c107e138961e085df07e1388e12085df0501388624884cc8d371c4c34d46cb82ca1b2c34fc7030d3d1bf638986fc9c3f158422846c78e361b1a70ec5df04fd386e37e87130d911ab636686df0d591b6e28886c70e361b6a6f6c5691bd93866363871b0ddd385e0c283d3099d38561ad8e1387360bba708c0eb0441383e12182450749383608982329c170f0c1e285469c13054431584c89c0f0c1c16083a707493816101855d0425380e1d48e0182ea379a6ffc221043a0ea40c64dfd8aba19d26fdc17d040137e610581a7046137de2ea83da8d4f1a9c6fac7190d611b8605c812c8237046c00d811c8cff19fc37085989be705240164df1841608ca6f7c491099137b610480ef1bd70eac1104de98406031410a421f841205dc10f4de78412087a6f2c2030aa2084a6f1c205044d) (q (ReplayFast.packedGroup 6 0xa2c813c1db012540961a38a0aa04722d44ba80c714892d9e5ac83f716cd4086219841107953afe2ee827c8a2313542888ebe9f07177c0408f828c0b033410a46038c0618142da501f8a9e19da80ec56f037613ba05ac567016a02c42a383910441406e2a88faca03306cc0dc802ca02f0cd47fc5015877e0f0c2275013810e04c2808c3af0ade06ec118500f875e069c116500d8ade06a4117500b8ade06a41185009875e06dc11650078aa237a2802c08b02613fce07582229b97145c7f94dbf9b7e313c1fc8dcaa00709c41ab50018a76115422880551f9919e62aa86330cf13ffe28c8fb69ffb15ac28c858a9b1714741004d7782ea0cf260ecc1d1b160a3c6bb4ffb8bc6199a7fcc5d704bd3fde0bb8e649fcb0ea47f24ff58a9a3922246c48d0a5909b613683569fe705dc2634ff18ac6380a7f7c0e704393fb615182ee9fd719ec2c64fe982ce3f9e24c814e9c4b38941a94fe582ea086a7f1c5d304b53eee0a88fba84b3174c12c4f9f8abe3e7a7f0c5591c9110e620f84389fbf14942c64fdd84ea3a027edc68b0db13f6628f8fb69faf120c7cc4fd58c6619d2070c137016d035607080d49fa714947db40d581aa00b27e8c30706753f3e29d84549f9b17441ed4fcb83220d5a7e4c27106a13f1e264854108a93ede33d8fb69f8b05f42644fc38baa0f627dfc3ab1f7d3f0624a814e9f7f158c7cb4fbd82ea0cea276c49109d93eee315833a9f73039410d4fb7890e16427dac56b0a3616327d9c15106793ec60be833a9f5f15b46fc4fa387623e8a7d6c15b04253eae0c18de69f5315ac28c858c9f3f15ac7cf4fa78aa603340b182169f4b147c7d04fa3821e3b827d0c55f0b193e7e289858c9f3b177413d4f9b8bae09627ccc4250a8d3e5e07282209f2b014c12b4f9383220d527c8c56304413e3e03f8e329f1b17347c5c04904b51ab67b283190d1113ce0218f650d5a13ca6f9c0771be53c862548f209f1313441f44f87809e096a7b9c5d91ee53bc62e48ef09f0b1b041b74f838bb2015c7034f8180fa0d3c13f4f7f80a6175c19a825c9efb01441eb4f7b8bb2015c1ee4f79806e024a7bbc149065a06327bac2ab065e09727b9c05707b5139e70c83ca89c7139c27185468d3f1a7c1264ecb85da3b2a7b8c1cb01253dbe25d86829edb172c70644c380aa130a706c0511c193dae196825c9ecb0c647b24f6980fe1aba7b3c5c907953d962e3824c9ec710842fc4f61860e0d52344c68906dd1a7e34f81648d23018409380910d22099a7afc5df04f90b7616e83a49ca307b47284f5d80820c5c1264f5b89d23c2a7a6c04307ee3d341264f59860e0eb41aa4f578a5e13ba7aac59b1c613d4e0d1814e9ea301c40f580a69e9f173412d4f4d8d523d2e37785ea8d1f010c2e48f4b062e1b3c347824c9e9712941e64e0784fe09f412e8e0704b53d262ec825c9e8f176412d4f4585be096a288c5110da53d0e03881eb01413d0603982a501413cfe03a80a4823b0bb408e4f3d9c963cee35486ef0bcd1a7e34f86aa9e73012c0524f3782ea0ea479ac5691bcd3cce2de85ea9de3010c1e6824d093a3bc222cc28f04cd114e229853308b133e626f8cf8896f0ebc1aa44b1896e12c276cc06b1db13cc618785c285930b242da4f2d83e63cb267bc4d919ed3cbe31f84c49c9b10ac7264f2d893a0622795c38d04413ca62db85e49e4f3c9c641426980d209a2793c4611a293c9637785e49e4705c40a74eff807a3bfa790c5c507993c7e1c4835a9e3b172c1ec4f1b8a76163a67cc4d519f13c66184814e9e2f0c340a74f158ad2087236bc4c70a821142364c6d70d913c4e1bd83569e230f641eb85d509913c3e2b6822e9e1b01cc15280a48987130c6fb4f0b80ea38ca784c07507dd3c1e23888ae9e07108c05b4b7796ee2de42a34e15875a385277fc42d1c9917d62fa86530c5216d277ec0d300593bce1d78ee18ada37c276ec5630752088275ac5630439361617e80a29b07360c6c383f31b09360e20383fb1b053ab62dd85ea9d4f16dc2f3400f8d3e003a0c7c551031d189e7058626823b01dc08e4ea5880a3a926ffc2091bfd385e0308edc9c230a3475a4e0d877e3c0a38cc0791dfd1c560228efc8e2701bc779419d868e0672381c0611dc11bae1dc8ea68dd3159470b42138406084a114c20504511b9e2b48e10849b08dc12642158406085210bc203042d0f3e1db83ce84d708e413543e587720f92133c23904cd099611c82648dbf0ec470646c3881a3ab2343c6c30d0d1a36361868c8d3b1b0c34e46978d861a5a345c6df0d151b5636f86d48dcb1c0c38a42bf8e260afa36bc7130dad19f638c867c8b331bac2cc46d98dd2166235dc6e70b311ae63728598891f1b6424742bf8d720afa343c6bb057d003e343800e8d0b1a14007467d8cfa003a345c68b001d1a36346800e9ccb08247324f058ac639c2768c06d1d813a1e2018ed086830f041a04e6b847e3a1a2e1c66d1cd500ee2e1803a89cb0f1427240f9841603e2725c2931c951a0e1df86829c7301fc71c444b877e112a25fc3bf097d37ae1048dea829f08340a746298cda18a213ec24104f909ee120827a884b0f0c212421b8412086a10ec2090439088e104822284bf08fc12f425d847e097212cc23f04b1096e11f825a84f3090413c43d7877e0f5a1eec3bf07b917e633785f88937) (ReplayFast.packedGroup 6 0x3f260db8fc8815f0bc4057427b8eee0db43ed41bb83760d52057c2f9015e0e9c380827b141240cc711c375060e24dc53e808706da155433a862b06720cec1238151053207741308fca8537159c841427b815e1c0409090d721d2282449b8087015229ac539864914fe09ec14d834d03c50a6e27b8509205e29f213dc29b213a30ac711827b04f2439c625859b002214541fb83db1885427632e90e70c3a4272817c491205d43a638090d7024243a450490e1810e4382874c121123a02a44a6808b1801439e711827900fa13c2872c0870112288284ecc23082630927e3cc1f0512316a057c2f1015e0dd47e3508b82a242727e3cfc702421c0417c90a7126e422c04390b781523042845c96d1432422c8378649144e145451450b5837208ba7e3c0af0e02197432886130c3a24dc4c590611c0a41bc05c81511f8e192453f90b521ca29f27e3d0b7154e15947e3508b92da28648458e0520de19240a88a27145243962b28deea1c716dc0908f290bce022c870c0a91801435e86b836d06c6286286bc94506c22472866c08701162532731ce630c6942ee7a3833c82fb18fc0be833ca163091c19c5005872a0b9a380c37f0e013806037807703f11c0686690bb0e020bd40ba83a9024238048578fe1216215a411180b9210227b44db84732009433685d8701219a0c1c1d690d721bb432c7c9cf931bc5433685d90dd214e42e432490cd0bee147433350dda17642e48538649219a43741b0851d21a234ea86fc2470679433686689aea1bb27fc86dd06b12d9436612290a2a1af0eb47de4fcf8a5e3f3a85dc2f10e031c0485d4fbd834e0d52380c701060e02bc7de862b0cea43562a48e028e031c0485dca371fc241ac53c8f37131538061d48f371fca380429785490cea18ac7de8d77072642ea85ec08b025d1c063808f01a1022752380c3a70e0203ec4068811015e3f9470080d901d214bc1178d8b834a3c02380c0af02ea3f9405c8a6b0c9204ac53f80831b1502be4c5855d074e0b2c85e906120ba37f433b80af0b7e1c02869c66521a3186433350cf80de0292850c0ef214143368358a54a197271c8358962a19328dc835898aa17342e452150c7833e3f02862c47307c2119a370c4730dc1430e10090c183f601c405250bf8a2e124474c47018d0e1c0430050bd84063eec1808386a17737c40278e76a157044c8554ff382fe3fca85cd06b133542de4cd905d154942d64c5905d14f1386e70d8600a16705b40bf802c9cf70ea473d50b1a10227ca857d081138d10e62ac85ff08710e861cd838d07420b22856c39b071a0ce2855c111005942a60b4802c86170c2c31450a78c5618fc33a8dfd0aaa26b2852c5590aba26a2851c30900591bae1d486eb1d160c8a850c5690445427e05c8222a13b18ac19f509b8ad20ea437586e71bce1b7c745909982da00b284bcd591a2a0a246934c85990a320c1448c90a127379c84982208593383c16483a4a12b013c7a75093809a03d2848c2211bce013473b508f93fe3f84511508d874a383c16285b482cb00340b2508b944641744b64323846237c403b811885bb0e9c19182dca113008c0e1508780e609e2842c3230749420e0c18222a0e7159c8394439819211bc21c5081820208a283fc19103f541f616285f89e8b013c7a2507b87521baa83cc19b1bc541de0be84caa0d715746f442778b6a09dc1a9462d8c5a3b3225bc307096d41661d48de69d4b0fdc75250298832416205ac2090169409e03090289e9b100c81345c98b923d32745c0131d1540ce31f9032a05f159c8354dcb8922372a7dec3a91f79123e1de848e8d0f08ec34342bf84760afa74ec1cd1d393b2e03c8eca9ecf010c7b34fab80fe40ba790c5551fa93b162078ec4808301047904f9787563e5a375c5671f5501ae03586ea8dcf082437346df84161b7a820c3c120813d1e02b8f469f1b0acc7c64e6b80ae39aa83acde3032213ba290c56d0a421632302c55b0c0941ce6f38221016238aa838c181044540ce183818320653eee2ae82131f7637f2837c55502ba084a836c5610902162282ec55b20b941ae0c1863f099141a60728fe4a0cf039c7fb4af58aa215d2579caf515e6151a007c0ad0072003a832c1971bc53f1631f8fc4a0c7069c1d78350a0c3157410a4c8189aa320282fc569044141760638214a08f012415690469d4b00dc2dd8ea50b7617ac01b86ef0dda1b1c36883cd09fa0f9282dc0350b7a3a9222cc06108b141662dd86cd1d893bc636386a91de1415e038814903ce070a82ac2ab06753b9e773826696c72d545b183f516b1394e02185c91ca53d762e48f5ca0a7414c437815d1109414e0b1815f10cd41462dd83caa09f111c71e42e5809e0b92826c057208d412e38586349d77015475d504983ce0282172c5d305ca096a823c2e11fc53dd62eb8f748d3f171c18e869ea08b197c19d4e6d80a211247365043827a01140525041841a083c1208081005940fe03e834f04f140f619684c8a07716dc14785e8a073157433b4f5f81023d7a75dc20d04123aea007c00f02c940ae2e8804b20552d9e5b38b54a06f0fdc756503591be221c06688b4a0670dd419d501780a6405a818c6d109a20f92349c0cd1161023e349808e9d1b015474643e580c60f92817c20d041613a40df502d8ba240ae22383d8a04f018c1489026a053))) (q (q (ReplayFast.packedGroup 6 0x57c66150b98ade429a378c6f10c0142c61868354a14f1454757509f86f20d4a84cc2d1070d420e2ed85b4a0ab18ac87f46378b9a09722e1c30f0c6e170a7f9c1af06ae3d7c8814f498c561992786ce05063637f2528c31d1bf91fce2ab816304251dce02b8f488e03005400e80a08d0b1a1469b46eb878a0efc26246e7a0aa0cfa15dc193210603d214dc0110311092e19d80530671064e00d801101e9055e0228f0c815f1fcc1ba80ae81870f4c0c28e26815f1dcc09086eb0576092c1d487010fe60df484780c31fc202bc41688311fe62a943738c1114a218742308c06815f1fcc1be83a905761924057852f0ade088451480b9010e0d92057c0c3015e1fcc1be8fe105761bac36f8157010e064c3eb90d682af0aec37583b11be204841d487f306fa423c1ae820b15920a6c0ab477384961c0406182bb04161bac3bb8773128a3f844a8909b0ade19244ab424b815e1fcc1be870101861bac15d83b1217241ac3249107135e15bc6f880fb025e11cc4d140c38fe60dd40578a430e0224a415d87f306ba0df484c864901860d9452a897d214e092c2ae9118a11f0ec485845418aca115c2a084cc94a30ec40088113045a3d0c5ec47f38dd6433418382bb1fba0ec410580af02421c04528909f07520bd487b87f31fc243748478c010326021c86bc7db0dcd423e057827b06da1b9c847509f94a21c0437590cd060e0aec7ee80af0242435c17a90db06da021c84f4a518e020aec8669011060e1bac1d8820b015e1fd487183a920f63b1c17a8a50a1c702bc49486eb219a0c1c15d8fdd02420bd44ff909906da427e600909f1a7643cc050804b0c26187422950cd8dd60bd486650dd8eee1b9c4a850cd8e024332864d0c90142432e0258452a16343dc0898071045934e688f8049066d0aee69c83750e021bac17a86eb1a720eb418380af21ba08241d490cb138e243c4db836d1fc22d441d282bb2161432e37590af875a0c1c7c94d399a720d7486590e306fa42bc83d83a92102243c4db89f7010e3f844f985691bce05440f2850913d942be05790aea1c70dfc69c50cb815e420486550d7a0d623f2866c12121ae02a48668c00a13f048407b824b18cd34e637580af0e0242044f287b90f6e271c48783631a76184c30c90cb05ea34e469b907b0bfa27dc87185550dde18b433a4a5186ea1bac1d68307015e1fe449489ff21322954529911d06da13f419d815103c91fce09080170ee6383c3eb80a106da021c567429b87620ea4175829a86cb04c4230812a82af192455c815703220d9214dd1210749064e847808712a1055e2b786eb076208d407d812f08e62ab2061c6eb015e1fe43fa89290c92295432380c314a215a47c39123213e40bc80c40c3815e1fcc3fb83a90ab211bc33b8675026204bc2df80b9018602b407f86d905361a2c0c9815714a540be16380db1e050d961b28fe112a22ab432481e3157213dc284902f156d0d961d480af125227fc5288a4b0ab211e433a813106ca078c25380b90536294a893c2cf0ce53ece3158fb2a24b3d1c229509f875203ec855812b02da427a891c3b10ade08d408981111f0e4484016816d1fcd3f760db8fdca2430c241cf8245084e3e1c78090aa84ab05fc12a833ca23f0cdc88b825aa23b0c1c31e863904ed3b1e3378ec6a23706dc0d8802ca233084c837815114a644462b290fe86970d2c6f1510f809a013c19e4e418aca39025ffcc0b17fe0a245fe50e580220462866d0cd21ca2472125c24b12fa031c528510d80260282883c8fd010e25b2375c6eb06fa048405782fea19343cc022801b01e14266494808713fd3fce4a280871431092e062824a9f0f15a41d48ff28dcf41ec1d482090ad23cdc3738e8b213241620ddc3af0375214e429885700593c061048e0b0ad2215a73dc63f0ace4432711d1171f0e0cda375cf0121920ea4057880d102228dc3758307221e40cc3808fe106760ce453e8a7902fe05b42aa85690cee388c2fd8a091f9200b406d84231ee6115a375c121219202bc51b8f011fc229e4535864914fe1c04104856f0dd629ac05790c922223c0451b880d1022443c7f08a790c9229fc2b78701126e0d8c1d48209072639ec19d817f02da3a2c80c802d0c3a08bc03d91071a65064e07f81230d16064c0ee50b1a0f60ea44fb89f30aaa15a433a82210c5602e48585117866e175c19d5115875e0d4a889c3a902fe0cf4027821a9f930ebc7e4510f8c5618fc8875111815e4324090907b221e0bfc2fb862b0cc5443e53e85550ce944360c190fea1bf03242ff82daa19302bc86442d5a1be0b52858d0b105a943fe28a8deea1bf054486f436586ca021c0ee4c278aca113a610c19104c243fa609cc2118260a4c613510b8a8614d426344e78866139a877d0ef180234841478d36a21308040fb851d038d1bc637e86f0a20f117c69846858512348224bc53b01b202da185c4970c720c2a15fc2bf0d09441669683471a75440e28e84f0a2030fdc62250ff860e0d4287ec3c91b8943ee11880771be143e61d3817f01d2086a87bc0a121e6011c10d50f58a7208c2879c04501413f1e02280a298573f1c61550f1a1e20a441458d0ca1e32ffc1428bfca1df43bc146828b181543be695829717fd43b619283a4a1d7364c61582911af143a61498d0ca13b01c40e15083802a070a13fc07304fd) (ReplayFast.packedGroup 6 0xcc1418093082216ec1cc839f06a617ac37786ed0d8e37d404b8b83171a01fc7628041170e2c84274814903d2070a049c4110b7600dc141866f0cda175c2f586ef0dda1bd43638df50d2a3b241e58097093a109c3218251049e0cd43048b21171607541f58093012a2ba402e81211cee2c1a359c49d066a190a351c6ed0bdb1b4474345958c3a19aa0cec2ad0bc62d440ce8acd068e16542f68ad71ff60ab414182f90c2639ac80b8adb06222b0c75381d91f0a1bca2f6c391073e3b0c7b984b90dce0be473545958cc619a425c8f72833b16545a885e3033a17b430986688bdb2e2c5e3806108323a820cec391073e3b0c7b984b90dce39ac170819d171516561418b510b6e2d34157c6f7012d0676597870317a100ce156819d159e2dfc0308b39055e2e5c1418391073e3aa435a8df50d2a1bb417c8033083210445ca8b8f1d8639ac8bb8f7280671c6c5cd9017164600cc7b843eb806216dc810425f88660f2a0cec2af055a0a0c2ca85ed17122d04030809703a21ad434a86b3174a00dc049919d1c2e0c441f582f91ff2097c5e6859b1f1206721f5c01100a62cb41f586a28d670abc5c481d105f239ac1888e168bdb165414182f90d6617b42f38417082216dc59b8b8517422eb630e8bac970b3dcc73583111c2e07448db4b37970a2e048278b8a8d671bb437986f51bea1b0434a8097166e017c1a481d106de3de41888e6b1701165615782ad15b22b3456282831d5237d437686b30dca0d1c15685e70b2a16ec2dc864b15a22b7426c8f7309722b5a7bcc4111ef146de0ed81d5167e12ec58b51b5978a101456b51afa35e2e8c2048bbca3672e542008b90a36313bc78551af881a104c5d051ad96ca104c5af4ec38bb23b0a8d5d1ab07fa10245cf51ab975e0fdc5d051a9a3520fdc2008ba2a3532ec42068b9ea34f40ac5e851a583ce39f28d1c66f0cda08fc1df85d90b6946865da902b175d467e5e3902b177946765d98ba507f22b628cdc5bb0b722ea2153c073054e0292150c07300920a8405251999d723b62271c58109c5465e2ea8deea32b13543255193865a3a3a8c8cbff052a0a3c686518f88ea15da0c7c18f1bf9462e01b85c10799133e0388047099d46268c4918b1895463616987dc8d631ac47684ddba31a463c6e983ff1bb5463e20184151b99463662b8c5307f6312a875d0eb05160a1460f518b9b76103c6e95189a312315c1fc8dc4a3130fd42018c428f8b1f141af87c2a30f01bc05142b7856e02a28c2c2df1e8d425616f9094a307343c6908287180146061698c0ca2ff14e42c4517d8aca131214dc01d053545ee2b182229bdf157c2898dee9f630c1c1b98fb0a2f3092468a50c78bb60fa282dc29520b53d3601a8f4c9d17082474541578276055a852c16b218d40ce2a790a48beb0ea481945218abe14822f8c5f10be9389603f8e249ae30ea485990d9067d245648a850b0a0e287248ac9190a0a245242dd1631ae230f42048c549087216c42184f9107905f61bf817c90b713fc282885a9b3b05a46ce4c278976309a8bbc4b9067545d62ef85b4a2bf01441ec514da29a21cc28088e2a28f457c8a34d97852a0a1c6cb4dab9b4e0fe46d55173a2e6287427c8a1ea2e7141427f8a24a2e30e4c1c48338a2df008c00a80f4a2db18fc266516b829606228a6c50b22990c2624a8308a2d3062419e5147a28e21ca8b3d0b31bcd458e8b18dc307f2373a8b2d163187a0fdc6235163880a10446db51618ba6182272ece5d08b1457e285850510ed45768878e76a29b13fc43c4d9d893236726b9cd73229a22a28adcfe11121456671e83d50d06175419e5157a2a60f5a8aac5cb07b5454e1d4817f00a2086a854c651067d42361d490d906760ce411f90b2a10b06446f14f53847e090415c4f23818e2562707c3d9002e16d2071c0e300590c261848f229b3b0c247a94d899c7a36226c8c32d1c1d1a163428d0e9b13131c19a84c49aff0e9c8464d75809a42a26b8cdc91bae101462645d18ba20f52635c0472152029a60dcc1b1ae231ac0918c069ae304940938bd6991b01d402480a49837323462f812917b1257e06480c512bd0ca619490849827306c6ba8d7105120a546094d7598360a5c1468c129ae330541478d709837306c6ba82850522304a6bacd91050e30ca60dcd7f1aea0a2c60d4d7388fa11dc4554c259b1235cc1448295184935ce60c828f1ae536266c48c55050e3672851c39b071a0cfa707ce3d065e132a1d2c3a90412383c85183a480ef01dc03781fca2a318ac33a514f81ce417a8a6c47b1435452e298814ea2930db41b188a6a28f141c4705089803642228a2c5671f2d450e7a3825922833a3c229513f8a4638a410044f5891613d289ec49120e944ee0d5827506ad372e2b38dcaa273159c11051378ace131a89ac0e902e6086a886c06f221a045a872c01321c944ce0098011022d44c6101820512c544a62b48173225144be31f8fb0a25b06b403781fea25701140fb50a187564282838c567075603a48384c4f8512313a7cdc56f1d5d0b667cd82591d1e39ac7ca8540817b0af405e82d8a25303ac10e5123834e07ea890c1931f8d4466009802303190c4e1c3831305ad29465288e04822b009400f8114a20f008c00e8118a1c70f4c02c50dd86060c8286dcc6908be31aa86bce051bfa41560a89054a19b)) (q (ReplayFast.packedGroup 6 0x42a2853508a20b94227426b872214d41cf85430c7e411426440d596d200240188b5b080a2b2202dce5b15aa10145d7403180120004024805b006218dc3b980d5176646ac8d485e700e601c459e8b8300de2c3429e8399073e02640fa834517210356004800100621dcc024863701aa016c037807100e6050413583f716d109ae29e8399073e2e945c08b0b167646a475e8345171d00c602d806f04d600c435a86b707e61bc62328b0e8d6f119458546b582ca38f206ad1ab01a900c61358009006217342ec91ab176500c6004904704d6012400085450a6a096c16f84551c7a00c48d58bb30cb22eea359c461161909ae000826b0bcf0504054426b801209ac2f386a18c362eca2f3c05b00e2002459e8073170601bc5868099000214f41cc839f068a2e440fa85e6868b08d41ae828d068a0d444538101136109ae02d81c9062201c4039826b08020fdc359835d0d6e1ad41c8839f167e1a8459d46b787220e7c5c38b810d4307cc35046b5868a0a3435846b387220e7c2f381f503e62e3c350ceab0675179e00485350a8646a48d98f73015640f2135c05b00de186c2328b1080b701240048001014e029402d83bf0b4209740a08391073e00c48d586b70ca603865d980d5974a0fcc5df405b8002012405280a7074615141c8839f00b6179c06a86a104d61dca06ac5450746000402480a500b6179c01180a700120e441cf823f00623b6c0fa80e101aa388c12b40e1800201242a283a3014a038402d45e7a08604e405b405b80020124052839f0a8608fc01685e700b51a860008049014e002429a854300621dcc7e28f728d37104c1fd8bb2828b2ec45e283fd233d016e00485450a6a411c0a0813b08aa38f4018c03100b62ec41f98bbc80b7101c1fa8bae80632e7c5d083fb1745002600083a30a8a14d41cf8543047e0f0402d8009028a012464680750062411c0a0813b026e115405b8e3d005a46bc2f3c3591db6053a135ceab0d6d00c60008c8d00662e9417d8f468013016c0198001047e09ac5d285d90ee638f47b9829f171241340b28bcb001216fc5e684b900622f120b2c0010a8a14d4826918508a90026135803300b62e9411f85d9053e2e240008f4705963dcc71e87731c1a2bdc0b28bc5006200245e64031862200047bf832f165a2e5c0eb8e16801300c411c849d084e0c442a1862b0c421b8c31a832d00122e5c0448e1682cb09ac019805b174a17647068af7006200047a3823f053e2e2411c8f73093a38f4213877306220b2c76184b9165a2f3431086350e0a1c34004867f0d4202240b240098e0a1c2433f869b00120342135c05b082e106413582af052e0a3c2cb8e2f1701165e000823f00ae3d1c2ec87731c7a3dcc165829f0622109c24e8b3716fe3dd43008b8d0dfe188482542af800208fc1578f470bb238f4165829f084e165c2f38e3d084e00047a382cb0dde1bb437d8df50c020004359904d17811ace8278bc71d5238e45a14597966e1bc475342af80022e8c1578ba90b2e2e0470e8e8506861344771459780c2179c3768df51d8238e41a68b3a855f08fc2eb8657053e2e3c1578b8084d7016c2db826b17420f9e30a8ba684d700043b98f730c7e01b20a2c05b0066000456c8ad10ee63dcc0a285b90c7e2b720a2c05b15a23dcc24e8e3d084e00043b983111e8e0b2c0198ad907ce165c0a28ad508262b5c25c8add0c6a1c2437e860104d505161f3859700b62b4411f85d9053e2b347b9849d00021dcc188803315b2051437f86fb0e161bbc2f3828d0c6a2b3c1978adc87cf08fc02d8ad10bb20a7c566823900021dcc1888f7300ae00cc56c83e715aa051437f86fd0d821ae43108add1efe3dd456784b915860a341a3836f03b22b5a1f3c2391ee6127400087730622104c56b84b915ba188431a867f0e0909ae8268ada828b38f421380011e8e0b2c827860115b5016e1e0866f074619b41cc839f047e0edc0a285bb08221acc14f85b50d6a016c03f807b00ea0f9c562835b05de2b341a6823914d209ac32287108d6b051420886b3081a102435a86e715a91c0e30a8ada8dcf187457046b5847e0f0400083a30a8a0e7c2a18049191a096c35a814117791ade76d81f506751ace0a284110bae16ec1db8f5500b601fc0408075158a2b3456e82390c420d342cc86b704d5051601986b315b201d47aa800100661acc56c8075009232341e083a30a8a0e7c2a1823f053e096c12e8b89028a2efc2038bc50d6b0d6476d814f005a0354070414584720c4405381c9076e0e8c2a2839f0a8604e409e8b1115ee02dc033802d18d605140a78b2d001e0d642528bc4806708fc2e680328d67102c5df861d179d0cd601b8e4c853f19bc33683c122e9000e0018ecc80030a7c00042ab9ee612ec8bb4001855600020cec0531eed02561fb804081272b542098ad680db16dc2dc8bd1209e2f0a000c5f700022da2019c66f0cda0f04841400196a200cc1568283033a024c5668ad10b7601b4569809500020d1c2f382ad0b760a0c33686ef0dda1b1c3878f8f09a213a43258ad70c42103435e8add079a2b0c2eb86b284a3013c16f81351ced025614180950dda37d422640958b760a0c2f3406d8b760fdc0368ee8812706745a8828301262d5c81b86ed1bea025c5a64093833a2d44019809317022e7c0308ea1083238e45d1409396a2) (ReplayFast.packedGroup 6 0x2f242eb809480bb002401b9051084e0a5c0ed86c3204e3de402e83e715f6094458a43e7800208fc2eb8f7f07cd14460008b8f172a2e6c3618f7f1645139e055804109ce18ac2f1859489cf02ac1f282e500820a8437384590d8e16dc004800109ee2d4414b82af0f8e1f2c316918a88b316dc0048f2480830b9415083e50b6e002400084e70dde1bb43638df5023a38bc22c8ad115ba01ac0208abd0a222b0a22cc11d0d8e0f942db8009000211645c08b8d00d601045748b210a230b7c8c9411d800219b42eb8f7f0239139e1f285b70dfd0b960018b5a8543000c17281410092002400083a30a7a0e6415090cf014a2c341778071118608d408089cc85cb000417243e7853e2c821f2c61516d50b960a08c8c81570d14055825f178102ae0558ba100062ebc0198bbf0b76002479486ef0d8e01ac1f3411d8cae0f92055c003175e00cc5df8345001202ac57882e5023a2f021f5c6c70e210b963379160823b2e842dd811c8157000c5d78033177e2e840048001009e3a3c12d85d7178602ac19680d5165102ae0018baf00662efc000804f04b6175c5e182e517822e842dd83b7068a0024055871b0c421bb41f587bd0cfd0fae2ff87cd0cfd03562dd86cc81570004027825b1d1e0e441cf8b93222e0a5c56a80d5027602aa1f3c2df15e1000e22f800316bd0b8670d806a84d70d1412fc66f0ba60b8430440d585be04ec74b40ab82ea03da035c03d04bd018e000842b085a2cbc1728ae480070024000800300c613dc1ef853d0a8613542758a1e80c7000c30d8009000201ac0558ba515b2018c06a8f7f165a075c252851081ab186c0558ba500d62b640018bcd1d8a17b436240ab80d6000c00480ab15a218545d386a31e5102ae055800309ee01ac000866d01aa09ac2eb8f7f07cb0cbc885864284d71854001806b04d62f448148ada84d7000c03583e507ce09ac56e43e7a0521b9a1f2c0030dce00248148f290dde1b1c1f5846515f63b2c58a40d5959e185431b80d520522e6a06ac4f7001200042a285350bae3dfc7a2910b1646115c06a8aea8157186c00184f700d6002400085450a6a0a5c56887030c2a02ac2eb8f7f1e8a442c5618457157a03562528433155102ae1ae84f70ccd01ae30d80090002012403585d71efe096c5b480ab0b76035430a82df165e2b9408ecf29007a139a055c0010012186c001804900d602ac5b48b8f07ce0a345c081411e823ca437686d11db2119459d811d16150356004861b00063be45b4406b8c362da400180490012000403583e51db22d142b9806b000600241f28ed900922e6c1468b8d0c2a05045e880d51e810f9600486d50dea18547948bd080d7466c001800923320f94001919b09ee150c29a84c500d6135e5a6828d16a101ae02480030012000426b86d3028201ac77b8b168da70124000857289af15cc59d43e5800613dc2a18535098a002400083e51db21b4c37284d70946129c5928621232a0d0c1a4827f171e166c02944d789ae14f41ef84f70a8613ac0048aae87cb14f41ef800309ee150c29a84c509d60124004800107ca15cc59d84d509462aba2b9c1411e850f9600184f7033b186c33340d5a3360124004800107220e7c79484650dde1bec06a81e70676097412b859b05960b7c77a860115c610cc58540d587320e7c1aa8aff05da421a04ac0010a8a14f429a85430c2a0352035c049065a07c4380818c800715cc04a8b570cae186c03581ef000612740ce83e516d91bfe00485e487cb12a458e400387ca16ec30d806b03de000437f86570772002429a85430006014c266870915ba2b0c366c6cd00811c2676487d520621b12001c5bb001200042cd85d31f02000c56e8bd1171a3b2470c903a800716ec31085e50dde1b1c00183cc87cb186c03581ef00021bfc32b83b9001214d42a18bcd15b2171431087090d8a1b441f284d10e1e1f5426680530b363e045c482390cfd1f5650e89490a4e021c24388e08e1f1274254819d16591c262e2800900823b24596849d033901ae5b480090b76179437686d100d62cd204ac61b00122f145d185bb012a2cfc75c806a812b2e8c30d8bc50ae6025456b80370b760024000870f0e120f2c30a86c7178e1c463778f288e1f14f41ef854309d63ab450f86ed0c9237d47688a15069e2e1a384c0010a8a14f429a8543051e2e1c7c086150b3603565e38f4501a915ce30d85730c3a19a22b9c5730e111c363238ecc8e13186c5b44573975a15cc2dd80090e120a5c2f286ed0da201ac38686e68e1318745ce457396e2002475686ed0da201ac38684690772000430885870e1215ca386c0010dfe2cd22b9c0091d5a1bbc2dd800115b615cc3278adc8e133ab437686d10dde16ec1dc83e50c8a3b3421e87d48ae7188476685730fa902560248ba30b76002429a8543015613145e485e50dde1bb436386d1012a01ac5958b3f065a469237fc04906b119c60fa85e680a7014c7b5463797320a5c56d45738ce215ca135c28f1719025e145809681ab10cc579403188ca2c0a004c03104d638f400480d50c6e0ffc1fc8ba08c6f2b541f98ad081ab186c06a4009806209ac71e800901aa2b4c5cf840b0c362eba135c0d50c6e00043b98f73006200241358ed716b62b242018b648c6f18dc06a46b796b62b241fc8b568c6f0d1400085450a6a185484a8456868b)))) (q (q (ReplayFast.packedGroup 6 0x311c1f98c4c83b70f041df81db07fe102c6db41db87820efc6de83f91b9105961e083bf04bd024628e8e9a807b0ec46f8400b801619ec6af83c108be3552005c037001600f43c38481106e3f843f48deb0122049e30e8b708123002c24387390ac6094401083c3078a07cc2a380910ada325408087a6807b08243c3400b87820efc005403787820efc093803d00170594005803716c62d641f9825680170f045ad83f707e6002c5b4403783b605941e183c503e600dc2be85830a8d00de1e08335001600da0f9c3c3078a15fc2c2854683b705941e08d55055e0fd412b8d6282cb05941e083bf16ae352469e8b5507f6076c6a0403d877e00f41e08d3d024e0d140058d43080215e401e83bf078234f409383450016350c2028c031a7e07cc0a0819c83e700f41df83c11a7a049c1a2800b1a8610046a084051806084418887f310be07cc1358cb683e700ac00c81f3030d09ae0ad85230eed00f601e80b920c100f609382ad07ee0d140058d5907ea35841fc8c0b06b234dc6b48021003231bc01e83b5079e3b4c72880a3197a33bc0e4814704d63c3436583cc879f049c1a2800b055a0fdc1fc8c0b028235621e6c26b1bfa17141e743b5886618446b24359804200640fa814101450ab609383c1068a352c0058d4f1aaa1044602840d1a9a0f0401080190cba193c6988d53055a0ace0a080a4855b18842dd821107820a0c15982ad1a250ace1e0802b0032010c18c8f650d561c2c76f86351e5a32e2005c3c10016352c30b8d5480170f341da802100320fe41fa83e51abe358c60886530cbe35bc69d85c50c420acc05280a706b204e40e48cf3192a01941a484df00150ace69d828305660aa468f8d2d220a010c76886a71ec90f961e683f50cb2185c6ab43cd877e0f2e6a486171a7d0d1609383c1077e0abc1978659066a34f41fd8d40866b101c1f98d4c865f0f041df832f1a7a0ff46a1432f87e610246a742af87820efc6a483f31aa9047608e83c1077e0aba172c41122010b8601580210032009c235847110a50abe1558c3907f630ea155c40707ea311208ec40f0239097e6d68da907ee36ca12bc25716ba2d7c0ed8d5e82cb097c0b283bf0afe16145ab8b551c15097e1df8d3e83b7160c2be8e0a833b1d2c0578824824f097c093819d03b509ae70284a91bf9067612f8fb704d620dc2b0848103390a860a88e0484d7417439c425f84d6097c292883d20de1d92135c51f04bf13dc0edc55d03b5095e2c38b6f04a3161c2bd858116e2382a0edc5751091067680a85fb207105961df8d48824f0efc6fe8e050c56054425384cb107904761e083bf082a100c6da40d58782376422f8dd08157057c0ad8968812b283c4b2815d122102462b18e6900db15b42c64037806e35846ab83fd1a99015e26a84d919d5014e29184ca806f00dc6ac84011a9500de20983fb1a9d00ce2af858a8013010c1e6400380ae00048208f82800300dc5af80090002000c3b9863f1ee500260008003001200cc2ec80530a6a150c2648f7280c73b6459c4033833a002600080030ee60e441cf82ab006e000c000877300120cbc019806d178616e42f2806d006e00040018773065e2f0c01985b90c420c4437787070c6a1274031406d801200040018773065e015c816865d1c7a109c0198f4705962f545e985b9054100ce00191a3006617745b44033800200cc32e806d0ce22b82036c00100061dcc197865f16d20d7427b803723460f1c2f0806d055e0a3c2cb408186ea390a031c1651ef5010622f8bb2806f11a4019c6b500070b94717806305ca00cc0018041001202045d28b89006e1704215823900c20f2c36286cf0d2e0254048828b172e04745e68ba50b820edc310867e812b0b940198003008211a41a2812702522c441288af68103018c00180090b6e020404a8b8081030104031800300120fac19a406384d62e9c02082e500662f2c001823f01aa2e2c14f85d717a240a45e38081000238742ef8f5f015610b457c804f00120b7c12b83f109d23d64196806281ab09ac02080ab174e10b457c82e500662f2c001803708d20d14004828f0d22094458940ab85ca00cc001804108d20d1400480011436097c5e5828f1c5e2e2a001c0ab000600cc5698f8d05962e7c2e6804108d20d14004800104be3d145da8aef0b8210ac17040ab80062d6c0208469068a02ac1f281db04be2b6a031c0d500c509ae020846904d5076e0208469068a076c12f8ba683b7002402085bb0bca1bbc3638eff00ea01241e08469068a000411f825f072214d457c81db08c22c4a1f2c0ab008211a41a2825f179502ae020800901562b6456883e5157a0fac77f43e5808211a41a2825108c22b020edc133016239bc050802d02ce379a055c0ab03b60124000825b05be0124000825b059616dc020800907ca2bb421782a087cb0124000825b059616dc020800908560a8630086fb0e21076e0248041001200045d285c1085602ac12d8f4505960b8457b40ab80ea3d52020c0410156000c350804100662da204bc07120910256147805d80c23b9a020c0ab00820b9415083e50b6e002400086e708b21b1c273805d09ee2d4414b861d055e00dc03590510bfe27f416f8afc80bb0f942db8009047e144414b85e90dda1bd46fa869500ba2ea42eb829f012e2e0202ec5b7001200dc035905100ba) (q (ReplayFast.packedGroup 6 0x47a2e0c4550b6116ee4588101137116c629a85431e2101060208bbe8b5b196c5b845a98baa0a7a2d0c2b50bcd165e023807103ce028a2cac399073e0d4c72a45838712379a2bfc551042915f62488513098915ce1cd838d066d0b6e12482da81c7002c06b80e28a23002c06f8efc8157339c60081cb19690256055809489d313a42888a270a022892288c50709fa28a2274c919123a13e448d44e7802a3a7a1e1cd45095235aa156c3731eb100de2a5857480330ebc0d383731ec1002e01b82ad001600641e0c54f064713dc2ba40d5821e403a01bc3c3006e116427b80d50f0e116427b847b06460f0422c447b8c560f9222cc54f0ae90f0627b80d5078110ae6158287052a36821dac3b51a3d0fee05290f087d731a468982d31aa10f3e2a7918e879b314c1438d9a806300c45ad43cb87fa105c61c43c58cf6163a1e1c00b00310f0641e85070ec90efe62183bf189500f6087803c877f0fdc62d43238ace1baa170c5010ae907be2a88576833b101461d416588da15da09ec2871a2900ae1788322804f0ebc0d38f60804318fc2919076803300640ce816500321d2c17087db0eee021c0ce8367027a079427b83cc803304f400c8e050f29006600c802b004e00840f788530ab219dc17d83ce865f18cc6604165862204f42d085b1055a059428e885f0c8621943198cc103d210aa170c2f5102109ee22b861508a107be1e183bf0ad21214073845082cb148c156413d83de1ddc09e879507f61f6c01080191092029c04683bf04f60f046028c0307ee212209ec1650a6a14bc780856710be21241e481ef0eee057c41283a9033a15a413d81510b5a16841e083bf05c2086c69e8d3f01ca101409e83cf0c1231020b2c1ef0eee0544197815104f6178c0f78777077e0f141e584cd07d6195c3278849104a0da40b2427b88b200640f78021014609ea22cc1ef0eee054442480d508b220940ad815f0f2a217c1b483c5077e159c26685ad0b4209748a288570c120f3c32b86531b6111664248151006e1e541d484e710ae41ec42f83c90436215c2d685a1077e039430483cf1a890fae1df83c50ace45b213dc3eb0f2a09ec3ed83fb85fa11621f5c15107d61d2c0f7877708f6217c0af88250752139c1fd821b10ae16b42d080e5079e1824606432f90be057c19744e78ad2039c111447b82a20f141df8567099a0f2c23d83fb83de1ddc0a883bf078a07541e683fb10be159c26688490ca60f041df86571b550fee13d87db03de1ddc0af882503aa0f041df884906fa17dc6d543eb82a204841f583cb07f50fae09081ef0eee0fac0f7877702a20f041df83c50ace1454266884910ca194c04483e1189111ee3298c0a88b307bc3bb815b03390fee0f7877707d7217c0af819c84f709ec1e643cb877e0f1489b427b87f607bc3bb83eb04f60f2c22c427b850607bc13d44598cbe194c1df8c3508b230b21f5c3eb18151166254885f0a2a11621fdc1ef0eee0f041e683fb079631221fdc28303de0f0432f83eb04f630ba1f5c1ef0eee0f2e0468848865f4164412425d8ad23fba0f7c25d055a0f0428e852310ca212442f81ef03da0f2c19783e10282352a1e5c3c1077e194c21584a919d2137c69e41ef855a07bc424852310be0f2c3ed82fd04b90f2e1e083bf0d6e16a42d0802100320a0c1e584a907d6194c8778b671c0e3a521e5c3c1077e34f4601840507fe0f2c6a141ef83de0ab21f5c3c1077e303c1fd8d5284bb0ab41f581ef88f60c440f785a100320efc28e85230cae0e04432885f08560974254831d1a2111ee1bf882488b321241f0886487d70ab41f581ed033a0ab4291885f0a3a21942d085b10622190c319842b878233c426f8d5287d705440fb819107d6069c6f187ba87f70fe46a343eb909220c41e083bf033a0d7c6008d2f07f234c21f3c3e11aa90f3e2ff87f8876b30441438d2c866b43c48c142ad866a03541df83c5109200dc1da8787055a153c1e743e58a9e19d21e7c8430ae90f3606a8848876b03541e083c51d3613c40c88de30f4d0d6623d8576868b14fc2c643358cf6164406a8481106e0cd47f087e8866b0bc440142b38c8619aa157c10118f90ab60bb913684bf0be407a42579aaa0fd46a4411d8ada158c2c640d5823a035430d82570782097c2068d4e84bf0f041df8d3c84af0efc1fa84011a85047606a811d07820fd42038d4a823b0f041df80d51a7e0fec69e40d5877e097c08e82570bee035208ec0d50bee0ab408e8ca908ca097a156c25f07ee0efc08e8465193904e61d8900a823b008408e813901aa009c744426b8a5e379a12fc3c11a99035600c85a101aa096c010811d05f6029206ac3c11a9a0064010811d014a0efc06a814104ad035600c8021023a02941df80d504be04dc09d860f05f63edc22987f90fd611dc156425f80320084159811c81ab0064010811d014a050408e83bf04be04ec307826b05a60352156c465194d09ae63c83f318e5097e1e083bf1b06345212bc2571b7a0fdc6eb425787fa0fcc6e141f3a2c6100c20c840f1b71076e1fa8401187d04761df81db03e6100c1fa811d0802186c61f41f383b604740f983c1077e1064207861b1b7107ce1e083bf03b6047461c840d0c3631220edc1db03e60efc1e0861b22c509466a08d4d07f230220f9c3c1077e459462a861b03b70f041df81db187a) (ReplayFast.packedGroup 6 0x178c0008e9516b62d2c5ab82650b91010e7178399073e015425d83db0b36010c35f801d02920d541404043800207245ad8b4b20b62b2201dc03116e2001c15180091c5e178c01d861d00b500ee1cc839f00e60a9401d81ed1d66179c070404196b60ff45af40319c5e0bb4018403580960f5a004c0350012010415185e3000e199c12085d5053e010c0008b9105262de2021c00100862dd414a8acf04fa1194584404380020a4c14b8acb04fa1194582403b86aa09e201ac0411c5e00d4004803b00820a8c2f180070086002c2a18545000214f429a8b7709aa0904337866d09d6287c33385d50b6a09bc53840438016001c020800900760904000866f0cda0e4429e839f0a86010c2ea84c30b6a0cdc2758063141a2a2c13986491501018e15185bd000e00ec3368009008617542f586f31c6e00041cf839109860cdc321849d0c5600d403184d507ca1432031cb91062e2c9a021c0071ff60a8a01ac00900760104151800700020e441cf8b7b172a16f414985eb0dde1aa47258b2b09860ce45e4827f1eca283401a82a515ad002601d80410546001c5b88063174638bc0008b7b00862e5414985bd0cda2ec42e485eb062209fc37786c70012127432185cf178e393430e8bbc80c700ec02082a3000e2dc404981450b7a018c5c78b9f052617ac37786ed0dea1aa436886951c963b647a68b2516762b4415284ce80c716f40358b9100c60a0c14a8acf0bca1bbc37686c70da21b0c76c8b23099e2ce2031c5bd1d4a17ac35e8acf0dde1bb4591819b0da2018a035c5bd052613cc03581571d4a2edc7a580430b7a19b436386a90012093424e83110c86173c5da8e4d0c3a2eba0abc5bd0cda2b4c56e85c90bd60c4437786c70d5200247b38e53093a190c2e785ff15b501ae5ad82930d1e13cc2de85c90bd60c4437786ed0d8e1b440048ed9093a08e40ab806a8473066c59a406b8cda2cc4572864300d6173c597419b8292079c0238ef0828b00045a540939c5e010201dc04105460ad400382a30082066c04980010b7208e45bd82931c5e178c5d891b5028a3cec5d885e3236a00045bd85450a7a14d42a1803b02ae2bca11cc19b0002106420084131c5e2de45698baf052640ac5da8ea70dde1aa401d815715dd066e71791b2812709040498b9523662e6c206829f0baa2e3a049c19b0126090411c84010826103418c831b082a0a7c8d091a8882b17542e78ba686372f0c8d38ba8863308e420080011c5e46a45db8b7909860a4c5938ea71c7e392a11ccbc904720ad671791a8847300045bd82930b7a130c79e8b2a8337090420c840508222f245d885a91745024e1208ad715ba10042068ad30b522b42020c2a30bc6001c5b8800107460e441cf84d700820ae415a80930472066c18d8acb15ae2b742068ad10baa130c3088e0d066e2b0c56d8abd05ce0c6218dc001074615141c8853d0a6a0e7c2a1841908222dec5e48ba30baa130c3088e0d066e2cac5e382e715e60c6618b82d313f508e65ca8419159d066e000839f072218ac19c85e30572066c56583190471066e000839f072218ac19c841916f609fc0cd42b58546178c003800100820ae426b8b710cf628842a782a30bc6001c154c675054f18ac33340418a6a15145b8861d0c260aa417c82fd082a001c151831b00820ad422a844f0b620a9a227c04b054d0ad61c88535008a379c741404180820ad220acb71000e0a8c18d840789ae00045a58b4d160616f4203431b8c3a46b2154cb710c3a0a8c8d68b71000e0a8c26b82a905ee280a154c61d0c2614f429a858b09ae288426b85450a6a2d7c15a8d7300820aa422742a780022d945a58b1d16ae0a9c35e42b5966a2d345a88e1116d50aa602585450a6a16c422a813b218202a2020c04703ce0102153c29305122dfa151cb710c322da213fcb9506322f22132cb5106322db20cdc39f07320d4c5ca819b170d08e60008acb159e0e641cf8acd06a6066e1429024814f00040538b7516fa0c6c58f40a79cb20c6418e8b2280d31774154827e80bb073449c8903033624f2020c0711b0a029a003cb710c3a2dc415380070ca2047a003c04105460a9c003806900ba2d32034c001051e0a545b9400780d20a9c151804100022b3456585bd05123ccc37786ed1bea0ad4132800704721c3215ac001082a2b2a034c2a70546010400083a3073201a417782b5169a2d2c1448a02880f019c77340698002101c59a8b4d169601a420ac5bd05123b9a203c1371c8d0a9e2d68b6885472dc42d682a70cba2efc2a28535178a101c20a869b174a0a8c56c42a796e20a9c29e85430cba024c8d78bbd056a012c2008f5123622eba153cb710a8a14d41fe84130cba024c8d78bb105470ad40258075014a1c5c309813b0b81047e00085bd0b722df2049c093082e10645de40418b5a38bc0208b710b5a38bc151811f00020a9c68a8baf0b8a0a5456a827d0de117162328a0305da2c3a153cb710b5a38bc151811f054e117c00085450a7a14d42a18ad316ee0a542308a0305da2c32153c27d08be1aca13ec0730e3204dc1768ee4823f047c71780e1a356038208fc613054638bc08f85c502ae012c15382f704f9171602d8bbf15b20ffc5d9427d8a8a14d422a814307b201cc2cd827c823f0a8c2a2853d073214d476582ed00f2115413e82790b360d3c1ec82310026))) (q (q (ReplayFast.packedGroup 6 0x19a2159cfd30bae1c8c2b685250566168c00b801f0cf63e9439a80a507b617148c442b38bae1c8c2b685250b4616cc1c0867b0bee3e9415945dd870202922ebc5d71fa60d74120872f06be1cc42eccfcb1bc5175e292823f0bae343c7e9872f1e42294439f872102ee41fc6f145d79fa60dec397873120f21d0c2eb87210ac63ea43288f21217e1cfa2ebc7f30e7e174e2af90d68b9b11343c545c58b56007c71845898abe147c2c445c18eb61fcc3a643fb8b5e00942bd8fd687d70fac1fd8cdd0816335a1fdc3f907fe33621f5cbeb17d20fcc5f6405780ae353426f8cec83e333e467b8d86827b06bc1ab4129848208fc60982b90ef9045609e8129048208fc08a85f70571045609e824106ae048400b801f014607241a18115025204f40f883ad07120a0c2d58245047e079c0d7833707e20fac1fd8c6718c231a463183170d610fee00b802501e23cd407a43eb848208fc6908d0d19660c5c3fe41f1827a09041228352828b0c5c72581d90d1104f61bc8129824204a417f824504820eb41a94129822a04841208017047e04a46318c65027a0a241438c6f17ae3cfc30d90da827b04540948121002e007c1bd80a10eaa05145eb41298242005c01280f1025208641d4813d06f61f0c0908017003e08fc05081f11d22194460841f18eaa051604487c8827b007c11f813d03e205145fe41f1847e0904686828f1a32186468f413d848207c409e82871a56186469641f18482007c11f85e3232205161bd8714827b048400b801f06f61712094c121002e009407880f50ad208242d585a30482007c2d98245047e379c09482ff075a05145a58b4d050e2b240f88714825308242d585a30b6609143e083ad000e051208ac12102520bfc0948121027a089408a85d3018a03241fd80b9002e007c1bc8c8702463004402877f0b9a028a09ec5d3018a032405c813d0482091484f42438246304209ec389075e1de482f87a882530eb409082410486007c0128129022e0bba094c5d3027a02e42d5801f047e40441f8812905ea18543e983eb07c21f22094c01f0b5640441f882f5075a174c06483fb027a02e412082450b821f3c2ec87d31e2a0ea40a887c31e421f441ad8ff703221d540ee81e1025213546a545d38fba04f417a87be87f704f41fd87bf05ea1f741fdc35d048209141fd8353019204f409083890bae048c2ec8017003e08fc2e980a317f9174e16985d28bb302e42e0905f0f9d174e1208017003e08fc05185d30571175e1d783ad022a005c00f823f19060b4c17f85d701463d4a2ebc3ad022a183c64943fb87f603141ae8241048a418c2eb81911bc61de22ebc35d04820914740877e8ba7183c60643fb86ba04f41fd80b91fee3f941ae8241048a418c0e480c10192048400f823f004a0d0c35685cf0b9a2ff409181171905173e40c86331095173612082450ad23c5411081e707120d421fdc0b91fca168c2d98ff70c8616bc1208245047e34741698d6b0c1215a478a8615044235741c4812906a2079c607413d87f61734120823f0ba6173c094813d0c3618548c88d6505a6346209ec241047e04f469345d38506048400b801f0149173e120823f17fe2ff430791808b9b173484087988b8b02842e28c108b9b0a0c0908241002e007c122823f0b9a460c83180a08b9b40441bd8283024216ac1208017003e08fc0508757010e2ffc30d83f1180e117c60243fb8506048400b801f047e09041fd45c5848208fc30c8bfe8b831efc062877c8b7316e45fb8cff03aa32c22dcc5b917da074466845b9839a072c61842ab88da226a0f9c0af11c9076e0f9885b0556076c61c40f38036004407945b5804238f40be450d80360044286433b860e0dcc19d45b18aaa14b22d6c56d059116a61d88ee08b2b13fc23e85788a8b0ec4087822c8a7b0ec4005450d8ada08e4085822e89e712640d984ee8047008c00e829e88370f8420d44d786fe07ea267c4c91d1a1312227c56d0dbd11362ae8fac801715b4770800b046110567028e090ce9017618b805c882706bc88144078162013400543a59be20e861c48220863716941ba83070b4e166c053431980f638ca007ce05001e4182164c5610906163a15ac1a10356038a005c00b1be50a960058e0e8547002c8b3429f8016423214bc00b1ae10a060058d7e84ff002c86c427d801644fa13cc00b074909de0058d7484df002c85942658016446a11cc00b1b1507b6005911c8337002c84d4157801642aa0a2c00b0591047e00583a081c3002c83940a7801609da049c00b203101ae0058e2880cf002c3014063801638aa02dc00b0be1010e0058e668083002c2da402d801600b201dce310b4a1092018c3750db900260048c0507ea300a004c40f080634f2003c0430076001c151803100122dc430e8b4d0c9e2d445b6804116be01ec20b8ac9026e3d6c7698b351d3a2c72021c007054600c40048b710c9e047c26b8b4d16a22c0c03386f7089900ee01882a3000e101c00382a30062135c2f1800100760ae45a6859516a100ee0378007054600c426b800900020e4429a839f026e3b4c19b8b4b16a2379c58e8e4b062e1aa44c686ef0aba1c6c33a4031800e010c01d803116e200243278001073e0e4419b80a714b1010e5b88007001200041c8839f1dd6010c327833880872dc400382a3001200c4021864f1c5e) (ReplayFast.packedGroup 6 0x425c2308c8481eb002417d82f701ea050409b813b055e04548c68c7a822b002409b846108be045465242af847e34542308c9881eb090411f802b0c360abc07a84610052326207ac23f048200ac07a861b055e186c00482fb0b56007c718865f1bb61f94230845f05a631dc09a8ca4865f0ea48a742af848208fc1e68d148313377c2308cac82533bec10d41158b560fb207ad0eb1b2636041438c368143090411f8da31b1e0a1c62e402b885630ac6bc828f1b1900a600481370c6d009619783b4802f15ac28c85c08013009400b80090ce200a43fa80af104200ac3eb82f5101900ae11f82491a3d00a600482f11019005e0048241002e007c11f8619004a00a417c87d7014a0aca014c009004a203400480250ce21fd430c8241002e007c11f82f50fae02bc08a834d104210bc41680a10492062434240258a9e15dc23a8670801319c407a80090a3203d4094856d0ce2007c01480250bce070c08a83af005504a6094856301ea19c42d58017003e00a428c851f014606fc1f88dff1cd21a2415787b30f4602241f08c04855f0abc41f808902022f62157c197055d1a2600f85ab07e21d443b0876f07c2040464540f581ea3fc4094467989ca151a338c72d05ea1ca400b801f014a18de120823f069a0ed21e2c56d09020f12316c4910a2613ba121cc95048631c2314c56700c643fa308ce1d09d5182633d8fa884d709ac1184603861a3f9a2f8c5cb0bdb01541ec430f861e0d522f5c559083e14b22f4c0111c6510de2ff84368bbf120473f43a1845e08b429783a0888b0f641ed8445087e12bc2a345cf802a00440e145cd9bc6073c10941ed86ea07b2172c40905c910be21787c4827b0dec09e4097808e025a279c56f09e5008e00a80228afb157c2be411f872a047a0cdcf370335029e1d680a68577422415d41ed875a07b2151c3a905450b7600082dc8b8b148c7e245b3a0f6455a194c001065116be1bf912e823f0e8c08f45a3861e18a22ccc17d1e8e0082092c1ef024a08a2217c36706c2204a1f5c49b1f310f7625784e487870dec7f9434d848208fc197c2b30cb60cd2195c31d0ce90afe318862f0b310a9627f8af484c710bc2bb424584c60afa0c4c241047e0acc686834d03d63392094c32f0a3204a41e183eb065e04a407a8189065617320c4c0f50cf615742b585a3002e00a483682a507ba062412282131bfa16bc25484a71b8916be42586050fd90a962d785ab0b4616cc2af82a50af90fae197851b0ad619ec2c685c51ddd0b9e30a82e6848b091411f8ed4868b14dc1a2433f867e195c19b42a185420cda197c129065e03d41bf83c381ea08fc2ae83ea865f03d4094832f074e173407a432f81ea00a400f832f03860f0c2e786490ebe41943d045cf8ada03d4094823107121736122823f0aba37f48458212878703d4197812910521dbc3f7855d0c0a089c6f4884f0f660f0c3a143eb9bfa3ecc109432f84820dd4197835682530fac094458b87c236ea1e1c56d002e00a411f84830ac216b42c5865d0a3e193c8b44129878604a400b801f0146090411f82b30efa0bd43bf4129878604a43a68721002e007c32f85f70f06028c3be808d1812002428587908253090400b801f047e04a42fb80a3066a1df2094c017003e028c09445c18cf641b21e1c3c3047e05f407a87910a9e0fac8c7872087d70bdc3bf43c38f1615548a8878b07863c843c0837f0cca13dc29284590f210f0e1e1867b0f210f0e3c587830a0a1162128c4f90ae9045e283803681eb045c2d785a3002e00a42d9823f07d6158c1e180f50c8606346f383ab04a2097430485c10b9a173c2ff875702be1fb22e7c76702be212a2e6cd1b063a35aa2e0ccbf198218cc2e785ff0fd9094607a83c304a23c8439f40f587d6094408b851f1fb21c7407a90650e8615ac89e43c387d6094408b872f1f7e3f643f085af0b46005c01485b30c86063440e825d10320f7430485ff078632fa1f5c1170b46005c01485b3030e0fac32185c10b9a1e0440e815d0cf6330a2e6c5cd02be056c3c545cd998218cc2e643eb84a2045c7ec872f0e3a1134390432f8482007c0148245037e44540e140f58ac6005c01481170bbe147c0c68de7075614642f480f50e5e0cbc3cf40f58ac6379c1d5801f0b560fc42d1801707b600a46ff80250bd61cfc051873501ea057c24083ea8bd7158c6f383910b6600a424d82090b5e009412e85eb0ada3e622f5c7af0f5217fc33c45e98e561e64197c67b0ada0cba2efcfb70e460fee33d811c865f158c7d48209022e005c01485b31f4a16342c7818d09360fec1c88de684a3168c00b81170012147c1ed8029031a16cc3218121003e028c33d823f04a20cbc0448e930eb50cbe11f8c0317ce3a4460784a91039094600b8029031a168c2d986430ec2205441c815f065d00260908017003e028c33d85af0b56168c12085b3047e164424085c5054a002412885df0f91094617a88008013002412845e78ada007c0128f0f0bcb08c41d881188b83045c2e0876a8bbf186c15941178cf6045a159d19117fe34ac1438d18822f045c2928591048208fc68f8d2d0512186c6b441178bbe1f0c08b877d0a4a19ec2d5801f1ac61fcc3e88f9f0fa60fc426a8d54822f177c159867b0a4a158c090801f004a01b43cb81170bc3040464a45df8702149433d85d78bee)) (q (ReplayFast.packedGroup 6 0x1b541f846d382ee087c89486d28dab116436a46eb840a1b9e1dd83bd0a9e14b236ac06d0e921b5484087b88dab01b479b912910463c8442e8177043e1b4e7fb838b01b6429409b802d0712148c368ce0104591b3e1d880e104591b361db83bd0aaa18cc25543f180da0fc43ba854f00da15d43ba46cb886a0ebc2b3822d1be206c429d823f07da1af221ac10b20110fc622c83f100da1e4c21a885c8d7b018c732443580da10d483287b8886b01b42b384350c9220bc1d786bd0e9209740c0816f0d8a08b46f8900902821b1e29d83ec8d8b042c22346bd80da192441783af077a0ee41dd84e1032208b407d90c5108d10d6036856710aa1af421a87488d7b01b48a286b79fc21fda21ac46f0ab201b41db83bb1fc21fdc21a82a287e3155424e84d107e11ad6057882287e30fc4036852716c11ace2aa84ac8d5b19ec144469588c208a2344c421008119c62b18fea886b02e421a462d81120792314cf3720f61db2223c10700c6097221bc56b0c590b26035802d07a6131a036c06d1fa601b43388487059210dc2b08ffd0d12111c34a86ad093a18a2356c689090e10dc2b08ffd05921a547ec87b08d13174421bc487059210dc3c486890f5615b4019906f109900ce28f80328d130b2421b86890f111a5634a8689840a0ef41dd855d0a5919c603684370ed21584164874f04060ef41dd8fb7078a147c34485570a590b2621b82c90ed2453c1d4875d1f6e147c2f4cf210ed90b26164844789ee3eda164cfd90ac6121c7fe84370aa60b2442884470f550b262b1848701ce097433d90010591154e243869080db01b42a9867b0a32147c2f445538ac20f14036851900da13dc29285530e3e1c9422387448aa701b4292867b090242041dc87a50ea602242398dcd1e16314a036c55300da19ec338868f89021642338c437106a1cf43b488510ce2157c42684fb0d5919c621b867b051219c2036c4370aa601b42b585c10e7a19c684087aa80db15ac33d85c10ed201b40d4853109dd154e2a9856d086e19ec2e0811d106a1e2433888510d1e14242e9884c8d1f10dc39e8835011207243474671886e15b42e0873d106a022433d81c90a061a3a2a9c4370ce21cdc39e87250b8215ac2a987448ce310dc33885df106919c60e48437011211cc84087ab09021704338856b0a061ed2347c3b707721a3a338c3b7077219c2358c0070a8d19c66268dc90ce236f2356c3b7077235346a086a787d238cc2cd801107b11a861ec857c8d371a0c7be917a8d1f315c6e286711ba510de34d84370d1e121c2ac850d0f4a1a84392468f8d1e39fa2a9c503088d10de34d85530d5a3fdc71680b9076e1a9c3d2879b08d610da356c6ad0ef61a9e10286a68d5b1564354c3bd0776080c29646a18d361a8484087528d43022433d81210d421a9e1de85ea8d430edc1dc8bb9175619c456f469b8ada154c2af868f1fd51a5e1d58deb01b2379c07482648aa7154c34784270cf60edc1dc8dc51ba60f5c1ea80111ea9154e2a986970d3613ec28486a10ada1a3c33d811d0b1a14c4353905d0e8a3a6c38f46a78e9e3a6c3c7469b8d421cdc33d868f023a41743c246978aa61a3c34b8fb70e811a5e347905d07f61e322a9c6970aa61ec43478fb70d35154e35383bb077a1aa410285530a591aa62b187a509f619ec7d487b48d4f1a9c101855307e11a9e2a983bd07761dec351c2050a591a863478fb68d3742043a046978cf61a3c6b146958f1e111c3a746298ef618a43a946918cf616aa344c6890f611a3e28f8519084e19ec2f4c3b7077235542f48d488d1313dc34485250ed91a26223851910b119c6025863780ea028a2f4c5e907ad18a683787b08bcf17ec30f41bb860e06ea2e8c561078916ae2b685630b1d14f610283bd077616c2288c1831bdd143610283f0888f0ef41dc819709c110be2b784ec8857038411a4407880e371c1fc8dd4880f10442028dba87e30eec1de852c87db08fc79580b6879b059c11f43598ada0504118434d888e174218dc1a7201e07dc083810b00d50b4e1688214856b15341ac42af89b2135467e41f383e62a3209dc13b058e02da0c3c02d030e063406c913885470eac11042978726384a144c52500d90a1e143828911ee058c4a4428982b6057c4cf4287931a24ec0ae8a88849b0c74731824c826704cc8794009801218a213ec009080d09de004850c84df002415a4265801214f2005c00900150906004831a847f002428840e38012038a11cc009054507b600482968337002413e4189801209da0abc00904dd05060048264826f002411c4115801207b207ac009033503860048156814f002407040a18012029a049c009012501ae004806a80cf002403340638012018a02dc00900b501060048040805b00240164029843608741c4801f8a5e08c2004c00905fa0bdc3e0801f001218dc09b860f0c2a03d200fc01f005200240a0861b055d007e05080290b56090400f8d9908be38c46ca40a18052028400480fb050e050408a40a1805206241578619014106260148009047e050409b8c97051232ac30c8188850f00a4157861b05a60d34143846117c50d3611f8461192d0abe120823f055d0b4e120823f1b3234541438c50855f30741578d9f050e3162157c295051230a208ac4611ab503d6120823f022900a607a86190c3a090411f8029022b) (ReplayFast.packedGroup 6 0x1a2c1038386895b10ec53f43138cee19cc295831288770f3c10c415786da0da450840239f0e0ea418383751fa23f740118157085f038481743bd85e224d21dbc5f71c850496092857e86b30c1c7dd43218ac63e446f3804d04c90a8633d8fa484cb0ebc1ac80b11dc1093e1d3824f060e0a8210cc321113e0edc4788219111a158c1de88bb075637ac6f380e901b2099446443c58ac61ab21dec321113e0edc4788219111a158c7f083c511d1086610c83b711e2181447485610642227c24083bd10f2149473843bd876e23c430288e90642227c2b6906f11da0eee28f85c087731b3c06d81368433086445d43b78a9e15dc23888e2869718ac371432186422322195c20506960e1a0b2c54d02c90c86190822b0cf623c2190c22b11e208a417888bb1fc223a423084811abd08ae34a843c84330bc446441e18aca038c1e986d680db17541ea4005800a15743548005800a01b40f087b9043214f442e41e180da001410c885d0f260ee40f0821d1e2a086c297885507561fdc19080c90e9200f440741e180da00143c983b9043221740f0832b07120e54110852f0a663c84411817502da05fc3ba83b709fa08ac43180b701250cae0368005043221743c983b91e42208c1d4816d02fe08842978df106561bbc3a443b9800a01b410c885d0f261554195874901ce1bea1dbc3b9045d0cae036800504321ad2190c5550de9086603680050f26159c10c83210e92087412e88550de61aca190c06d000a1e4c10c832b0f72078427b83210eea087c1c5838907563fdc85287f71fc2215489480db063a04dc3684321800a01b40f080af10460c8421d8862864301b400287930ace086419587b906d2078427b90ff0922407431583208657001403683bd040a0cac2f5885486570864002806d0f26420412e8748843301b400282190f721e4c1958177030605bc1db86f30a190ede03680050eea1e4c073831d01de1d241db82f5101d086603680050f260cac10c818302ee06040b781e109ee09f44318649105e0ee4804831d030e1adc42a43b980da0384407427d84320604223827d014e01ec21743b780da1fdc41183b90fb23a3c04382491a2601d45fe432b80da00141958855076e1ee41dd880e8877140c42343bb800a01b43c9818102de03841d8902f046a218c324882f028208b211ac56f012608d21dbc06d000a203c84082f70e910cae03680050f26159c19585ff05461fda195c5590ced00162a780050aee11c43c2431d81b603ac016400583c20edc1dd800509f20cac21d84ad109a41ec71681770dce206c5a98b191cd60f9418e8b46895b153c002843b09fe12b47168ff701721bd43f344ad800a13fc27c883a893b087c7fb838b0712037c06984ac8877140427f87628657001428084f909fe18a42a786e710761d8c6f683b716a639ac5a3817716320cac40b400d84ba039c2b4912902ce1b1a002c6e70876001442c8505108100163b883b716a60034002849d20f638b40bb881f0fe239ac58c8b4707ca092434f443b8a1621021ddc3bb0a9e10ec8a890be88770eec0f084f708761b340d4900b201a00a41c483b109e201ec08c80b104421b562988e9a8d9b141437382050f491a8e0ba8d9d1fca08fc0d6809903f100a6014900d02e6059c377443b88760eea2f4c4710aed10ee2a7843b0a1a1ec221dd00b076220221ddc1e109ee10ec28583bb0a0e142c41d43bb8a9e0ef41dd86a30922159c2a786750c5613240c087a5092215bc7cd8447016a024a223c56f0922159c104822f1be20e9404983991d9d10ee21d8769088e3f843ac4447879e0bec38f443b879e1c7c8a7838907521d7437587530ade43ec6f884470bd1078622c81e087e30eac7dc40298352402c806802907260e240858de7229608fa0f0c43b07e20782359c06d01ca1b5433b41e180da218c0f086b30f7215bc3668823202220bc1b184ab0ee91b36036836906be1dd46fc882e83c301b40f087b90d6708a403681010e920bdc40741e18d9a05442b7806d0d6621740bb877503c2064485346b3876e0ef435946cd80da1b3442e85551e42208c1d480af20b2086c3a485690df719dc07288550dab17fc3fb46cd8922159c03690ff0a2a39ec315901d10460c864178675060614ac379838721420c8433982cf0fed12ae0d4851d02ea135a24cc499036605b478c443b80da1e4c2a784aa87e30fc421d84ab80da15d43c9443b87e201b42a7879287e30fc436a84ab0d9a1bcc03683b707761d2442a86fb0fee17fc064843a8df701b471686b590ba01b479086b48d9b1bcc2ba44ab8daa0fc4255821f1fee0e2c1c480df01a612b436686f380da153c2ac88548d9b01b41de83bb0aea1a8c3dc44e1834206ac11f44ada14a1bbc09b822c89570fc436a86f3095615242a78e030d9912ae255816702e605441db83bd095a13821d0c6ef074113863d886f10c92209a255c3bd077212ac3d886fb0052064427044ab8df63f9410d83ab076e0ef4255863310363f843f146fb8172037c06980e50df604dc2a288070fbe1bd61db83bb0de91bee3cd8fe10f551bd62ff843a8de70fc410283bd07761bcc70185490a591bce22c86cd80da1b3236ac3f100da15a436a90671c061164366c85d0d9a208a363c22107121bbc11683a5034a1b1c09b46ef82161bba378d00f086a1bbe083802c8dab))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c068800306fe171406e8d630cd217dc20988c321ce141488288da81db18f42f9866a81bb03441628003030e0dfc6ce80ed023603740d681ff050301d4881418786fe06a480682f90a19000e16280d1079e0e9c264811b030e12442b2863f0dc6190479786e905f205c400380a9114603740018281182221b404688c280070c1c1ba81bd067213c40018356850312441d990e705ba0cd4192830b00fe14fc72185ef05010b7631f865b05b9061e1e7818708b2153c33a88c70a0e129c6f28866899303441e782c50d321acc8a38d62858b0b141e780d109920dfc2b886690bee0f0c8738489220a1ad46af44c981a20b141bf82a6858b0f3c06882c50de618fc33283b706ea439c0548d91076a228a162c3cf01a20b1437942dd85660cb416e853709910b161db863f09220c2c1d380a911460b148738f5f060e0dd427583390a5e3622162c6b70be617bc32d8041066a0b146c485330bf10ede1be83b68de70f3c36c46b79c86364415946b3a022451c17c80a921ce302469488a305160a3c69a865b1ac1094e6b08d410b923532076c3a704a603b40bc86b28d6b235c23b88d88bf3182c2f785f8854f186415383e48c83190435b407f892213ac03f8eae8d3315bc10585150c7e1244371917d0dd2001c37984c08c4b15448c740d1830e0f3c21e86fb0dea153c35a87010596378c11482151bca0194056816102b211b423880d10e66189434c470188e2226235ac3cf087a061c35a46ff8922145480e46b58dea1bec80d84710d6a21cc37ec1a921711bee23888868deb11c446746f38846024c85c46eb8c3a358a321c6430cc11b9e23b85768dcb142c2ba46e193d2141c48346b5910e23843f988ce81bb1ad406e802c8d9b414c445887702b6234a2c9c1bd036a00b20c3c6e1079e37b42a783ab0dce1b942b390710d76164c6f381870756164c83886bb0a2a15d437581bd09e21b347178e151186142c43646eb8dd61bcc46b850b10e11bce11386d10aed1bae44c850b10d11b962a786e48827104c717813c8dcb15d4372857708ee238479088ce8dcf09f41e7854f0b6e451c2ba46e591ce141446f46e19cf60f3c30a86d9a28e11620ddc37503751b5e23688e68da311b443a46cd89e21b1c03d836505451aee35d8dca8d8f14c47ab45f98bf2010235dcfc3217d0d6e183835a8d6b1ad401644218842115a35cc00121d906766df82e5033a36d2359ceed073642a42b9442b81b21aca203c3b108550efe20383be8d6f0f448be46b580863c0a359c0e901250d4629980b6855b0c341a841af835e0ab20d1c1ad03450d9606c83648d530f7c278469f8a9a15da34bc5070ae91a3e0518e5100de08ba346c56f076237c411881b301c11a2e31989ee8d0f18cc1f245c5892215942e241a3834600b2340c1a302ce07ea30ad0f902ea36747f280d9005a06b426bc51d09ad09f61d585670a2a0a8c13e8de68bd7036405b8533054516de28e8207201a06a488184f31d3601ec298802d01620a8a286c51d095b07fc0fd8047219d063600e80110319125e13a8e14877318546af436581d200b2182c3751eb10b061d882c10756081c13586cf01c204dc24b8df084d7067c0b3826a859b012c1004085810a0ee4166830504320d942ae905d1bd20bc45274365843212b41788364895b0f144d38fe105e225ea182c5250bbd0b361dc8085059a0864292867b0d1e0c12166c3b9010a26241e282cc887715542ac8ab482f705ec0fd43b9843210ec1dc908113f10ee621d84ad010a086443080af152e3c8455d83b9135e080c2ae8de920c238146fe80bb062a00143438386877338b410f8ff714aa0e2c7f090a5157244a41dc43bd8d9e14e40b38f16840f0eac89a40f58a1a17aa05ec10113a502160428219017a24d407a9081121903d6103894f041615b4178892720d623ec07a86df0b5224f407d81111e42254c35e86e11295081e7f083bd124d02160428207017a16dc10c8481210219ec10c89eb011211cc629864b85ea02a22dbc0bd0ba2021215fc6010c420afa042c64b040e086405e808506cb0d947f0908113e10d9684089c4810b086404283650aba37a482e8a4e810b086433d85a901f616ac234861b0c2a0bb40978d691ada34b40448087010a16dc773467f83860aec0a48eb48cfb16fc2bfc6350e1615fa325c2f1040d18b62b18696840f086405e82070ba242044e946078c020afe37e8606840f081c05e4005800a0afa122c0050489003e002800e8c5300143464625800a19f2303c0050d7117ae00286d88aff001435d453d800a19fa286c0050d1513f60028680840f081c53b8fe114690d964d38fe112f5081e1038219060b417453b42d185860502103c207059b19ec10c811b0bc2274a103c67b043226242b183ab023a0c846f384f714d229c40a883630c5905561d5832081ff178c33040ef8c0e03bc7e740fd9efa1a0c75a40c187520c8205ec2190876255c25682f114aa02f42398ab2817b02bc54b8861040e14ac05e85fd0182021c17a8a2881830014097836501fa03fc06082d1070e18941828fda817b00140578a9710c219cc05e83130c5e18c436c84fd000a0e141b4812f06ca03fc06082cd0d16055418f4207800a02bc54b88610cee19d42fe862f0d761b64372864b0606081c27ec0891565081e002812f06ca03f407f80c105a2) (q (ReplayFast.packedGroup 6 0x27474a410b804e12ac0f0800d12fe15441018485201614748068393021629746f28af50aee128422d852c83c3009c49582d103c225fc182835914bd0c1601384ab0a9e0af434b8a5c83c3009c49582d103c20c2422c41e1822e29740c4c56521ad010e1f88f97040e059c29980428217042c08390a500d6078437740278956009c27e8709031200642468305131112362da870505f600642da81890a1a0854101901f0e161814214848d14651c2e3248a648e130b4449882fb1fea247a27ec5c50005009e25584fd0b8a1c241bf832f004e2622384c5c500320bec3798af50e0a13e4383c64914cd1c160c78a7a89fb12ac19784fd11ea0cbc381c4590a16260a27ec4fd15ea0c26184869d12690c26280850b14e105361848171029a1b8a27ecaf51bca054435c82c284c7154427e82630ced009e01383048de70dfc010817d0a4637ec04f8f468b8b14742e241899c063f9406f80d30311171637981790de606a404e81f889df19244b944ab89de109c25583cf0a9e1c0a255c3cf06fe12ac0428649004e2302255c8b10956220c30288c50b8a063c46347038bd615d433a84ff0c56192412588d68df70e0417f46e99e6e45747f246b98c7e444234ec4ff125d13be2778635879e21b2277c54f203e19d42df8575022e142c31086350e0a1ffc29e44278a9e463c45f431386060c4c86e431f8aba40e484c821485931594164426f84de1b2c0714313a24e0e1a16dc48522850b5e7478258819f0684858400585ee298417b82fb146e033c17b82fd000a282215ec6c509dd001617b83671e42092437d8485084e04844058a7d0aca001416b8a6b057a029c49b844d13150b5e1818649063e4372002c5fb00090af66fc900f026a3f3a067c2f705fa282417b82fb146e0bdc17d86fb090a0bf421381211016275400285fb0dd20bdc37d848505fa1ae4114400586ce0c4c16b82db0ce640e415e8039000a1a74067431f863e415453f468988a639141e886888df70bdc17d8a3705ee3f8453c46f587163c7a0a7c38b029d071e00a8011038d0b6e16d8a6083a732ec65781d317cd0e861d089c68de740346ce86ee831304dc298852f046208bc1c9810b0dde06240a746eb83ee027c69c46e99cd6450235cc6b914111b2e186816b1f811ae623091788d331214071831a8b8f11a40a1445784b63a521d0c249136d0966735825908ad0c6e229845507a6108c01640e5813e0ddc18d404381ca1bbc1d081a50085156e0b9821c89fb156c10a44db8a463fdc0bb84e103f508f604c802c811f13f4047423b847608f41c343e78ac618221f1c3e705e20f8a1b0c4db06c238ea26dc91306ce24e21f1c93107c60f9c26d867b0b8e2404436905d11ea158c1d583211f5224b432dc6490109171e840886c89b70bec1f3c3e309b60bdc1f3892310ea0bd448b85c720d623e22e3c67b10ea171c48485ab0b5211a407d90bd128d171e840887487cf0bdc7f0886b0cf6420482e88ff11e6158c7d4844f1c6624841f380848aff44cc8c3453f875241640b68537847e088226dc9310ab2392448f43e3926e2544178892907c624fc05782f710f50f8e17a891d04920bdc86f887a872b13ec87e400f828e003a126c5c7049906660cc819713c105761ca86ee82b7056c4c7815f1349056e0ad815d151d03d61f180f485a3153c0b2800305c20b42198c6470afd0b462ba850b1555029e21a86cb020e029c35e80630716037c11f81411f81092e1d3820b075e0dd41838fd104960ce41688330898b06640cb8896896f197432d8c24870b0b1c35c42d185a212da1acc50108b10b5e12482d7070a0c7a195c37506b10c163248980854f136c296425586560b4c81c400382ca000c35a85370879000e0b286b50dd2095418280030a7e11ec262425582ca0c1412a81170d3109560b280030a7e39ec28a825505ea0e0c1538d3a860b0c140b286b50dd3153c2ba8507231e239a182c1650d6a124428a901d0a9e15dc23a84610452226a12ac3690dd106d61d6820907520dd4120830706160c140de8ec7008206d408a911704aa00b419c82c706611a66550822713dd13162b783b10922159c73d851521fe1314279807f03023c7400480e10cce0b1c7f6838280071ad40b28003079e2222001c6b502ca000c34c8af48c07154430185748dd30d8c54146b9875a398235bc87d019a2242086c109021a00b235ac2f70a7d1ace7f089728d33142c4ce88df200e2912349c0c91e451a163758d568c83240428589cc85870b0c285850714dd061e0c380c7019225ba0c3c6931105010e02181868c0715442e6433186621ae22fcc5631fbd00de27c80368bd7000c042413380de04ca120c3ad0481091611d8244828b0a4c0a240958392025229fc165087a11c4536453788ea21d2286c5510a9a2612277c5670ade111c06f83a486a315bc24c835101be034c3778093045d0d462b78499072a0e8404986ef06a1133e2678230872b0ea40bf821a86a337c41ca8351074913b62978eb689d7124426484a7014513260258047098d129e038807509d90ece0da860285bb0b7427743258d0a0c9414690e8864b34641428d2a85bb3da427541d983a22f9a0e2c1c517ce30040ec8c08858b03cc7e342c39266141449741bd84ea06f41ab4187805a0d9405b40dd858617aa068c61d180d000e17883c1058a) (ReplayFast.packedGroup 6 0xf3c17b887280470c4400784590a02141c285810920f6008c1138aaf036a2a6a011c0230585042622c850b0a0e140427b8311001e04243018227133e18fc0a6811f0aca0c2c4ca908106ea090444381bd00ce1a62084c0230a02142c2a78311001e0b0c084811f85ee0212084c6b902a2084c4ae40d7875a09d41ad40b7858e042421180d7016d04562b48e8b047103c6120863d0c720454040c11f00ce3d8a011c311001e0bc401180258622003c17b80608047008c188800f0c7e0ec410582f501020dd40c2823501e21c4c17682eb065241ec01240f18622003c1d8822d0622003c01183b10c7e0bdc0408375030a08d417a8f43211205c40a681c300fa03c47a380250306428c1774025804a0ba2078c5650996060c078417180460c4400783b10c7e0bdc0408375030a0bd47a182352112197432f81711e8e12ec85182ef00fa07b413382e882e30c4400780230102197c32e83b10c7e0bdc1ba8185046a0bd47a18f8f2112159407883bf03060a2c2668495038601f4015827908d210f2040c2f50c7e0ec40b883b50482096c0708df1083e109c1dc80810c321992213c6130c1e198a20fc61d0c36198a1dac63f05ea05c41d88185046a038420f41718aca12540b8814d076a133220fc3b1045a0ec431f818505ea422420f8f47076a42b40a6802d00fa0bba20fd08907620bdc0c2856520f603c60788df10a7609ea0c2c56507a6061471084cd0b9e43d21dcc53b09da309c85d425b8aca0f4c0c2825b099a124c03342e98516116427f82e8876b3d1c25d833c85d3246c4b5850b15e90a2e2868a1e846b18fc1d8820b0ade14540a6800701c208d4720425b87a60614887854080470c4400782f70046018616884990879008e188800f05ee0c4400782f5015201841ba80230ae2096c2b780850a4e107c6b1425b80460c4400780610762082c6f882ed05d6096c19483b484f33f8c30f42678762082c6088d69051e0a546968d1f05d20ca212dc45d122a15e2030c311001e008c054857100c20214293849f1ac501866088d3b076215bc6f882ed1a5a0a2c03082671bea1bb422e8d5f0772186c6b68ea71ad1008e188800f05e211ec1d48427010a008c30e86190c26115c342841f211e1974188800f00463e1c21383b1000e096c25b811102260bac13c425b87d238742cd825b184912de188800f205e194432e8427010a3e1c1d884e91e8e12dc0f6807d03e216d414a8dcf0d2b137c68545b597f2137c623441f89f2140420f44578622003c23d83a9211e0c44007847b05e2186421385710b6a1a143338f870c7a115a342c5710d0916d621385268a1b192450a447b8c320c44007850d03760c1c1ba8fdd05e20ec430e8613219211ec8778e9505da3d1c274c4ed1be111ee2b884e90a4e11ea24fc501093d143630c8311001e0bc428680a907621a5430e86130b6a190484480f108a63f3c7a38df105da0aca34ac5710a1a1a162a784e90ae9190611682311d063f3a2dac5cf046216be7e7805109d91436188800f0762082c2b7868d1be2187430c861305da0bac2d7850d21de0ca415945af8266432a286c45d180e35646ad8d271cba3a9a011c3070762082c1d4802309fb3b1c08a44ab8ca60cf20ecc1cd03b1127e27c84ff1291126623a86d088f71a1422ec57108ea3c1c4544235884608d2061c4910185109e1d884991f0e03848178234883f19244a143f19b3a05d47f280d301be08fc0d1809903ed0ede28a8c8e866317bc033430582a21ae2161c6e10a0a142c485400f801e0084213400f85f60084515802713921fec16181c90a9e0c144bf8de304520cc452f8037001d0cc60138021139228ac182897f0a9e0b0c12a841314ad0c1601083051fc2296a182c021004e27242a7820505860f3c45f906714ba10f41f28575093e08a422e85b082fb1a540f7406589b2378a010c2c3004205f417d8065074e0c1419883b7060e16bc4c38125118d0ede1e788c0866319242f54305874e05d4182847b06750c162a785eb0c92463c460406585f601920bec027058600841d3854f0f3a05f44e8863f1f62272c80f86750b7e0cc20bec2db20d20fc2032c0370bd5008616180650a4600840be83b71e8d019620f82c306fe128403284ab14f61924533830709c20c144c344e1860e0ea40ba8fe509c21baa255c03708b2141453840658a9e14743518065095628cc4c3825514cd12ae22c8505031e260a250c4a109550946128808489570f3c46344a188b214141e788c2891b118c296441f804e0b0c16d841f0de6274220fc0270a9e0b0c20f825113a5107e28e86a307e3063c4ad42db879e224a032c2fd0785003e032800f04250b0e161892b08b2142c52c42c3804e0b6c16188f50aa22404092886d05f6247c12a892d06130c1c1ba83059f260e2419542db804e0b0c12986030e050b0e83d82a785861162129c64108b1092e1d7837b1f79029e05386c502de08b484e814283c3094c68b410ba1ca461a03cc0792011033e31f824a808716fc3034027804e033c52d81e10956042c4bf80431fea28aa085c0270216297c1018027019e296c2a681e10c92295c807846d083e03ec15384668217009c0678a5b03c206a480680fb08da107c23383df2205033e013810b14be12ac0f082fb0c92295c1d781a706f610d417e80cf06ae280416d86f11d7e))) (q (q (ReplayFast.packedGroup 6 0x11a42bb40e39e42270a05bc021009e419c8a7838d04ba059c89480e7090a02c408689d11e42003a058cf03047a050a04dc7010aed01de2368a3a80d70684365404f8042013c0358551013602c4092807703dd02c68c78890813701ac0be806b200e0084035804f003e22542a882031bca19d418a831e80d7013c1158021079e21f2027c04f02fa01aa04cc5510bd101ae17b898300a711c421e404f80420bdc02785510aee11c44e6404f8042256a014c37b035607f2012c2f713a100860148021004a1bf40424021879e00a40108177004a013c291813d0c9222ca027c099004200a4012817709a2007c2b88523027a026c027864900d5013e2918ff70326087c1c48177091238cc04e85391be202c47518e7703360144027838100a6345432a824903b622a204ec52302ee159c74c84c70c76457a04dc6491199026601486d3004304ec21e8475004a008421e846d111100861e7802080ef11c445a4021887a00a42918469004a192403581a7075e403c1bd830f004212b41ab827300cd01ae23888d680d308c411685390226044403582c903f207ec00a85dc807b1b3c0b581fa804b00f403482f7004a00a4291805914ca1814516402580d200f4014849d0a460164012406980521bf401e864905ee12744c4806904c6293a034c551023e085430280b914ee15dc08780690b8d01661bd8098807b00a4291809b00b2007c2a7803d0bd229c202cc0290a46007c01e8059090a192453184ff08e2355a02cc5651bf2403c21a81a701ca14ec083826f0d960b5c016806b013a438a01ec565007a151403480b700ee14ec0d2819f026e07a407183d300b20bcc12c409b89223a6a03bc03d0a8a02dc29c81a5033e0b22014c3cf00ee026c01488c680ef0f3c014809b00ee03e40a7c8b91fc2239a04dc14f01350246806900b071242442988090829f00a409c80370109027e6fc81a706f6027c29781732256087209ec37b224503e689480f9033e10bc09b40f987621b3c118816704d614e40a740d584420c7437d912c813f37e40d383bc805301dc07c809f005229ec06a809f0e0d03e603b809f013503566fc8435075e0dec2978fbd07160c3429b409f807a1514087852f0a7606940cf823f07da156c0164077813e035403b8185030601de06a862502f201dc06a809f003e22e4469818f11b60ec407c82ed0279063e1018303063d05e603b8179010906168038a328307027c03b88c682f3035409dc55104062bd42bb845b09a614b206ac09f00ee03544c381a911160ec407c80fb08ea463c2bc852909ee1aa423340d5813e26ac03b888b003e2644324899906f6261c0d3835713560354742896908ea0d9c1578578813f063c04f854b00ee463c44140d586ee09b204fc54b027201dc1284099875e026203bc13b01aa027c51980771fc229d203bc37b090a01dc6fc853b0a5e069c21a86f101c6027475884508277027c06a813b02f2047e8058393035240342a8821315ea054427b8fe7023e07e20bcc70714f504ee04f898701ab027c09c8069021e035409d85510aee11a40a180b9042904ee4cc86491355047e04e86ee813f0bdc04dc687004d02660d381ff1f7a027418686f080ef0c341254021846216bc320401f86220084011801f05ea166200fc2f7003e02642a78077010a00dc2bb8475113901de00f8099004604ec2a7809b00ee463c8ad889a8137008c00f813b01320dfc28e854f0136463c155843c8133008c09d81750752047c7f280d301be0dfc0bc809f013209fc69c4179a10a07da08fc13b0046435417a8023027605c41bf8179010a41e40c18f870aea13dc33a862b023e35da0c1c57509f22a8415a88da80ef14741bf8d9d02ea0ea403b41798276008c0ba8de30322135a03bcf870ad2447c11183930736036c18e81a300ee07f403982ee82e305d41d48209060e0eb427e833a813736740ba83a91f0e15a411180db063a068c04d416986e6138204dc09b03f904ee09d83cf02d20bdc440416985ee0f3c09d818f117104ee2a78575003e04ec0b489610a0a25720b4c13b079e007c0c782f7113904ee1e7813b02d20bdc445416982760f3c17b8505110d04ee1e7802306fe153c0c782f704aa42bc46d41098d26257c4e040a1841e0e1200fc2f7003d01a62a2803d0a76043c04e813b026d007e1d88311004601a479b8fe502ea380c805852f003e37c473b8ea3009e454c1bf915d0402193c3298d491a3e35a474a8f8f0b923552034c02300320bd4011818302d20f041d8900b010a0dfc2cc854f02e218f40508f8b1a76358c68f84f902120a4c1428d6900d234b20b4c16902f206d2050c31100460ec480580850b320f040c1837f0c7a19347c580a1030a05a40dac1e70d9d061618880230762402c042837f03060f042cc864d0c7a3e2c050854f03f615cc0cf80e10c3a0bbc7938e1d0aea13e426a81091a9e0a4c69840a180963c2c0508d351ac2345c14981e0814313fc050418385ea008c1d8900b06fe16642a78183064608040bc811f21a234ec6088d631a3e0a448b9418380460ec42a7837f04160c8c10081ff02d205e41998327034a03840168df1058e39ca050c4f9014105c619e8049023f3d3c3334109a31e22b2050c8e1133e41ac52340258d66265a011c0230049020618383750482020405040238622003c011854f0bd2) (ReplayFast.packedGroup 6 0x2442b480d4812300f40108085012202b601e8021010a147407e8177043e3fdc6e580ad0716014406d80f9021e068c14040fd800642044ee8f2113ed03e689481f91e2a036c0d140e38ace05dc2488ff70a2e132435d868103f606b418e40dd800628f47908a52815f11247be409d8006292c546809b153d00f6178803c80f315ac338403d804202142db811b00420214103851d01ba068c3638609004202142db83ab043e00f40134065800629ca01ed0810051009e001803d11a90086010802706fe01e4701852f0a9201941d88df122a21ba2032c07900423f9479b916f03260dfc013817102ea442402282f50149008601085250bbe0084292809d0ac601e4356867b015e01946b140af93763f844ec409d80421494268867b0bf2164429c8481013a03f403c80e301f2040c0578e331e160c640c98242820713ec6b140f99e42027a071cf21029d02be04f82571ac5027e5548fe1148d00860018021004e038c46a809f015e2a1204fc003013e42044ee40e380060b0407c8a3d1fc22a4a057c00320f22772010c0030042009c07180f9015e19244f240afa10202ba071c00305e2038c3248aa481c7000c7f08649148502be00180210c922372010c00306f6009c04f84d1015e0bc417a8021210226dc1d083671e4227dc29182d91afa13546bd913b1c65008600180af1e4223bc2918020815f009c04f80af05e202b684080ac815f000c47580af01c33f8445e40af800638b401e40ad8006271c7f089f2813719d4295831280f30bc4013c0791fe2009c45f856321021ab44e440798006009c03b88cb00d7000c05740619e1e08c4027c3892121009e01383c50006013c3248a6a809f009c6fc852f06f6403c0d383af014e0d5403c838b1cf2088201ecf2111dd009e013803d0a4a19ec2fc85910a72120404e80fd13a227341ca89ce807b009c014c00313a9009e01385230052000c84088ca805319ec2fc85910a72120404e40278286009c33d811b0bc1009e0018f2114f9008e00188ca80433fdc10f817700d60c740d581f900e61bd200fc5230079003e1c482308007000c010801e8007000c17b80270aa2463c013800f0052008c027811711a615941ac90d70109009e0148027110a153c2bb847d131900a60148459001e018404d80ad01c602140c480e30bd61fcc80d80e081c7140427f8021200e2482070d007124902b604d8459001e01843f980ad010a11340c48876815b13448a6409b879e1164007802710ce142c4434061801e018201ec37b007902661148de30476040a01ec1a702f600f2013c027009e000c04c809b05ee024c2a784590cea0b8427b862b010a3e6c24881b900c61b8a04dc00305ee0f3c115809a8133000c01382f7079e072436c4093822240ba01bc037080d014e1b580870492305460f865d1831009e1e78026806f03848178092804f009c014c2f70005009e007805310e500861788002801f02b4001c003001e009c010901b0e050086001804f0392003c1e78021090a026400181c9054d00860b28003806e00840148037004224d4001800f004e038c15e8f211265038e01b83cf0275008601081070bd500de01b810d079e220c15288c2806f043401b813d0c6900de08680e3006e24ca071c0211bda00dc071843c827704ec436416987660c72053c1a71e25026615e80a6801f08ac007810704a500a647a8099125d003e16d83cf02d200a40078883203621b20b4c3cf004217ac01484a1001e220c32488c11e1a148c1bd80651a6900a625083cf005221b40b2c54f0dca230a014c54f231e00841d585230ace05dc11185eb0c9223041bd806b06ca00a403985d882873c84463413d9c5a008209dc5eb0041008e011886e824b309426c8bf119f60a3c67a411f80e206fa08ace8f1f2a0872087c1a31fd200b203dce331f1e01ec116409d813a3fda086c3590219029e8a7838904ba039c053410d85ee003c08682f70456041c480410d8d6a121408782f70219043e17b810711ea1a7457a410d8d6a453c1c6838904ba039c26881071e420434781822d0286415c0238140821b1b14499410585ee2402056c2f10041023e056808e8207118c08281030a5a18a426e8623091d041e17d802081cb159418d40e388ea1b5a05bd07b022902c6834816880ef003c530404f83920b4201fc03f0499008601080b7016205941e788b6804301dc071854d0042013c05b80b1021a043c7ea8a4680ef038c2a6801f016e02c403b857681c7008400f80b1016e28ec027810d1e422932010c0b701c6153401086e71491008602780b70042038c2a69079020e03942ba84ff147d041e083810f88ee1a7a083c037148d038e01080b70162013c5279079006e29040728a4c804302dc05880211382038c15a889081c7013c01080b7020e2714010801f137602c4027810d01c5041e01080371386039432489bc816f02c4083801f0042013c11580b7021b05dc6e58e6500a21aea083c107004202c4090808521020ad42ca89e6820f041c11580b100423fd444d4107821a08ac02780b10042041a086c0b1003e153c0868fe115223f5455a410d9fc200dc17b8a74820f03947f089f10c922782072c37b09b502de7f083e50d162762058c22b01620f3c010809b8a9e026a058c04f229e0e3412e81672252039c05b854f016203ec11440b18162)) (q (ReplayFast.packedGroup 6 0x6244d0818f1fc2267483285d112b9098e13d89a104d223dc131817b03120a1c33d831b131a0dd469d836d05fa259a143c1890abe121c28f8e7120ca257213dc1890a32098c0bd901112ba15ac304853120e9098e0c4826312ba3e8c4c142699fa60622131c189044e3f4c47b4217a102221a01ecfbf1fe200f20ddc9a11f7e29220bdc17b042e098c2438fd31f6e147c33d89410b5606ea10bc8d704c619ec1348a99210212044ef85ab132a15746f4821684d3098c7f08a3f14c605ec316905d132905ee4ef817b2102235c7e98262842f28fc1788a6282f7277c4a0826302f6419454e85190452098c21b8a9b0ad6081483a848b08c616c20bdd08513bd058e1ec919707ad054e10882871c0903d612d80f51e4207ca07ac25b061e0d448378188819709a414686f6817f37f483790390c4219f201cc03901330bc4011403982f602640a78039089a0c140fb4039836a026401c814f02f60ebc808816306ea1b7405f82f5004502fe10c86450aba0a9c0b5836d1d0a418481c82131a62032c05f85fd02a603d20b1c099029e05ec22681f6813306d401c817b00460ec404c837b05ea05ac00f8df9201e0964297853b022604442ab801903ee0d9c12481631f4e085c14280b905ae3314176827b00aa0a5a04cc03900460a9409c8649043100e619d817b03fe1574011803905e206d40568255010a06bc15240398aba080c0fb87f320c2084c01c815901310cee0ff817b029e113411381f706120a92194c3290667060c035817b05ee04f2194c23506224204002817a860b01ac152814f060a089c0ff430580d60a9432480850ade008c36f8305050a3f8417881b4860b053c05b817b20de38141828258855b05c482e8176852f0504156802c80d3148c1d8806883970bd47118611052d07160e28002833333ac0e58cb8832b06540cc8aa2864f062c2588fa0838b062c0e24323834205dc3028170862b0b2c18a9035018a267213fc42d1dfe1b2413f431f8d4215f402a8dee86373c844cf4315819240d2189ceef0b1909ae1b1836904d503f62f785f301f9043e0de8369021d0c3e0878f2104b50b5616a824a8193031c064818e858f129416342f385e609b2185c26d04d61fcc12642f3a0ba099a177c1ef06ce0692175cd151b2e313c61142e5871240120cec2eb033a0b941e542db9f560b6a0ebccef039632f20cac199032a27c20e9c36d06c6285a0e7c1d3039e072c0eb8cec839f30240e78bee85d70674175840b07e63122175cc3f07fe36e2174c5331e3503e62ae80f885c33fc4197800284ef157410186750cee18c429e84150df241842458601085214b2112c141216200b20fec1fd089a0aaa0ddc99520de2a6a0b9c2770ada158c1e681730dde0e920c7c1bb11e6063c11289590ada19ec17041bb8376063c112895905d21b5435642e992f608944ac818f1f5e13ba0ddc1bb05d23c844bc42e98a3e063a170cfa5039206ec18882e912f106ee0c7867b031e08944ac856d1f4a25e40dd84ef12f61464112895912ea25bc09c88f30a12358a0ddc18f044a25642b68fa512e206ec1704225831e08944798fd321022202174c18b219908960e4818f0cf6063c479906512f63e7c4bc82e9110208940808519110223cc4ba80890a1230242bf8c8e85d30ba4832897a85d33ffc0c742e1831e15b44bd89790cf617444ba897707920b84324897306ea0ebc1839159046238942c542e19e4225c20c3c187018a26120eac0ab17de075465742db96362b1c0e58b3285ab3c8403b42d18c920a92164c33d01724492070c0e1021d0b1e20686db0d850b0e1d5862d1bd6379c21580d9031a0464787400380060f8a0f9c00303e50b060019130857b000c43042b5800620aa157c003121d0aae0018928854f000c3a342a580062372148c003146d0a3e00189368517000c4054285800623aa140c0030a1d09fe001847e84f3000c55d426f800629aa136c003133509ae0018a8484cf000c552426380062a7a12dc0031561096600188ee84af000c55b4253800627da128c00312a909360018aa68497000c53e424380062aca120c003135d08fe00187b6847b000c4f642358006258a115c00313e5087e00189e4840f000c4ee41ff800622820fec003147907ee0018a9283ef000c46a41ef800624fa0f6c003152907a60018a9683c3000c4ab41db800625120e1c00311f906f6001894c836b000c45e41ab8006271a0d4c00314a50696001891c8347000c50941a1800627fa0cfc003136d066e0018a18831f000c4be41898006268a0c2c0031351060e001899282fb000c4d6417b8006223a0bcc003144d05de001896c82e3000c511416b800622ba0b2c0031441053e001887a8287000c53c413d8006262a09dc003108904a60018aac822f000c472410f80062a32086c0031495041e008801d02520a8a081c5631c06024205ac2d5042d002e2b68ee1016a002a07ec66d0cde010207ccf490ce9038e2b19058800b000c00240e18006268c3f98ab081ab000c7e98004815b080c2ae8de30452137424640798042021428e8079004f000c0488021010a035447580ad004d03560018091007a0382056c51d02ee124410f8ff701f20e2c06d80e303d63f9c14082c8809f0084042900d009e402a048c021010a147403c8021010a147401e80ad201a402c09c91070712) (ReplayFast.packedGroup 6 0x5d61d782248017060400541078756041a0b9c40904fd059e0b38172820704840814091824202420b5c5cb1cad05a62ae841482cb157412a415586da0da41b18a0a82a7158c75a80471bfd053e2ae85cc8277024c8198fac80cb09ac032412582f23c840d141178aaa15740be41158a12002207bc4d50d2903d668384d91b9d03c62b583128113022400440ed88e6002206bc187019228c205bc071213a3bcc0df40a183f2073a04fc1af078502761f0800881334204103409380d6157409086750cee417431585fb03f641bc8308e0503da02e40a8856521ae15040048085078e022423985030835020607883750cf609ec07685a301010236046800880f3098c177406583b60d7c0f74063833a002201cc06b004500c61e480088047018c01c80650bea09642aa915100c601941ba80392226008c031806506ea00e41d483070672000405083ad053e09d40184065812600e403183a900f201940ba837f0a3a3cdc7f28e03040214c42978ea30396008a049c063007201e430a806480f30c14031c099007201e412c8567036a07dc013814f0046018c10c906503fe0b441d782f502d604541248009015201ec1f0808d182d01e679081f680c707dc0318f2104b1018e01181b50072124403c81911fc20a146f181ff037206cc049802d00c60f4c28a8e2680f306d47f08285217200e4013814f004607fc1138229054a03ec24b902f0d7a018c0b440658072008410c402b85ba19a2004c09d00ca002404f80d7137e3f844f38125013e035c4e682f5013e01e40048065016e062408180d7139a02744df80f501ee15fc7f089e70902241c4d9808706da04bc22f867b0252312c8a182ed0682176c01540f780120194081890705ea26cc05480870cf62f9207ac09f01ae01e404e89bf00123f844f38481139a019405b81890206241c230846505ea26cc05480872026314c62280b90c32184c71784531e8e0baa06bd08100f102de03c809f013a15746f49081137d01e604f809d00ca002445a8899040a230c03c81890aba02b412a808502f608a46f1856b01f6118c0c88e150a5a38bc27a407980ca002444c809d116a3f8446f8079119e3fc4439822702f63e1c0048ff120f602dc74582870b26035a03cc06500120c4403c88731e420384470409f813a0194004809f116a3f842e888de813f027404f8a2f01ea027403280090cf6174407b821718e103d604e80090ada158c22785a9022208e451c8f210542291a04fc00920d606240328fe10ada03d4042864902f6030408b8f210542027400485d1013d045e00485d1150d03d61f38008813b045c0c48ded0012045c0c4803d075603d404e806500060be4054813b141a0db404381532102275a0a9c3210706300209dc2f90012045c0c4803d00060eac04e8065027605ec1138649010a05544f385590cea39ec34d815282ab002401e80030c5a37ac05c842b1e1e03ec09580871405054e315800900ca021428880a9136627a4043867b0a32315c2518c428277002408b8189007a019417c80a900060274060908113660db404381298cf60dd461b41178aba0274108800900ca045c092c17b0c92005c0424117822e0e9c195411781ea0274004908120ba275c543856d1f5e0eec0a9410d86e2093a07ac0f5013a0024032810303121494086817b06f6043e33d80f8821b1fcc03280090c924174042856b0ba6170455440f581ea043417889cc821b420404e40f5801215b4032810d010a19240bd8155031215747d680f5021d043618880650012043408781890ac60b0a087c55d1f5a1fcc4a4410d801215b413e81890aba3eb407ac3bb00050386832828d1bc5027603282cb052e230a032c0651ffe0022032c0091f6e0bf40048065013a038400185d1120d0386004851f0cf6121c07a89b301c2287207ac009090e0db4004851f0cf634ec32f861f0bf640e433b81890aaa16ac4f440e18b560a2204ec09d0376419450f409d80ca0bdc49740659fa6002609d82bf022e01ac0708091037a043c092817b0c92090c2b780f500ca145403f82f1021a02747f0862b0252024c004412580ca0afc0f9811700d6038404881bd02760c3c37f8085021e0bd41788165015204340438fe104920a7409482990bc60b641308c130056014c32e84d5024a3e3c60b413b857e045c840823c81c303840c482bf20d6045a070c189057e07cc070844d037903860c4821302f60384209824281c30afc0c4855d022e01ac070864522a20afc0f98523021a084c0bd837b0276199479886670c1617bc2f9804120fa14cc13b4213857e07cc3f9825b0a46196c15f81f30fe6096c2ae81170922084c82e867502a20d2c09442d7889a02fa15fc2f700c90a9e28c8642852f0bc445a428d832210dc0424289a0de0622108cde920ba40e46fe85bf10660afa0ddc22720ca05ec12181bb031211341848a8a83770a242b1821105063efc1438311022a41940dd82490cf6347a144d06501090a1e1089065010a06ec5458fe1065e2aaa13dc53122fd07661f485a70b4a0762084c1090d6e226a0ecce33003600741f541cf839e000a0eac0ab03b20752134c53b0b19098e1b683690345085e18a90228313260c0c482170a3215ac2e0899d1fc20bc44ba4217842e0bc44c1421784c6063c0c48fe1133a158433d826911ee0a2410b895c84d3)))) (q (q (ReplayFast.packedGroup 6 0x940d380ac83db070c0128a7a834f41bc4c441858bda13042cd8185003638c20c7cc03039e302a0b4c18f02d207b40e78c32831f369461881ff1b5d05a661680f71b4d039e0f68d42816b34240f68d02806700c469f4025815a419401282f70066256c0569065006600147ec867b05ee134417d80e7016a26e42ff89ce804b02b4832803302d241bc0124169800a19ec243855f0b12147c29c8168820b197c25540ad800a061c29282f7020a061c00285190a3e24cc49a80ad11ea0b84790892a81cf120c12e80e7042104160198104830f3edc002416582ca061c0da8c4282cb312c0f68dba819b358c0b281bb1aa900ce0d3818f000a15b417b82fb090e3f4c019800303ea41bc51980cd14e907d600284870ada19ec2c78549042a063a0f1c3191e1d069e1028004831f001417d81a70aa6063a0d3c0050ba2001433d81a683873ffc00241a7800a121c2d582f71fc226120c2c59d07a210920aec15d180d060e60481b9180905e66058179181105f610b817d1a86061c6a7417d839e06cc69e402b8a5e14c4015413d9a6234bc0ce8d36814f04f40fa80a7066505660028038814f00140118159030609b48088241014e070c1b483af004605f40c881cb0112078a0bec22d01f60224076812e814f3c840be818304da0dec29180a70c56434a053c18304da069c1d7901104820dec1aa83011e4205f429180a71fc2061418882cb0cea19cc2958387027a0b3c74282f505b207c20c1c183046b0014011418382b201ac0c1835f013618ac790817d1fc206142b28649027a09041d8856f0dfa145424884ce844b024c0c142179a9634fc0ce8d588427314c0d78dcc842315842c782e90b223f3c70f80550161081e32380439bfa40e48358042840b19ec2d6419fa102067a0fdc46f03f507d6178818e83d701ac04841e9834210e40b841e185e21b3c34682ba835706ac26c84df194106ae6408c7e83533c1432e85aa834b0f9c2e741a39a6234cc0da8c008313316c0fc8c4282f307e4601416598ae316c0dc8c4a816702cc0b28201037605ec64d86af193d059664e81ff035e32a43578ca081673db4706859b1c6202cc65481bd194102ce0dd817b194500860108084811f02cc047415d9ab207fc69f414781de051a0a6cc8b037a32420a3cc031816067460241359a8e354c0ce8d6682530e0402b412382c20154166410397de137c60240ef81de350c0d78d4e81df06f40ff8d3c811f1104212405f828e017c091808e818700441ed409f9abe35240e78187013e35a205ac6770aaa10ec83280188163147c7e6408b811602240d240818ac600847da808480330064129867b0bee02044f78481002e27d432489e306f2198c31585e70ce5006600c89ef01033f84058401984a619ec00c40538c32302a00cc025113a094c00c8103121626d40438481002e27d432489e300a641b407789c313a202044ed91430492307c8868f2680a7009444e89b504a60064081890b002e27d432489e306da021c24084f703ca02a40a881292142276c8a18053138500664b0855d003222746f480b193860bc44e8401984a600643d682d680333f4c48540058162001400c82f70286155472440b185f60bdc1484005800a006417b80b1051e41bc197813c81630bec24282f705fa00640028f37027a0a442aa8e050cee05441bf82d30cee19d42fd862b059202d200cc2fd0031027e8638d548033006400282fb013e02c483d813505ee04f417b80c3052218140a140c3a07217ec2b7820b0922145431f814d018645f424280070dde110c85a80e4826b001483d84910a2a0bec09a81ab046a1814115856502d104d6002907b05ee04f41478227061209ba058c2f70495027e1bf809f0b320fc42e281a9049a094c0b2817c8033001417d82f702f202c409a824b027a0ebc00c863f06ea157433b8e0520c217ec0a880b9067a091c7a384cb0a8213dc0018323011a0db414c8c2103c504d61948309005102c6002907b016204d40ae825082f300140bc907b031105e617d800502f216640c4c24d0c9209e20bcc17905ee09ba0bcc649057a078416b824082bb094c8328278826b0ebc21a853f0a5e08c46f881b1026a0572034c3351f3a3a5202bc06903d607d47db805682c305846a78d610312350a02bc67b01aa3c2c02b41778096058a0b0c161037207e469e41619a9a06746a040d58d8e3ed205dc53304d101a61bd8069040a008a034c1210046035405d82f30046035405d806b03d60c2c09c821f00d209ba09cd08100450356011806b004d02ee06a802300d6058410180bb0c9207a409c807682c3192404281390279035601182c101aa0566840823481ab008c0358099017703541ae802301060c0c8358e0520c229441c3816102b202ec122829881ab066c1bf81a301aa009c0bb82070fe605e4248865a840f0dfc06a802702ee068c0f581f50fe605e410385650992029403a910300af015c0424207855a008a06ac37f01a908161bf8004801310740044201881e00220ffc411001107e620680088117022c00441f788f200220f9c46b001107b62058008839f102400441cb8a0600220dec405001106ee20180088373100400441b587fe00220d9c3fd001106be1fc8008833b0fdc004418987ea00220c3c3f3001105ee20c800881ef105c00440f581ee03d206bc12101ad) (q (ReplayFast.packedGroup 6 0xe67198146806f002c7f880a916ae2b240ff8b68805300a400540278016147c00585351bce161c0028081031a1464719800b0a6a08840578de7009a161c00280811cfa06347698027028d00a62408002804f19bc1cc839f0a86197c02d8355001e2e4456781af171d003e0aa8360801b19ec005c235210200a40078121001a02143248645056a087c00580a720ba010a006c02900d604840068039014e009c00580368073080c82e90d7047615941038040801f01ac007809900d600e404880a7001e1574840823f0cea41746f486770c6218bc3034039801e00de01b8029033e021c090803901da02a40684039806e00a40cf8087024242da014c06b0052029c01c8037089a089201cc029014e15742fb8121001a148c1c082a88053420401c82f5005100e6090806b004e00e400782f504dd00e601e80a7068601943248121001a021424885150ade159c0378151098e00e41e984f300fe00b418e84231c6900e6005805305ea00e2037c121001a021401b808903ba064485c403d806e11340494037a1020abc00781db000604840068565007a0aac18281ef00ca026c324906b0c56021405390ff0ade05bc0c08037051d01a60bd82011b8d019e0c48c5680c30594056402380ce234403088890e760b5c001837f00461494087406180ce23440118ff10006018444d822711b20c1c1ba8f93075a2312033c02300ce000c292867b010222243f988e70ba6021432488d906f603e2033c0611136008c79080e111cd018603088d1004615b479082a111cd0186011806100063ebc46c86ad0a4a14c474d865a80c3008c030888901822364324813e80c3113439d80be80b30a6c7694031915600c4456404f8a360352020c22b001e099a010cceb003f33bc0ce8ce8801f003c00f802100730a447f08142803f007c007800305ee0bd4011800b0276029a007c01f0042001400780230072013c053800b075e010402c81b703620c74309861d01c901661bc85c306ae0d541398271061a019c18e861d0d11013e83581fc8083002c2fb83790ace170c33186690c7612e425e804107160c3411180eb063a036c0db804e8083002c1d78fc906a60d5413981b10082019c18e84208043008411a404fa00605d2010c01f001e033c01082f900f10086090800f0dfe02141d7807b013a34c41bc80a90116301200fc01f05e2007c007852300b21bfc01080a70046013c06380210072050c053855d0596148c2b28077051619d43178276809f003c29180590dfe008483080a6803f007c007852300b21bfc01080a7004641840628290803f007c007c2350242003601c804f001a008c00781ef044a002c17a8076809f003401c800f05aa0184128844d009d01863f9804f809e029a029c2f90015013e17a800a801f00e40118091014e080c08b867520ba08ec3108042801b00e4011809902723c8400c400b8016003c006832f00710036002800c807b0bc4147400d807a002c0078023001a02a404580458c3a304201ec00b001e003405480230116025a006c00d004d003e2e8800b8016011401e856d0ac6013c0b38eb51bce037c0698137001d011600581eb0469002e0058159000a01bc00583fb008a197c1f385b3028e38e40f140458ada002c1d48f9101c605b40bf80c103c20bfc1b290fb05be0b8c03780450006014c8b8862b1cea02246018c0d086219d2022c00500c20114001800b0182074c071817f02da0ea47c8806f03c223140448c0080c30114030806f0016038c19680c102fe05b41d48f910ac615b433d81e10b1a197c502815f056501860228487035101160ac800b8006018400580450112048403780b900d20ebc77080fb025501a61c181551801011603081210006098c022838321c20184022812102e2066c3248fe1024a021413e81a0808b000c13180610242002c02280d91802021c03440d9826640248794045875e0184090800b0006011403480870242122404bc0ed180d01a60b880d900d203a404b4069828201a206cc0d9012f3f840d0406982e20ebc05c822d01f611bc0964045826601147a1822c80c3001400580230ada158c0378069002603a4028804d212601841c5809701de19ec2c68e390cbe051a077c0232022158c2c1867b1c4a16ac06ec61b028d025e0d2802280d3008c0378563001609941c180530326018473b867f0466111c73e8de680a7008c0ab862d05be01a2005c0dd012e3ad47c883891bd600140308149001601bc0298eb51f220e240a4800b07f61a4430d8e3901dd014e5eb8c0307f6014c603861b1c72051a029c46902e6014c2d540dd812e3ad46f5800500c206440a8800301120fec27b81de812f025c1d5821b0546159c88c8005020e43dc011848918360bc408c4097800a008c00182ff0762122404b81e9010e037204bcdf1045a14bc10e80971835037607d8111022604bc35e81fb1e4203747f0825680c3158c2b6806080171afc25a800a80df01bc038809721e63ad2037c56d1e1e08c4037838921ed057e765903f045d055e7df862d114504fe1f38218804b009469f40ad8426370204fc5850d61009660381af1a9500160028fd9000a069c0e18025065e3b7409f867b0b66027a012c1c3004a0bdc52f818709ee02b40e1802505fa055c0f6815f03ca0bdc0468a0683db070c01282f714f5069e17b81ed0386) (ReplayFast.packedGroup 6 0xdc0138015028e003c020807f0b9e07041ed83d70416167c21f80ec801f001403b8085004e001c32f8015028e02bc0438f73006e0dd41bc834f0566027404a8cb8800f001c0328077000a00dc00c90c70cb2003c15b8060803706347694019801e006c0318e39016a006403b800f003600dc00280b500c63a140b4831901160d5c1a48e4f2102241200dc01b00ea007200dc037003600147e3401b800e003c069800d0181001e0078077006e000c00d80390042001c02080251e1600660b481d1031e301a003c01b00ee3c2c00c807f000e00e4010801b006e000c03b802703b22d3c0e88ac6803300340648039004201dc00d80370006003c0138e8506ae06540028085032e131400c81f7006500e671c801a804b01dc00d8e8506ae0fbc78480370006009c01e80410536001405580390b71008603b8021218e006a010c01b001e01dc0138021016a01fc020800116660762010c01b00ee3c2a00dc01b00490076007817c8037014c01b8003001e186c0a3813d003603a40e680208037001401b80a9004e3b4c02c80470036007412f80d880a7003c01280dd000a005603b80371ca202a400a80b705ea042a028c005056d009601b800f004a001405485f702f9009600280a5001e009201cc5f703a607dc8a4400f80ba01dc01b8027001e027c01c805100ca000c01a81d480a30004020807f09ce0f6c1eb859f087e19e201cc00f0002010403f804300ba01dc0138039075e08c407d80f9087e03da01cc00f00fe001403b8037004e014401c915480a300dc007800500fe014c01380af069a3dcc03b8051016201f400980110b9e1792058cdf101720b9417f405380961a3a028c00f0086009c7b98077006e0ae402880530116173c071405380860014013866321ca37da028c2ed017100e62e7822f04620ec4872400f8186009c7b98037001a0304058865302d6455425f8ed7020a17dc0d180510072003c02984550a72168c19840b1801a030c03e804b01dd01f6006802701c501760138f7300ee00dc75d807d041607041c7839d066e2ccc58d8b4900ba2d3a04ac095005101f6106820b004e3dcc03b8037020e139c08f81bf22aa0f5c03e82b900ca02c2083c397073a0d5201fc4a9007d04064568633114903f608089d0817b02f410c40e39bee198a058c077006e003401380e30c3e02c422580fc81ef189c33140e3800a397c71c8062816b038c05a81ff01ee3402073c15d01ee039a077c10f01de041c0da8c5a821f37746e681bd18a5041e0d980ee81fb139c064c06b00a5027e000804100fe3dbc02a84bb089210fc222809f0b3e03240a58079093503ee2e5802700ca0f5207cc04100fe0f5c1ea80130b3e16741ee8425013d032602a814b1bfe45aa063c6a7010203e40648013002238c401d859b07aa12cc06340c380ee030a07cc1850d05030e0138e3307d2166c06140f1800a3af2077cdd501ee312a037c06f00fe12bc04f40ed89ca027a074c0e9197903ae645819d192103a665c819d196d037e040806f0922027a034c17901be07fc0bd8d4080cf019c0348de103fe371204fc09f0a8e0134000c3910001039616d800281c72fdc5f981cf17f5037e06f817881c3139c05040df9ac208046a140cb830605ec0de8d4c814b03b40f9802280af020403784ea8093012402b838100f2003433440739912323c0fc8c9080af17dc024c0570092037a02bc07900e201d4278404980e6015c03c81c9014a011c02480cb199e333466986a503f23352065c4d1019634bc1638d34819734dc3528d30809301e402b80a5008e104c024807309a207240658e1d0d4a038c07280e901c20c947ae86ab1c6e3584252828081c30c5c16382931c961aac36080e11a5103a60728d431a8205141a38d2281cb32f465d81f9196d038e0718cc7199607e466440e39a2234641638d168197186c02b80790245029603c8187014901ce0408079030e01cc2538f3880e73dcc03c818701c6344c0398079030e038c02b8d3080e705ac03c818701c6353c03c81870096015c86185bd00f2061c07181e71e7201cc67580cb1a49038e0258f3e81c30d1c1b740df80f2013e006805a8017013c005409f813e002a058c0b10015036e0bb800a81b3054c00540b7816e002a06ac2a70015005e00b800a81a7387c00540bb8176002a068c3450015033e078800a8193058c00540c7863e002a062c32700150306174800a817f0f9c00540b98b52002a056c11d0015029e271800a8137148400540999dc2002a04bcfa90015024e7cf800a81233e94005408b9e1e002a043ceb5001502062b5800a80ff15ec005407b8a26002a03cc51b001501de28c800a80df157c005406b8ada002a032c4810015016e2c8800a80a7163c005404d8b1a002a021c587001501062c0800a807b158c00540398ac2002a01bc5250015009e28f800a8003009c01b803d0002002c292851f0316146424080fd090e00d478586cd165a2c940ce8b268003002c01e8037004e149428f818b00020e8c090848100060b141738b1d0072056a01ec00b007a1494240800301122b2201ec00b006e009c292851f0316121c3668b1c8073032457340378016009c000839f067e121c00585250a3e0a6c0058ed30a32120407e8f6f0071009e00585350442009c7f8907b0a3202bc24080fd090e00dc17c81932242))) (q (q (ReplayFast.packedGroup 5 0x342ac8675026219dc315843308ca03fc00440158026001c0328003011211a40974013800a224c005c00500ca002c00380030452000400680bf1ac6072c05e400b800a004c00a800b11060014003806500061134113814f118222fc08680a91146023460480431821002e005800500ca004c01188830c0a16ea00ac013000a224a009c00700ca000c0058005002600040038065000602240028c0901520b1463682f901ad004e0e58115017a03f400680928017001408d800700ca000c00a800b01122c0c5808bd9018e18dc78580750d4a004c039803b014d002e00a8005023601940038b031602031c644801718be03cc16286af001607fc64840179602019458180c7191200140118433192618340008072802b005400b80050236001c0328003003208640e58001191d0066645801917b205340dd83b7097d006601a807b00ad005600c800700ca001400a80a905f242040844019802e001408d8019000e019400180050036317c07980af1cda457c2ce808f00de037c059821903962f7a00dc065000e00141628c5e8033001408d800700ca000c0448c5f058a2f6200bc017000a046c032800718be322c64482c5035e2f6200bc00502360064002811b002a005c0758c88803301940028023191210cc075860d1925005e0038050802b001c03280030112001408d8bdd000a046c00380650006022400a861b17c10056003806500060224002811b037200045ef400b957e2b0403280c71c6238cc3578bdb0b4a2f8404781f9014e2f7a003c001000e186c0068669002a0034033837b002a002c0038005010a003403286610d4e38f400281c9098617540368e0d07b2026c0179133038e06ac07a81f1002e06f40dc85b4802f08dc07a8017188e337c63a8d05052a017a00bc17b09b22fd200ac129001a001c032866b002a012c7e1401580163c2c0b04011801a175a005c00d012e0204048800b035a01e400a80111c62169c2cd802b06fe0352008c011002a01e400680cc802b01e4006861b00b50046005800d002e01e40c380490b2e016c06d861b07be0582005c00d0015003e000805a800f013c000c0110002001c32f80f1001d0046003865f0cba000407880c301dd003e0ae80e7031d000603b8037004e01fc0208001001e3c2c0328e33002207641078209041a039414d802c801f0014003865f006e003c00a81471d76027a00ac007006e009c054837d0035003e00380050cae197c03b8037004e003c00a80a905060ac40428065006a04d407486210032137c00f40199a2600fc69e4015801e001c002865f00ee00dc0428103005206640de81d6801f0014003865f00ee) (ReplayFast.packedGroup 3 0x194001800b01120234041820b000a003404880bb018a07143668017002a19540368ce103fe336a00bc089011a04540bd88ad0bee32f200ac00d19c604042fb866080270004004800d0159002e00380050c3a011405485a105ea042c0008007000a0024035804d045e026403883af014600ac2e740098002002c004861b00d1002e002800700ca0024001800b00260f5c01380150c3a024a00ac0850d4e072c0658d60802700240008055000e019405084e70c3a020406880cf009a14d4063400b80ca001c30b84bf0be23c74013809301c100260048007000a192a004c01500ca002c00989cf000e000c04484690002)) (q (ReplayFast.packedGroup 1 0x400280650012002c009801500d6001c0018089011a0034048801722b200440188d48802f0224046837d0e4e0b5c43f4015801201ac0938013000e) (ReplayFast.packedGroup 0 0xd001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25035 : (runProg 6 (evenMask 217) (s25035,get4 s25035 0) p25035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h62 h63 h80 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u160 := (R (R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u59 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u51 := (R u59 (R u55 (R u49 Z2586 49) 55) 59)
  have u119 := (R u55 Z2787 55)
  have u53 := (R u63 (R u55 (R u39 Z2801 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2807 39) 55) 63)
  have u123 := (R u59 Z2999 59)
  have good : Claims4 f s25035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4382 u23 23) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R Z5327 u23 23),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1826,(R (R Z6782 u16 16) u80 80),Z1826,Z1826⟩,(R (R Z2757 u53 53) u56 56)⟩,⟨⟨(R u65 Z130 65),Z4753,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,(R Z5588 u100 100),Z988,Z988⟩,⟨(R u120 Z2070 120),Z7061,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3319⟩,⟨⟨(R u39 Z309 39),(R Z4923 u23 23),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1254,(R (R Z6110 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2249,Z7354,Z2249,Z2249⟩,Z3817⟩,⟨⟨Z503,(R Z5103 u23 23),Z503,Z503⟩,⟨(R u124 Z1459 124),Z6412,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2472,(R Z7521 u64 64),Z2472,Z2472⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),(R Z5377 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u109 Z1905 109),Z6807,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u59 (R u49 Z2895 49) 59)⟩,⟨⟨Z188,Z4779,Z188,Z188⟩,⟨Z1018,Z5673,Z1018,Z1018⟩,⟨Z2140,Z7138,Z2140,Z2140⟩,Z3420⟩,⟨⟨Z353,(R Z4956 u100 100),Z353,Z353⟩,⟨(R (R Z1329 u30 30) u154 154),Z6184,(R (R Z1329 u30 30) u154 154),(R (R Z1329 u30 30) u154 154)⟩,⟨Z2281,(R (R Z7412 u16 16) u80 80),Z2281,Z2281⟩,Z3978⟩,⟨⟨Z541,(R Z5151 u100 100),Z541,Z541⟩,⟨(R u93 Z1496 93),Z6540,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z7622 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4567 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5445,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1954,Z6843,Z1954,Z1954⟩,Z2992⟩,⟨⟨Z259,(R Z4814 u23 23),Z259,Z259⟩,⟨(R u93 Z1070 93),Z5960,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2180,(R (R Z7199 u16 16) u80 80),Z2180,Z2180⟩,Z3585⟩,⟨⟨(R u88 Z398 88),(R Z4992 u100 100),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1359,Z6272,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z4023⟩,⟨⟨Z561,Z5213,Z561,Z561⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7747 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4258 u23 23)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4673,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z5516 u23 23),Z936,Z936⟩,⟨(R u55 (R u39 Z1987 39) 55),(R (R Z6902 u16 16) u80 80),(R u55 (R u39 Z1987 39) 55),(R u55 (R u39 Z1987 39) 55)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨Z285,(R Z4861 u100 100),Z285,Z285⟩,⟨(R u88 Z1134 88),(R Z6028 u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z2211 u47 47) u171 171),Z7272,(R (R Z2211 u47 47) u171 171),(R (R Z2211 u47 47) u171 171)⟩,Z3765⟩,⟨⟨Z476,Z5066,Z476,Z476⟩,⟨(R u32 Z1418 32),(R (R Z6321 u16 16) u80 80),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2357 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z4082 u100 100)⟩,⟨⟨(R (R Z588 u16 16) u140 140),Z5249,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨(R u39 Z1770 39),Z6742,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2626 u119 119) u123 123),(R Z7822 u64 64),(R (R Z2626 u119 119) u123 123),(R (R Z2626 u119 119) u123 123)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4395 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5335 u23 23),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1830,(R (R Z6786 u16 16) u80 80),Z1830,Z1830⟩,(R Z2785 u126 126)⟩,⟨⟨Z159,Z4759,Z159,Z159⟩,⟨Z993,(R Z5610 u100 100),Z993,Z993⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z7072 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3324⟩,⟨⟨Z329,Z4928,Z329,Z329⟩,⟨(R u93 Z1286 93),Z6128,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2257,Z7371,Z2257,Z2257⟩,Z3845⟩,⟨⟨Z507,(R Z5109 u23 23),Z507,Z507⟩,⟨(R u93 Z1484 93),Z6428,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2482,Z7546,Z2482,Z2482⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4490,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z5403,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1934,Z6813,Z1934,Z1934⟩,(R Z2942 u123 123)⟩,⟨⟨(R Z192 u100 100),(R Z4789 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1025,(R Z5754 u100 100),Z1025,Z1025⟩,⟨Z2156,Z7152,Z2156,Z2156⟩,Z3489⟩,⟨⟨Z366,Z4961,Z366,Z366⟩,⟨Z1344,Z6204,Z1344,Z1344⟩,⟨(R u45 Z2299 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3986⟩,⟨⟨Z545,Z5160,Z545,Z545⟩,⟨(R u93 Z1532 93),Z6560,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R Z7696 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4572 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R Z5467 u100 100),Z894,Z894⟩,⟨Z1963,Z6850,Z1963,Z1963⟩,(R u63 (R u59 Z3018 59) 63)⟩,⟨⟨Z263,(R Z4820 u23 23),Z263,Z263⟩,⟨(R u93 Z1083 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2185,Z7208,Z2185,Z2185⟩,Z3635⟩,⟨⟨(R u65 Z434 65),(R Z5014 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u59 Z1370 59),(R (R Z6294 u16 16) u80 80),(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨Z2329,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z4031⟩,⟨⟨Z565,(R Z5222 u23 23),Z565,Z565⟩,⟨Z1723,Z6644,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z7769,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4734,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u51 51),(R Z5526 u23 23),(R Z960 u51 51),(R Z960 u51 51)⟩,⟨Z2030,(R (R Z6937 u16 16) u80 80),Z2030,Z2030⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z290,Z4870,Z290,Z290⟩,⟨(R u88 Z1175 88),Z6052,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2224,(R (R Z7297 u16 16) u80 80),Z2224,Z2224⟩,Z3773⟩,⟨⟨Z488,Z5081,Z488,Z488⟩,⟨(R u32 Z1425 32),(R (R Z6328 u16 16) u80 80),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2364 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z4087⟩,⟨⟨Z595,(R Z5270 u100 100),Z595,Z595⟩,⟨(R (R Z1812 u100 100) u103 103),Z6754,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R Z2651 u51 51) u56 56),(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4404 u23 23),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,Z5346,Z671,Z671⟩,⟨Z1834,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R u120 Z2880 120)⟩,⟨⟨Z164,Z4769,Z164,Z164⟩,⟨Z1003,Z5619,Z1003,Z1003⟩,⟨(R u109 Z2110 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3351⟩,⟨⟨Z340,Z4939,Z340,Z340⟩,⟨Z1307,Z6148,Z1307,Z1307⟩,⟨(R Z2266 u60 60),(R (R Z7401 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3852⟩,⟨⟨Z512,Z5120,Z512,Z512⟩,⟨(R u93 Z1488 93),Z6500,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2486 u80 80),Z7582,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R Z5422 u23 23),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1941,Z6831,Z1941,Z1941⟩,(R u62 Z2964 62)⟩,⟨⟨(R u65 Z221 65),(R Z4799 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,(R Z5769 u100 100),Z1029,Z1029⟩,⟨Z2166,Z7180,Z2166,Z2166⟩,Z3498⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R Z4970 u23 23),(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,⟨Z1350,Z6224,Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z4002⟩,⟨⟨Z550,Z5196,Z550,Z550⟩,⟨(R u93 Z1593 93),Z6576,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z7718,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4599,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,Z5476,Z923,Z923⟩,⟨Z1972,Z6858,Z1972,Z1972⟩,(R u124 Z3091 124)⟩,⟨⟨Z270,Z4829,Z270,Z270⟩,⟨Z1105,Z5992,Z1105,Z1105⟩,⟨Z2189,Z7240,Z2189,Z2189⟩,Z3642⟩,⟨⟨Z459,Z5024,Z459,Z459⟩,⟨Z1407,(R (R Z6308 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u45 Z2333 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z4054⟩,⟨⟨Z573,(R Z5228 u23 23),Z573,Z573⟩,⟨Z1755,Z6680,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7777,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R (R Z5545 u23 23) u100 100),Z970,Z970⟩,⟨(R u39 Z2035 39),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u62 Z3175 62)⟩,⟨⟨Z294,Z4889,Z294,Z294⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6072,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2239 u123 123),(R (R Z7304 u16 16) u80 80),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3795⟩,⟨⟨Z495,Z5089,Z495,Z495⟩,⟨Z1441,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1441,Z1441⟩,⟨Z2435,Z7490,Z2435,Z2435⟩,Z4099⟩,⟨⟨Z605,Z5279,Z605,Z605⟩,⟨(R Z1817 u103 103),Z6765,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u124 Z2663 124),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,Z5358,Z714,Z714⟩,⟨Z1838,Z6799,Z1838,Z1838⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z172,(R Z4774 u100 100),Z172,Z172⟩,⟨(R (R Z1010 u24 24) u148 148),(R Z5663 u100 100),(R (R Z1010 u24 24) u148 148),(R (R Z1010 u24 24) u148 148)⟩,⟨(R u109 Z2122 109),(R Z7094 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3372⟩,⟨⟨(R Z349 u103 103),Z4945,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1322,(R (R Z6173 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u124 Z2274 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3866⟩,⟨⟨Z522,Z5131,Z522,Z522⟩,⟨(R u93 Z1492 93),Z6516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R u49 Z2505 49) u51 51) u53 53),Z7607,(R (R (R u49 Z2505 49) u51 51) u53 53),(R (R (R u49 Z2505 49) u51 51) u53 53)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4562 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1948 u166 166),Z6839,(R Z1948 u166 166),(R Z1948 u166 166)⟩,(R u124 Z2976 124)⟩,⟨⟨Z247,Z4806,Z247,Z247⟩,⟨Z1039,Z5802,Z1039,Z1039⟩,⟨Z2176,(R (R Z7193 u16 16) u80 80),Z2176,Z2176⟩,Z3521⟩,⟨⟨Z386,Z4979,Z386,Z386⟩,⟨Z1355,Z6252,Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z4012 u100 100)⟩,⟨⟨Z556,(R Z5208 u23 23),Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6597 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z7735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4235⟩⟩,⟨⟨⟨Z87,Z4651,Z87,Z87⟩,⟨Z931,(R (R Z5511 u23 23) u100 100),Z931,Z931⟩,⟨Z1976,Z6869,Z1976,Z1976⟩,(R u124 Z3095 124)⟩,⟨⟨Z281,Z4840,Z281,Z281⟩,⟨(R (R (R Z1119 u24 24) u30 30) u150 150),Z6008,(R (R (R Z1119 u24 24) u30 30) u150 150),(R (R (R Z1119 u24 24) u30 30) u150 150)⟩,⟨(R u59 Z2199 59),Z7249,(R u59 Z2199 59),(R u59 Z2199 59)⟩,Z3706⟩,⟨⟨Z465,Z5058,Z465,Z465⟩,⟨(R Z1411 u123 123),(R (R Z6314 u16 16) u80 80),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7462 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z4063⟩,⟨⟨Z581,Z5238,Z581,Z581⟩,⟨(R Z1761 u100 100),(R (R Z6733 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2558 113),Z7798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4295⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z983,(R Z5554 u23 23),Z983,Z983⟩,⟨Z2043,Z7009,Z2043,Z2043⟩,(R (R u62 (R (R Z3183 u30 30) u61 61) 62) u190 190)⟩,⟨⟨Z299,Z4912,Z299,Z299⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6084,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2243,Z7313,Z2243,Z2243⟩,Z3810⟩,⟨⟨Z499,Z5095,Z499,Z499⟩,⟨(R u124 Z1448 124),Z6368,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z7500 u64 64),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176)⟩,Z4122⟩,⟨⟨(R Z613 u80 80),Z5298,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1822,Z6772,Z1822,Z1822⟩,(R Z2731 u119 119),Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4384 u23 23) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5330 u23 23) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1827,(R (R Z6783 u16 16) u80 80),Z1827,Z1827⟩,(R u120 Z2763 120)⟩,⟨⟨Z141,(R Z4754 u23 23),Z141,Z141⟩,⟨Z989,Z5589,Z989,Z989⟩,⟨Z2071,(R (R Z7068 u16 16) u80 80),Z2071,Z2071⟩,Z3320⟩,⟨⟨(R u39 Z315 39),Z4924,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1255 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2251,Z7356,Z2251,Z2251⟩,Z3823⟩,⟨⟨Z504,(R (R Z5105 u23 23) u100 100),Z504,Z504⟩,⟨(R Z1460 u96 96),Z6416,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2473,Z7522,Z2473,Z2473⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,Z5385,Z722,Z722⟩,⟨(R u109 Z1906 109),Z6810,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u59 (R u49 Z2907 49) 59)⟩,⟨⟨(R Z189 u100 100),(R Z4785 u23 23),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1020 88),Z5674,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2150,Z7139,Z2150,Z2150⟩,Z3427⟩,⟨⟨Z354,Z4957,Z354,Z354⟩,⟨Z1335,Z6192,Z1335,Z1335⟩,⟨(R u124 Z2284 124),(R (R Z7413 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3982⟩,⟨⟨Z542,(R Z5152 u100 100),Z542,Z542⟩,⟨(R u93 Z1497 93),Z6544,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z7626 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4568 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5449,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1957,(R Z6847 u64 64),Z1957,Z1957⟩,(R Z2997 u126 126)⟩,⟨⟨Z260,(R (R Z4816 u23 23) u100 100),Z260,Z260⟩,⟨(R u93 Z1076 93),Z5964,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2182,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3613⟩,⟨⟨(R Z401 u80 80),Z4995,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,Z6276,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z4026⟩,⟨⟨Z562,Z5215,Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z7748,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4675,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z944,(R (R Z5522 u23 23) u100 100),Z944,Z944⟩,⟨(R u55 (R u39 Z1993 39) 55),(R (R Z6932 u16 16) u80 80),(R u55 (R u39 Z1993 39) 55),(R u55 (R u39 Z1993 39) 55)⟩,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨Z286,(R Z4862 u100 100),Z286,Z286⟩,⟨(R u88 Z1137 88),Z6032,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2217,Z7275,Z2217,Z2217⟩,Z3767⟩,⟨⟨Z478,Z5068,Z478,Z478⟩,⟨(R u32 Z1419 32),(R (R Z6322 u16 16) u80 80),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2359 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z4083 u100 100)⟩,⟨⟨(R (R Z590 u16 16) u140 140),Z5251,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨(R u39 Z1783 39),Z6743,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2628,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4401 u23 23),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5340,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1831,(R (R Z6787 u16 16) u80 80),Z1831,Z1831⟩,(R u120 Z2877 120)⟩,⟨⟨Z160,Z4761,Z160,Z160⟩,⟨Z997,(R Z5611 u100 100),Z997,Z997⟩,⟨Z2083,(R (R Z7073 u16 16) u80 80),Z2083,Z2083⟩,Z3325⟩,⟨⟨Z331,Z4930,Z331,Z331⟩,⟨(R u93 Z1287 93),Z6132,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2260,Z7377,Z2260,Z2260⟩,Z3847⟩,⟨⟨Z508,(R Z5110 u23 23),Z508,Z508⟩,⟨(R u93 Z1485 93),Z6432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2483 u80 80),Z7552,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z767,(R Z5418 u23 23),Z767,Z767⟩,⟨Z1936,(R Z6817 u64 64),Z1936,Z1936⟩,Z2946⟩,⟨⟨(R Z193 u100 100),Z4790,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u88 Z1026 88),(R Z5755 u100 100),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z2157 u170 170),Z7158,(R Z2157 u170 170),(R Z2157 u170 170)⟩,Z3493⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R Z4966 u23 23),(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨Z1346,Z6208,Z1346,Z1346⟩,⟨(R u45 Z2301 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3990⟩,⟨⟨Z546,Z5172,Z546,Z546⟩,⟨(R u93 Z1534 93),(R Z6565 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),Z7699,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R Z5468 u100 100),Z906,Z906⟩,⟨Z1967,(R Z6855 u64 64),Z1967,Z1967⟩,(R (R u59 (R Z3023 u51 51) 59) u60 60)⟩,⟨⟨Z264,(R Z4821 u23 23),Z264,Z264⟩,⟨Z1095,Z5976,Z1095,Z1095⟩,⟨Z2186,Z7209,Z2186,Z2186⟩,Z3637⟩,⟨⟨(R u65 Z441 65),(R Z5015 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u59 Z1376 59),(R (R Z6296 u16 16) u80 80),(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R u45 Z2330 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z4032⟩,⟨⟨Z567,(R Z5223 u23 23),Z567,Z567⟩,⟨Z1735,Z6656,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4275 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4736,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z962 u23 23) u51 51),(R Z5527 u23 23),(R (R Z962 u23 23) u51 51),(R (R Z962 u23 23) u51 51)⟩,⟨(R u39 Z2031 39),(R (R Z6938 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3104 124)⟩,⟨⟨Z291,Z4871,Z291,Z291⟩,⟨(R u88 Z1177 88),Z6060,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2236 u123 123),(R (R Z7298 u16 16) u80 80),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3774⟩,⟨⟨Z489,Z5082,Z489,Z489⟩,⟨Z1427,(R (R Z6332 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u109 Z2409 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z4094⟩,⟨⟨Z599,(R Z5271 u100 100),Z599,Z599⟩,⟨(R (R Z1813 u100 100) u103 103),Z6755,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R Z2652 u51 51) u60 60),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z5347,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z1835,Z6793,Z1835,Z1835⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z165,(R Z4770 u23 23),Z165,Z165⟩,⟨Z1004,Z5620,Z1004,Z1004⟩,⟨(R u109 Z2115 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3352⟩,⟨⟨Z343,Z4940,Z343,Z343⟩,⟨Z1316,Z6152,Z1316,Z1316⟩,⟨Z2269,(R (R Z7402 u16 16) u80 80),Z2269,Z2269⟩,Z3854⟩,⟨⟨Z515,Z5122,Z515,Z515⟩,⟨(R u93 Z1489 93),Z6504,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2487 u80 80),(R Z7587 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4553 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R Z5424 u23 23),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z227 65),Z4801,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R Z5774 u100 100),Z1031,Z1031⟩,⟨Z2170,(R (R Z7189 u16 16) u80 80),Z2170,Z2170⟩,Z3503⟩,⟨⟨Z380,(R Z4972 u23 23),Z380,Z380⟩,⟨Z1352,(R (R Z6234 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z4009 u100 100)⟩,⟨⟨Z551,(R Z5198 u100 100),Z551,Z551⟩,⟨(R (R Z1604 u96 96) u127 127),Z6580,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2519 113),(R Z7722 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5489,Z926,Z926⟩,⟨Z1973,(R Z6862 u64 64),Z1973,Z1973⟩,(R u124 Z3092 124)⟩,⟨⟨Z275,Z4831,Z275,Z275⟩,⟨Z1114,Z5996,Z1114,Z1114⟩,⟨(R u59 Z2192 59),Z7241,(R u59 Z2192 59),(R u59 Z2192 59)⟩,Z3647⟩,⟨⟨Z460,Z5036,Z460,Z460⟩,⟨(R Z1408 u123 123),(R (R Z6309 u16 16) u80 80),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u45 Z2334 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z4055⟩,⟨⟨Z574,(R Z5229 u23 23),Z574,Z574⟩,⟨Z1756,(R Z6688 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z7781 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4741 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R (R Z5546 u23 23) u100 100),Z971,Z971⟩,⟨(R u39 Z2037 39),Z6994,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R (R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z295,Z4906,Z295,Z295⟩,⟨(R u88 Z1233 88),Z6074,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2240 u123 123),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3797⟩,⟨⟨Z496,Z5090,Z496,Z496⟩,⟨Z1442,Z6352,Z1442,Z1442⟩,⟨(R (R (R Z2456 u47 47) u64 64) u176 176),Z7494,(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R (R Z2456 u47 47) u64 64) u176 176)⟩,Z4102⟩,⟨⟨Z606,Z5280,Z606,Z606⟩,⟨Z1819,Z6769,Z1819,Z1819⟩,(R u124 (R u120 Z2665 120) 124),Z4349⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4435,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R Z5373 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1840 u164 164),Z6800,(R Z1840 u164 164),(R Z1840 u164 164)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z175,Z4775,Z175,Z175⟩,⟨(R (R Z1014 u24 24) u148 148),(R Z5665 u100 100),(R (R Z1014 u24 24) u148 148),(R (R Z1014 u24 24) u148 148)⟩,⟨Z2133,Z7128,Z2133,Z2133⟩,Z3375⟩,⟨⟨(R Z350 u103 103),Z4946,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1323,(R (R Z6174 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2275,(R (R Z7406 u16 16) u80 80),Z2275,Z2275⟩,Z3868⟩,⟨⟨Z531,Z5133,Z531,Z531⟩,⟨(R u93 Z1493 93),Z6524,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7611 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4563 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5434,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1949 u166 166),Z6840,(R Z1949 u166 166),(R Z1949 u166 166)⟩,(R u124 Z2986 124)⟩,⟨⟨Z249,Z4807,Z249,Z249⟩,⟨Z1042,Z5838,Z1042,Z1042⟩,⟨Z2177,(R (R Z7195 u16 16) u80 80),Z2177,Z2177⟩,Z3525⟩,⟨⟨(R u88 Z391 88),(R Z4981 u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,Z6256,Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z4013⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7740 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4236⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨Z932,(R Z5512 u23 23),Z932,Z932⟩,⟨(R u55 (R u39 Z1980 39) 55),(R Z6873 u64 64),(R u55 (R u39 Z1980 39) 55),(R u55 (R u39 Z1980 39) 55)⟩,(R u124 Z3096 124)⟩,⟨⟨Z282,Z4842,Z282,Z282⟩,⟨(R (R (R Z1121 u24 24) u30 30) u150 150),Z6012,(R (R (R Z1121 u24 24) u30 30) u150 150),(R (R (R Z1121 u24 24) u30 30) u150 150)⟩,⟨(R u59 Z2203 59),Z7250,(R u59 Z2203 59),(R u59 Z2203 59)⟩,Z3726⟩,⟨⟨Z471,(R Z5059 u23 23),Z471,Z471⟩,⟨(R Z1412 u123 123),(R (R Z6316 u16 16) u80 80),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2338 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z4070⟩,⟨⟨Z585,Z5240,Z585,Z585⟩,⟨(R Z1762 u100 100),Z6738,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2604 113),(R Z7802 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z984,(R Z5566 u23 23),Z984,Z984⟩,⟨Z2045,(R Z7015 u64 64),Z2045,Z2045⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z300,Z4915,Z300,Z300⟩,⟨(R u120 (R u88 Z1243 88) 120),Z6092,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2244,Z7314,Z2244,Z2244⟩,Z3811⟩,⟨⟨Z500,Z5096,Z500,Z500⟩,⟨(R u124 Z1449 124),Z6376,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2466,Z7513,Z2466,Z2466⟩,Z4123⟩,⟨⟨(R Z614 u80 80),Z5314,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1823,Z6773,Z1823,Z1823⟩,Z2734,(R Z4369 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4386 u23 23),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z5331 u23 23),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1828,(R (R Z6784 u16 16) u80 80),Z1828,Z1828⟩,(R u120 Z2772 120)⟩,⟨⟨Z146,Z4755,Z146,Z146⟩,⟨Z991,Z5593,Z991,Z991⟩,⟨(R u120 Z2072 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3321⟩,⟨⟨(R u39 Z318 39),Z4925,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1260 29),Z6116,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2253,Z7363,Z2253,Z2253⟩,Z3842⟩,⟨⟨Z505,(R Z5106 u23 23),Z505,Z505⟩,⟨(R u29 Z1477 29),Z6420,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2475,Z7524,Z2475,Z2475⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,Z5397,Z724,Z724⟩,⟨(R Z1920 u103 103),Z6811,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u59 (R u49 Z2908 49) 59)⟩,⟨⟨(R Z190 u100 100),Z4786,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1021 88),Z5675,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2151,(R Z7144 u64 64),Z2151,Z2151⟩,Z3430⟩,⟨⟨Z357,Z4959,Z357,Z357⟩,⟨Z1341,Z6196,Z1341,Z1341⟩,⟨(R u124 Z2287 124),(R (R Z7414 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3983⟩,⟨⟨Z543,Z5158,Z543,Z543⟩,⟨(R u93 Z1499 93),Z6548,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),Z7689,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4569 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1961,Z6848,Z1961,Z1961⟩,(R u63 (R u59 Z3011 59) 63)⟩,⟨⟨Z261,(R Z4817 u23 23),Z261,Z261⟩,⟨(R u93 Z1077 93),Z5968,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2183,Z7204,Z2183,Z2183⟩,Z3632⟩,⟨⟨Z406,Z4997,Z406,Z406⟩,⟨Z1368,Z6284,Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z4027⟩,⟨⟨Z563,Z5216,Z563,Z563⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6632,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7753 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4676,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u23 23) u51 51),(R Z5523 u23 23),(R (R Z958 u23 23) u51 51),(R (R Z958 u23 23) u51 51)⟩,⟨(R u55 (R u39 Z1996 39) 55),(R (R Z6933 u16 16) u80 80),(R u55 (R u39 Z1996 39) 55),(R u55 (R u39 Z1996 39) 55)⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨Z287,(R Z4863 u100 100),Z287,Z287⟩,⟨Z1140,Z6036,Z1140,Z1140⟩,⟨Z2219,(R (R Z7293 u16 16) u80 80),Z2219,Z2219⟩,Z3769⟩,⟨⟨Z483,Z5075,Z483,Z483⟩,⟨Z1421,(R (R Z6324 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u109 Z2360 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z4084 u100 100)⟩,⟨⟨(R (R Z591 u16 16) u140 140),Z5253,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨(R Z1789 u51 51),(R Z6747 u64 64),(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R (R (R Z2649 u51 51) u56 56) u60 60),(R Z4330 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4402 u23 23),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z5342 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1832,(R (R Z6788 u16 16) u80 80),Z1832,Z1832⟩,(R u120 Z2878 120)⟩,⟨⟨Z161,Z4762,Z161,Z161⟩,⟨Z998,(R Z5612 u100 100),Z998,Z998⟩,⟨(R u45 Z2084 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3327⟩,⟨⟨Z332,Z4931,Z332,Z332⟩,⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2263 u60 60),(R (R Z7398 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3849⟩,⟨⟨Z509,(R Z5117 u100 100),Z509,Z509⟩,⟨(R u93 Z1486 93),Z6440,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2484 u80 80),(R Z7556 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4494,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),(R Z5419 u23 23),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1937,Z6829,Z1937,Z1937⟩,(R u62 Z2952 62)⟩,⟨⟨(R u1 Z195 1),Z4792,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1027 88),(R Z5756 u100 100),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2158 u170 170),(R Z7166 u64 64),(R Z2158 u170 170),(R Z2158 u170 170)⟩,Z3495⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R Z4967 u23 23),(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨Z1347,Z6212,Z1347,Z1347⟩,⟨(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173),(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173)⟩,(R Z3994 u23 23)⟩,⟨⟨Z547,Z5173,Z547,Z547⟩,⟨(R u93 Z1590 93),(R Z6568 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z7704 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4225⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5474,Z907,Z907⟩,⟨Z1968,Z6856,Z1968,Z1968⟩,(R u124 Z3089 124)⟩,⟨⟨Z267,Z4826,Z267,Z267⟩,⟨Z1101,Z5980,Z1101,Z1101⟩,⟨Z2187,Z7238,Z2187,Z2187⟩,Z3639⟩,⟨⟨(R u65 Z447 65),(R Z5016 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u59 Z1380 59),(R (R Z6300 u16 16) u80 80),(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u45 Z2331 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z4050⟩,⟨⟨Z568,(R (R Z5225 u23 23) u100 100),Z568,Z568⟩,⟨Z1736,Z6664,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z7775 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4277⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4737 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z5542 u23 23) u100 100),Z967,Z967⟩,⟨(R u39 Z2032 39),(R (R Z6939 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z292,Z4883,Z292,Z292⟩,⟨(R u88 Z1180 88),Z6064,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2237,(R (R Z7300 u16 16) u80 80),Z2237,Z2237⟩,Z3793⟩,⟨⟨Z491,Z5083,Z491,Z491⟩,⟨(R u32 Z1430 32),(R (R Z6340 u16 16) u80 80),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2412 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z4095⟩,⟨⟨Z600,(R Z5272 u100 100),Z600,Z600⟩,⟨(R (R Z1814 u100 100) u103 103),Z6756,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R Z2653 u51 51) u56 56) u60 60),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4430 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R Z5353 u100 100),(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨Z1836,Z6795,Z1836,Z1836⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z166,Z4771,Z166,Z166⟩,⟨Z1005,Z5633,Z1005,Z1005⟩,⟨(R u109 Z2116 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3357⟩,⟨⟨Z347,(R Z4942 u100 100),Z347,Z347⟩,⟨Z1317,Z6160,Z1317,Z1317⟩,⟨(R u124 Z2271 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3855⟩,⟨⟨Z518,(R Z5128 u100 100),Z518,Z518⟩,⟨(R u93 Z1490 93),Z6508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z7600,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4555 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R Z5425 u23 23),Z776,Z776⟩,⟨(R Z1946 u166 166),Z6836,(R Z1946 u166 166),(R Z1946 u166 166)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z233 65),(R Z4803 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1032 88),Z5796,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2171,(R (R Z7191 u16 16) u80 80),Z2171,Z2171⟩,Z3505⟩,⟨⟨(R u88 Z382 88),(R Z4973 u23 23),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1353,(R (R Z6236 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z4010 u100 100)⟩,⟨⟨Z554,Z5201,Z554,Z554⟩,⟨Z1659,Z6584,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z7733,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z5494,Z929,Z929⟩,⟨Z1974,Z6863,Z1974,Z1974⟩,(R u124 Z3093 124)⟩,⟨⟨Z276,Z4833,Z276,Z276⟩,⟨(R (R (R Z1116 u24 24) u30 30) u150 150),Z6000,(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,⟨(R u59 Z2197 59),Z7242,(R u59 Z2197 59),(R u59 Z2197 59)⟩,Z3649⟩,⟨⟨Z462,Z5037,Z462,Z462⟩,⟨(R Z1409 u123 123),(R (R Z6310 u16 16) u80 80),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z4058⟩,⟨⟨Z579,(R Z5230 u23 23),Z579,Z579⟩,⟨(R Z1759 u100 100),(R Z6708 u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2556 113),(R Z7786 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4293⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R Z5552 u23 23),Z979,Z979⟩,⟨(R u39 Z2039 39),Z7002,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R (R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z296,(R Z4907 u23 23),Z296,Z296⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6076,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2241 u123 123),Z7307,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3799⟩,⟨⟨Z497,(R Z5092 u100 100),Z497,Z497⟩,⟨(R u124 Z1443 124),Z6360,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z7495,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176)⟩,Z4103⟩,⟨⟨Z611,Z5292,Z611,Z611⟩,⟨Z1820,Z6770,Z1820,Z1820⟩,(R u124 Z2669 124),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4442,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R Z5375 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1841 u164 164),Z6801,(R Z1841 u164 164),(R Z1841 u164 164)⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨Z178,Z4777,Z178,Z178⟩,⟨(R (R Z1015 u24 24) u148 148),(R Z5666 u100 100),(R (R Z1015 u24 24) u148 148),(R (R Z1015 u24 24) u148 148)⟩,⟨Z2136,Z7130,Z2136,Z2136⟩,Z3380⟩,⟨⟨(R Z351 u103 103),Z4947,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,(R (R Z6176 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u124 Z2278 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3974⟩,⟨⟨Z536,(R Z5148 u100 100),Z536,Z536⟩,⟨(R u93 Z1494 93),(R Z6532 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z7612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z4197 u23 23)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5438,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1950 u166 166),Z6841,(R Z1950 u166 166),(R Z1950 u166 166)⟩,(R u124 Z2987 124)⟩,⟨⟨Z250,Z4808,Z250,Z250⟩,⟨(R u29 Z1050 29),Z5956,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2178,(R (R Z7196 u16 16) u80 80),Z2178,Z2178⟩,Z3581⟩,⟨⟨Z392,Z4985,Z392,Z392⟩,⟨Z1357,Z6260,Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z4015⟩,⟨⟨Z558,Z5210,Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z7741,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4253⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4655,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,(R Z5514 u23 23),Z933,Z933⟩,⟨(R u39 Z1981 39),(R Z6877 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z3097 124)⟩,⟨⟨Z283,Z4844,Z283,Z283⟩,⟨(R u88 Z1122 88),Z6020,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u59 Z2205 59),Z7257,(R u59 Z2205 59),(R u59 Z2205 59)⟩,Z3729⟩,⟨⟨Z472,(R Z5063 u100 100),Z472,Z472⟩,⟨Z1413,(R (R Z6318 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7465 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z4071⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z5242,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨Z1763,Z6739,Z1763,Z1763⟩,⟨(R u113 Z2605 113),(R Z7807 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4314 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4751,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z985,(R Z5567 u23 23),Z985,Z985⟩,⟨Z2048,(R (R Z7053 u16 16) u80 80),Z2048,Z2048⟩,Z3317⟩,⟨⟨(R u39 Z304 39),Z4916,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z6100 u64 64),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2246,Z7344,Z2246,Z2246⟩,Z3813⟩,⟨⟨Z501,Z5097,Z501,Z501⟩,⟨(R u124 Z1454 124),Z6392,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2467,Z7515,Z2467,Z2467⟩,Z4126⟩,⟨⟨Z615,(R Z5317 u100 100),Z615,Z615⟩,⟨Z1824,(R (R Z6779 u16 16) u80 80),Z1824,Z1824⟩,(R u62 Z2752 62),(R Z4370 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4387 u23 23),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z5334 u23 23),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1829,(R (R Z6785 u16 16) u80 80),Z1829,Z1829⟩,(R u120 Z2776 120)⟩,⟨⟨Z158,(R Z4758 u100 100),Z158,Z158⟩,⟨Z992,(R Z5608 u100 100),Z992,Z992⟩,⟨(R u120 Z2076 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3323⟩,⟨⟨Z328,(R Z4927 u100 100),Z328,Z328⟩,⟨(R u93 Z1281 93),Z6120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2255,Z7364,Z2255,Z2255⟩,Z3843⟩,⟨⟨Z506,(R Z5108 u23 23),Z506,Z506⟩,⟨(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),Z6424,(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2478,Z7532,Z2478,Z2478⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4487,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z5398,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1924,Z6812,Z1924,Z1924⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z191 u100 100),Z4787,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1023,Z5688,Z1023,Z1023⟩,⟨Z2152,Z7145,Z2152,Z2152⟩,Z3488⟩,⟨⟨Z360,Z4960,Z360,Z360⟩,⟨Z1343,Z6200,Z1343,Z1343⟩,⟨(R Z2290 u100 100),(R (R Z7415 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3985⟩,⟨⟨Z544,Z5159,Z544,Z544⟩,⟨(R u93 Z1531 93),Z6552,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z7691,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4571 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R Z5466 u100 100),Z883,Z883⟩,⟨Z1962,Z6849,Z1962,Z1962⟩,(R u63 (R u59 Z3012 59) 63)⟩,⟨⟨Z262,(R Z4819 u23 23),Z262,Z262⟩,⟨(R u93 Z1082 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2184,Z7205,Z2184,Z2184⟩,Z3633⟩,⟨⟨(R u1 Z408 1),(R Z5012 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u59 Z1369 59),(R (R Z6293 u16 16) u80 80),(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨(R u109 Z2328 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z4029⟩,⟨⟨Z564,Z5217,Z564,Z564⟩,⟨Z1712,Z6636,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z7758 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4273 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u23 23) u51 51),(R Z5525 u23 23),(R (R Z959 u23 23) u51 51),(R (R Z959 u23 23) u51 51)⟩,⟨(R (R (R u39 Z1999 39) u47 47) u167 167),(R (R Z6935 u16 16) u80 80),(R (R (R u39 Z1999 39) u47 47) u167 167),(R (R (R u39 Z1999 39) u47 47) u167 167)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨Z288,Z4869,Z288,Z288⟩,⟨Z1146,(R (R Z6044 u16 16) u80 80),Z1146,Z1146⟩,⟨Z2220,(R (R Z7296 u16 16) u80 80),Z2220,Z2220⟩,Z3771⟩,⟨⟨Z486,(R Z5078 u100 100),Z486,Z486⟩,⟨(R u32 Z1424 32),(R (R Z6326 u16 16) u80 80),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2362 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z4086⟩,⟨⟨Z593,(R Z5268 u100 100),Z593,Z593⟩,⟨Z1811,(R (R Z6749 u16 16) u80 80),Z1811,Z1811⟩,(R (R (R Z2650 u51 51) u56 56) u60 60),(R Z4331 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4403 u23 23),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5345,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1833,(R (R Z6790 u16 16) u80 80),Z1833,Z1833⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z162,Z4763,Z162,Z162⟩,⟨Z999,Z5618,Z999,Z999⟩,⟨Z2107,(R (R Z7075 u16 16) u80 80),Z2107,Z2107⟩,Z3328⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨(R u93 Z1293 93),Z6140,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2265 u60 60),(R (R Z7400 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3850⟩,⟨⟨Z511,Z5118,Z511,Z511⟩,⟨(R u93 Z1487 93),Z6496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2485 u80 80),(R Z7560 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z4167⟩⟩,⟨⟨⟨Z35,Z4495,Z35,Z35⟩,⟨(R Z772 u80 80),(R (R Z5421 u23 23) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1940,Z6830,Z1940,Z1940⟩,(R u62 Z2953 62)⟩,⟨⟨(R u1 Z200 1),Z4794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1028 88),(R Z5768 u100 100),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2164,(R (R Z7173 u16 16) u80 80),Z2164,Z2164⟩,Z3496⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R (R Z4969 u23 23) u100 100),(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨Z1348,Z6216,Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3998⟩,⟨⟨Z548,Z5178,Z548,Z548⟩,⟨(R u93 Z1591 93),Z6572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),Z7706,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,Z5475,Z920,Z920⟩,⟨Z1971,Z6857,Z1971,Z1971⟩,(R u124 Z3090 124)⟩,⟨⟨Z269,(R Z4828 u100 100),Z269,Z269⟩,⟨Z1102,Z5988,Z1102,Z1102⟩,⟨Z2188,Z7239,Z2188,Z2188⟩,Z3641⟩,⟨⟨Z455,Z5023,Z455,Z455⟩,⟨Z1394,(R (R Z6306 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z4051⟩,⟨⟨Z569,(R Z5226 u23 23),Z569,Z569⟩,⟨Z1737,(R Z6672 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z7776,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4738,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R (R Z5544 u23 23) u100 100),Z969,Z969⟩,⟨(R u39 Z2034 39),(R (R Z6940 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z293,Z4884,Z293,Z293⟩,⟨(R Z1200 u119 119),Z6068,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R Z2238 u123 123),(R (R Z7301 u16 16) u80 80),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3794⟩,⟨⟨Z492,(R Z5088 u23 23),Z492,Z492⟩,⟨(R Z1437 u60 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2421 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z4098⟩,⟨⟨Z601,Z5278,Z601,Z601⟩,⟨(R Z1815 u100 100),(R (R Z6764 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u124 (R u120 Z2659 120) 124),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4431 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z696 u30 30) u142 142),Z5354,(R (R Z696 u30 30) u142 142),(R (R Z696 u30 30) u142 142)⟩,⟨Z1837,Z6797,Z1837,Z1837⟩,(R u120 Z2883 120)⟩,⟨⟨Z167,Z4772,Z167,Z167⟩,⟨Z1009,Z5638,Z1009,Z1009⟩,⟨(R u109 Z2121 109),Z7090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3359⟩,⟨⟨(R Z348 u103 103),Z4943,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1321,Z6172,Z1321,Z1321⟩,⟨Z2272,(R (R Z7404 u16 16) u80 80),Z2272,Z2272⟩,Z3857⟩,⟨⟨Z519,Z5129,Z519,Z519⟩,⟨(R u93 Z1491 93),Z6512,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),Z7606,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4556 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5426 u23 23),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1947 u166 166),(R Z6838 u64 64),(R Z1947 u166 166),(R Z1947 u166 166)⟩,(R u124 Z2975 124)⟩,⟨⟨Z244,Z4804,Z244,Z244⟩,⟨(R u88 Z1034 88),Z5797,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2175,(R (R Z7192 u16 16) u80 80),Z2175,Z2175⟩,Z3506⟩,⟨⟨(R u88 Z385 88),(R Z4974 u23 23),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1354,Z6244,Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z4011 u100 100)⟩,⟨⟨Z555,Z5203,Z555,Z555⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z7734,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4233⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,(R Z5509 u23 23),Z930,Z930⟩,⟨Z1975,(R Z6868 u64 64),Z1975,Z1975⟩,(R u124 Z3094 124)⟩,⟨⟨Z277,(R Z4839 u100 100),Z277,Z277⟩,⟨(R (R (R Z1117 u24 24) u30 30) u150 150),Z6004,(R (R (R Z1117 u24 24) u30 30) u150 150),(R (R (R Z1117 u24 24) u30 30) u150 150)⟩,⟨Z2198,Z7248,Z2198,Z2198⟩,Z3691⟩,⟨⟨Z463,Z5042,Z463,Z463⟩,⟨(R Z1410 u123 123),(R (R Z6312 u16 16) u80 80),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u45 Z2336 45),(R (R Z7461 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z4062⟩,⟨⟨Z580,(R Z5237 u100 100),Z580,Z580⟩,⟨(R Z1760 u100 100),(R (R Z6716 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2557 113),Z7797,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4744,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,(R Z5553 u23 23),Z980,Z980⟩,⟨Z2041,(R Z7008 u64 64),Z2041,Z2041⟩,(R (R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z297,(R Z4911 u100 100),Z297,Z297⟩,⟨(R u120 (R u88 Z1237 88) 120),Z6080,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2242,Z7311,Z2242,Z2242⟩,Z3800⟩,⟨⟨Z498,Z5093,Z498,Z498⟩,⟨Z1447,Z6366,Z1447,Z1447⟩,⟨(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z7496,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176)⟩,Z4104⟩,⟨⟨(R Z612 u80 80),Z5293,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1821,Z6771,Z1821,Z1821⟩,(R u124 (R u120 Z2672 120) 124),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),(R Z5376 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6805 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 (R Z2887 u119 119) 120)⟩,⟨⟨Z184,Z4778,Z184,Z184⟩,⟨(R u88 Z1016 88),(R Z5667 u100 100),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2139,Z7131,Z2139,Z2139⟩,Z3417⟩,⟨⟨(R Z352 u103 103),(R Z4952 u23 23),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1328 u30 30) u154 154),Z6180,(R (R Z1328 u30 30) u154 154),(R (R Z1328 u30 30) u154 154)⟩,⟨(R u124 Z2280 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3975⟩,⟨⟨Z539,(R Z5150 u100 100),Z539,Z539⟩,⟨(R u93 Z1495 93),Z6536,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z7618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4566 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1951,Z6842,Z1951,Z1951⟩,(R u124 Z2988 124)⟩,⟨⟨Z255,(R Z4813 u23 23),Z255,Z255⟩,⟨(R (R Z1065 u23 23) u53 53),Z5958,(R (R Z1065 u23 23) u53 53),(R (R Z1065 u23 23) u53 53)⟩,⟨Z2179,(R (R Z7197 u16 16) u80 80),Z2179,Z2179⟩,Z3582⟩,⟨⟨(R u88 Z395 88),Z4986,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1358,Z6268,Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z4022⟩,⟨⟨Z560,(R Z5212 u100 100),Z560,Z560⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z7742,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R Z5515 u23 23),Z934,Z934⟩,⟨(R u55 (R u39 Z1983 39) 55),(R (R Z6886 u16 16) u80 80),(R u55 (R u39 Z1983 39) 55),(R u55 (R u39 Z1983 39) 55)⟩,(R u124 Z3098 124)⟩,⟨⟨Z284,(R Z4859 u100 100),Z284,Z284⟩,⟨(R u88 Z1133 88),(R Z6025 u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u59 Z2209 59),Z7258,(R u59 Z2209 59),(R u59 Z2209 59)⟩,Z3756⟩,⟨⟨Z475,Z5064,Z475,Z475⟩,⟨(R u32 Z1414 32),(R (R Z6320 u16 16) u80 80),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2356 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z4074⟩,⟨⟨(R (R Z587 u16 16) u140 140),(R Z5248 u100 100),(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1765,Z6741,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z7811 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4315 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z986,(R Z5572 u23 23),Z986,Z986⟩,⟨(R Z2056 u56 56),Z7059,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3318⟩,⟨⟨(R u39 Z307 39),Z4922,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R u88 Z1248 88) u96 96),Z6108,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2247,Z7345,Z2247,Z2247⟩,Z3814⟩,⟨⟨Z502,(R Z5102 u23 23),Z502,Z502⟩,⟨(R u124 Z1455 124),Z6408,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2469,Z7516,Z2469,Z2469⟩,(R Z4134 u23 23)⟩,⟨⟨(R Z616 u80 80),Z5322,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1825,(R (R Z6780 u16 16) u80 80),Z1825,Z1825⟩,(R u62 Z2754 62),(R (R Z4381 u23 23) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25035 ok25035)
