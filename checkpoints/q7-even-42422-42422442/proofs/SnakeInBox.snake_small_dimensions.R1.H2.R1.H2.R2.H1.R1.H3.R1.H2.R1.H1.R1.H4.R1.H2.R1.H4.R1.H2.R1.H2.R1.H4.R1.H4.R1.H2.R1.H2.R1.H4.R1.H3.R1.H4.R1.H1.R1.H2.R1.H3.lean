import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s15170 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561118134336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337364) (lf 8560262102494514708488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 876647) (lf 3219847)) (node (node (lf 94568470126730) (lf 9371765740242601426990) (lf 94568470126730) (lf 94568470126730)) (lf 4094009373) (lf 17114718443) (lf 819750800632234030)) (node (node (lf 1261056275651919880) (lf 9298122889031309770816) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 57730333745223) (lf 135256306679992) (lf 1144009971319816208)) (node (node (lf 11611234443) (lf 1130512371275055172) (lf 11611234443) (lf 11611234443)) (lf 9076798002144061472918) (lf 3227943) (lf 9371900838335818137628))) (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (node (lf 93694038668630720082395158) (lf 8781325797102559870990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16443613413) (lf 774708756574732316)) (node (node (lf 26939175854089) (lf 819754093328646196) (lf 26939175854089) (lf 26939175854089)) (lf 4362592287) (lf 1941681) (lf 107214598307894)) (node (node (lf 10537312397) (lf 116554675683404) (lf 10537312397) (lf 10537312397)) (lf 12249124496039062568972) (lf 1139548161054703804) (lf 139646433034256)) (node (node (lf 8707709974640019669132) (lf 1130533264412213352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778323) (lf 3424567) (lf 7084360459103108497438))) (node (node (node (lf 4764917767) (lf 9297969755648862617644) (lf 4764917767) (lf 4764917767)) (node (lf 3825655861) (lf 6789194542823244169252) (lf 3825655861) (lf 3825655861)) (lf 15638257863) (lf 954852741804097566)) (node (node (lf 29139004465157) (lf 954862083492184116) (lf 29139004465157) (lf 29139004465157)) (lf 17114325167) (lf 16980549845) (lf 1144030864524427348)) (node (node (lf 1573020) (lf 1130480481410842632) (lf 1573020) (lf 1573020)) (lf 16309215443) (lf 1729451534465105984) (lf 10469572636)) (node (node (lf 8781442908838841073806) (lf 6124994647185017716744) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1728667) (lf 3457353) (lf 963857188119035934))) (node (node (node (lf 1122438) (lf 1144008871808401452) (lf 1122438) (lf 1122438)) (node (lf 1564851) (lf 8560181064089500958776) (lf 1564851) (lf 1564851)) (lf 1941613) (lf 16912769148)) (node (node (lf 5838921751) (lf 1135007169977778230) (lf 5838921751) (lf 5838921751)) (lf 1728707) (lf 17114783927) (lf 11543085072)) (node (node (lf 1026919682161262724) (lf 666609718919331852) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9003002017000365523092) (lf 3375389) (lf 9297969746852769595420)) (node (node (lf 3691421747) (lf 7305739390291907379208) (lf 3691421747) (lf 3691421747)) (lf 16980353181) (lf 3514795) (lf 138550143057966)))) (node (node (node (node (lf 1335429) (lf 14227767368) (lf 1335429) (lf 1335429)) (node (lf 134702322458773) (lf 9076770936559321677832) (lf 134702322458773) (lf 134702322458773)) (lf 1892547) (lf 3359103)) (node (node (lf 25840603766799) (lf 9371810776238875213870) (lf 25840603766799) (lf 25840603766799)) (lf 12953559213) (lf 1958119) (lf 95668451147822)) (node (node (lf 237595) (lf 9372081002112122585152) (lf 237595) (lf 237595)) (lf 48933166948361) (lf 1024123) (lf 1135006070465789968)) (node (node (lf 8633859947400709554314) (lf 1130533261996294212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973401685) (lf 3440941) (lf 100066161770526))) (node (node (node (lf 11074084997) (lf 16912449632) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669479) (lf 7969786151448175050766) (lf 135802102669479) (lf 135802102669479)) (lf 16443547813) (lf 878300893853155356)) (node (node (lf 1225005488064806924) (lf 864790089333997620) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 8523341879) (lf 16577896691) (lf 105564055797824)) (node (node (lf 1302559) (lf 1144031961552699468) (lf 1302559) (lf 1302559)) (lf 1958091) (lf 2089087) (lf 1135023662652096528)) (node (node (lf 26941189349391) (lf 5460866824533992112136) (lf 26941189349391) (lf 26941189349391)) (lf 104576584825608356753915930) (lf 3473723) (lf 819741998700740638))) (node (node (node (lf 13355786375) (lf 819749696624312364) (lf 13355786375) (lf 13355786375)) (node (lf 12416639157) (lf 9076590809066900946982) (lf 12416639157) (lf 12416639157)) (lf 16040911015) (lf 1144003926154002462)) (node (node (lf 99516339626117) (lf 1135006070466150452) (lf 99516339626117) (lf 99516339626117)) (lf 11806208975238779568176) (lf 16443416757) (lf 139648916504672)) (node (node (lf 1368227) (lf 1130494775062216712) (lf 1368227) (lf 1368227)) (lf 102762089264516544363790356) (lf 3514795) (lf 10469769244)) (node (node (lf 1450033) (lf 7969669054559328321544) (lf 1450033) (lf 1450033)) (lf 6510321749) (lf 3424597) (lf 9372080983420424912926))) (node (node (node (lf 11476787339) (lf 954857685445673004) (lf 11476787339) (lf 11476787339)) (node (lf 2056371) (lf 8560262135479863541828) (lf 2056371) (lf 2056371)) (lf 16980484331) (lf 783720904101576748)) (node (node (lf 100615985488007) (lf 105559559307328) (lf 100615985488007) (lf 100615985488007)) (lf 125358554259650) (lf 135805189939383) (lf 622608)) (node (node (lf 88859811120685952352403462) (lf 1130511268139532302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119311441748167) (lf 3490077) (lf 9297978754052024352796)) (node (node (lf 12282388627) (lf 7969876220142187741192) (lf 12282388627) (lf 12282388627)) (lf 8523620447) (lf 3178857) (lf 12080382004)))) (node (node (node (node (lf 1335431) (lf 14227767372) (lf 1335431) (lf 1335431)) (node (lf 9002857884217955877012) (lf 6493920523659648335884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852597349) (lf 1335312)) (node (node (lf 11745222795) (lf 95663954690094) (lf 11745222795) (lf 11745222795)) (lf 12685058205) (lf 1958063) (lf 98966985867316)) (node (node (lf 1269907) (lf 1135023662652096584) (lf 1269907) (lf 1269907)) (lf 12101532535098123517960) (lf 2056435) (lf 100062001020944)) (node (node (lf 90671650296583557193433100) (lf 972886381565771846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 53332287332425) (lf 3457327) (lf 10603986974))) (node (node (node (lf 11074183301) (lf 7822203208151649861676) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 7969876223440722624526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449944167) (lf 1144003926019784732)) (node (node (lf 12013707411) (lf 9371810779537410097204) (lf 12013707411) (lf 12013707411)) (lf 12953575607) (lf 9224480056519836713138) (lf 13086851144)) (node (node (lf 10551960982613777399822) (lf 963886874932985940) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1630351) (lf 1148555360443678910) (lf 1144052852273938448)) (node (node (lf 61026049810471) (lf 6789041405042750504968) (lf 61026049810471) (lf 61026049810471)) (lf 2056413) (lf 3408193) (lf 7896071241543333707806))) (node (node (node (lf 13355901063) (lf 7822284272944942678060) (lf 13355901063) (lf 13355901063)) (node (lf 516147) (lf 9076626843361478115376) (lf 516147) (lf 516147)) (lf 9076870068535266164902) (lf 13087653934)) (node (node (lf 810733704834072708) (lf 100062001168438) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559217) (lf 2023543) (lf 10469212176)) (node (node (lf 10773348923200854310916) (lf 1130512367248523272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 117112149942421) (lf 3457297) (lf 774704902915325980)) (node (node (lf 35737416605713) (lf 6789149491433807593480) (lf 35737416605713) (lf 35737416605713)) (lf 6241820749) (lf 3359063) (lf 11543511084))) (node (node (node (lf 42333143965709) (lf 9371909854331165917228) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227824150015983770) (lf 8560262136579375169606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16980484269) (lf 107213927022636)) (node (node (lf 963870386419851410) (lf 963875879145537600) (lf 963870386419851410) (lf 963870386419851410)) (lf 1630279) (lf 16577798361) (lf 17046683664)) (node (node (lf 819750800901554310) (lf 1130512369261789222) (lf 819750800901554310) (lf 819750800901554310)) (lf 119311441649815) (lf 3440927) (lf 9371810766343270563868)) (node (node (lf 31339638579237) (lf 9002893888271801679880) (lf 31339638579237) (lf 31339638579237)) (lf 8523603999) (lf 3162479) (lf 12214403126)))) (node (node (node (node (lf 1597579) (lf 17046683724) (lf 1597579) (lf 1597579)) (node (lf 65424767508519) (lf 7969786150348663422988) (lf 65424767508519) (lf 65424767508519)) (lf 7852564549) (lf 139648916504592)) (node (node (lf 11745353871) (lf 963865984212058158) (lf 11745353871) (lf 11745353871)) (lf 16980091037) (lf 1958125) (lf 1144013272338382900)) (node (node (lf 10478164980977407000588) (lf 138546787385416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 42336231399437) (lf 8389566525) (lf 954868679756480528)) (node (node (lf 6936768500368374268044) (lf 1130534361642156102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14564384981) (lf 3424565) (lf 783713203023888414))) (node (node (node (lf 1105927) (lf 810742495758942252) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 6789194535126662774806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927751) (lf 810737553727979550)) (node (node (lf 29139004465171) (lf 954862082686812212) (lf 29139004465171) (lf 29139004465171)) (lf 12819292335) (lf 16443662549) (lf 116561319460940)) (node (node (lf 8191210140077751713934) (lf 1135024762163822678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1071978770662473870) (lf 8523849825) (lf 94568469331996)) (node (node (lf 91277957943850287122169870) (lf 7305577260705321746440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 2056415) (lf 3522881) (lf 1144001175227007006))) (node (node (node (lf 4899086345) (lf 9371810775139363586092) (lf 4899086345) (lf 4899086345)) (node (lf 1564861) (lf 7969885249331675054128) (lf 1564861) (lf 1564861)) (lf 7449976939) (lf 14228676692)) (node (node (lf 954862087519248516) (lf 1135007169977614390) (lf 954862087519248516) (lf 954862087519248516)) (lf 581699) (lf 16577880279) (lf 1144000075715018768)) (node (node (lf 125906229436549) (lf 1130534357481406472) (lf 125906229436549) (lf 125906229436549)) (lf 9003002018649834406084) (lf 3408153) (lf 9371729701549977747484)) (node (node (lf 12953460911) (lf 7305703361494888349704) (lf 12953460911) (lf 12953460911)) (lf 6241755165) (lf 3375457) (lf 105564793733166))) (node (node (node (lf 95118293049477) (lf 810743596881182766) (lf 95118293049477) (lf 95118293049477)) (lf 4362575901) (lf 13503584176538450182190) (lf 94568939520044)) (node (node (lf 3825393673) (lf 7896161332227578953792) (lf 3825393673) (lf 3825393673)) (lf 1035945575395639430) (lf 16443580601) (lf 94564442800144)) (node (node (lf 8486322024707295297670) (lf 1130512369932877872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798002144061571270) (lf 3227941) (lf 954848888547278876)) (node (node (lf 31339638464533) (lf 8707754990291166740488) (lf 31339638464533) (lf 31339638464533)) (lf 2089183) (lf 3252619) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 12885688384) (lf 1106053) (lf 1106053)) (node (lf 101716973740197) (lf 8707836055084459556872) (lf 101716973740197) (lf 101716973740197)) (lf 106994141370981130044981282) (lf 3416479)) (node (node (lf 774704907278172292) (lf 864786791067549742) (lf 774704907278172292) (lf 774704907278172292)) (lf 8389107757) (lf 1958123) (lf 107214061240366)) (node (node (lf 1261056277933637652) (lf 9371909865326282195008) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 48933166964745) (lf 135256306548920) (lf 864790088797028368)) (node (node (lf 15772000427) (lf 972885282054144068) (lf 15772000427) (lf 15772000427)) (lf 9076798001593970114710) (lf 3309863) (lf 1134992876326617116))) (node (node (node (lf 4630814725) (lf 14362083414) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855654) (lf 9076473702282449567758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906676933) (lf 878296495806578716)) (node (node (lf 26939175837705) (lf 7822239241346715402292) (lf 26939175837705) (lf 26939175837705)) (lf 8523358271) (lf 1908913) (lf 1135007172595253302)) (node (node (lf 12684861589) (lf 1135023662652096588) (lf 12684861589) (lf 12684861589)) (lf 12249124504285601153036) (lf 1139548161054572732) (lf 6443073552)) (node (node (lf 8707709976289488437388) (lf 1130534363923857512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778315) (lf 3522871) (lf 810734799445983262))) (node (node (node (lf 4765048839) (lf 9371756731943835041836) (lf 4765048839) (lf 4765048839)) (node (lf 4362543159) (lf 7969876235535350530084) (lf 4362543159) (lf 4362543159)) (lf 15638257831) (lf 89620801650718)) (node (node (lf 46732801187861) (lf 9371900851529957670964) (lf 46732801187861) (lf 46732801187861)) (lf 17114325151) (lf 16980549813) (lf 117660831187030)) (node (node (lf 303139) (lf 1130481580922486792) (lf 303139) (lf 303139)) (lf 14430134419) (lf 3326211) (lf 10469605404)) (node (node (lf 8781505959783715651726) (lf 6493929528659879837704) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2056395) (lf 3391821) (lf 9371909846634584522782))) (node (node (node (lf 1122436) (lf 954857684640301100) (lf 1122436) (lf 1122436)) (node (lf 1564843) (lf 7969885260326791331908) (lf 1564843) (lf 1564843)) (lf 68726792429645) (lf 16913031292)) (node (node (lf 47832447049751) (lf 1144014369366736950) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 16577781975) (lf 11677319184)) (node (node (lf 1368103) (lf 792710508485935116) (lf 1368103) (lf 1368103)) (lf 9003002018649834291348) (lf 3391773) (lf 9371756723147742019612)) (node (node (lf 12282405043) (lf 8560117987306438590472) (lf 12282405043) (lf 12282405043)) (lf 138553297895580) (lf 3539297) (lf 139649654702126)))) (node (node (node (node (lf 1597573) (lf 786504) (lf 1597573) (lf 1597573)) (node (lf 6936804533563976614036) (lf 8781695088973470040072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 9961448974183116652550) (lf 95663954657326) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12953559197) (lf 16040911023) (lf 1135002774548742190)) (node (node (lf 253979) (lf 6443073608) (lf 253979) (lf 253979)) (lf 57729259970569) (lf 1040507) (lf 1144013269854748688)) (node (node (lf 26941055131685) (lf 1130534361507938372) (lf 26941055131685) (lf 26941055131685)) (lf 53332287348809) (lf 3457325) (lf 10603823134))) (node (node (node (lf 10000375941) (lf 17046683744) (lf 10000375941) (lf 10000375941)) (node (lf 100617327796375) (lf 9076590795872761413646) (lf 100617327796375) (lf 100617327796375)) (lf 15369543845) (lf 819744752848519196)) (node (node (lf 1225005488064806920) (lf 864790089602433076) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 4228243487) (lf 16443662515) (lf 107215269396544)) (node (node (lf 10551816850382935736334) (lf 138546787385420) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1663119) (lf 8523800687) (lf 1144030862041055248)) (node (node (lf 26941189316623) (lf 7969624018563054534664) (lf 26941189316623) (lf 26941189316623)) (lf 1827037) (lf 3506491) (lf 819742000042917918))) (node (node (node (lf 10134610055) (lf 9371765739143089799212) (lf 10134610055) (lf 10134610055)) (node (lf 12953526455) (lf 7969876236634862157862) (lf 12953526455) (lf 12953526455)) (lf 16577781959) (lf 11544059948)) (node (node (lf 117108525670533) (lf 1144013269855109172) (lf 117108525670533) (lf 117108525670533)) (lf 12953575609) (lf 139104664461525) (lf 139651063988320)) (node (node (lf 1400995) (lf 1130500272620437512) (lf 1400995) (lf 1400995)) (lf 102762974726248130400632852) (lf 3547567) (lf 138548935098396)) (node (node (lf 35737416622125) (lf 7231862342004387381256) (lf 35737416622125) (lf 35737416622125)) (lf 6510321741) (lf 3473749) (lf 95669054717996))) (node (node (node (lf 7453250302387237781643) (lf 9298113870836938735660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 8707836088069808390212) (lf 1400987) (lf 1400987)) (lf 15906726061) (lf 810742501865848876)) (node (node (lf 118208171532423) (lf 1135012667535720512) (lf 118208171532423) (lf 118208171532423)) (lf 116561454579844) (lf 9372058511608756486326) (lf 14362001424)) (node (node (lf 100617059360903) (lf 1130531059349127182) (lf 100617059360903) (lf 100617059360903)) (lf 135804250415315) (lf 3522845) (lf 864776895462899740)) (node (node (lf 16308953267) (lf 8560172030501967134728) (lf 16308953267) (lf 16308953267)) (lf 6510338079) (lf 3260777) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 14362001484) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 6789068428839538032652) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 107213926793232)) (node (node (lf 96217938911367) (lf 1144009971320061998) (lf 96217938911367) (lf 96217938911367)) (lf 16980091061) (lf 17114718439) (lf 107214463926324)) (node (node (lf 1269899) (lf 1144030862041055304) (lf 1269899) (lf 1269899)) (lf 1663051) (lf 2056427) (lf 1135007169977434128)) (node (node (lf 90673421238059478307651596) (lf 1130522267014070342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510288981) (lf 3244337) (lf 138549069316126))) (node (node (node (lf 13221666949) (lf 783720899605282860) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 6493929535256949604372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986815079) (lf 10940039198)) (node (node (lf 12013723795) (lf 954862082686779444) (lf 12013723795) (lf 12013723795)) (lf 12953575599) (lf 2007157) (lf 116561319460936)) (node (node (lf 10671546511) (lf 9371909876321398472788) (lf 10671546511) (lf 10671546511)) (lf 1958031) (lf 1148555360443547838) (lf 6715326497336932417564)) (node (node (lf 61026049777679) (lf 7969633025762309292040) (lf 61026049777679) (lf 61026049777679)) (lf 1810587) (lf 3440961) (lf 9298023791147809767454))) (node (node (node (lf 13356032135) (lf 7896071249239915102252) (lf 13356032135) (lf 13356032135)) (node (lf 516139) (lf 7305793455477668479024) (lf 516139) (lf 516139)) (lf 197919140266084) (lf 12080930868)) (node (node (lf 954862087519248530) (lf 1135007169977581622) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953526449) (lf 69826975031351) (lf 783712100156669968)) (node (node (lf 99517413499013) (lf 1130522262853320712) (lf 99517413499013) (lf 99517413499013)) (lf 134704738771141) (lf 3490065) (lf 9297933718055750565916)) (node (node (lf 1369129474381430828) (lf 7969741112153366380552) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8389369941) (lf 3424599) (lf 138550008840236))) (node (node (node (lf 42334217707533) (lf 1135001672419639340) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548349) (lf 8707836089169320017990) (lf 1548349) (lf 1548349)) (lf 139104127590573) (lf 107213927055404)) (node (node (lf 963870385950048390) (lf 105559559340096) (lf 963870385950048390) (lf 963870385950048390)) (lf 12027736550504384708614) (lf 16577798329) (lf 783720896249823248)) (node (node (lf 1035927981531652258) (lf 1130531060959739942) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 135804250415255) (lf 3473695) (lf 85768350007324)) (node (node (lf 31339638579221) (lf 9076680864566774104072) (lf 31339638579221) (lf 31339638579221)) (lf 1827031) (lf 3285391) (lf 12214435894)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (node (lf 65424767508503) (lf 6493920524759159963662) (lf 65424767508503) (lf 65424767508503)) (lf 6778560549) (lf 734173611149213724)) (node (node (lf 783713206178758790) (lf 9371909855430677545006) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564735) (lf 1958121) (lf 100066497495094)) (node (node (lf 10478164998020038606868) (lf 139646433230920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 59928551661581) (lf 8389500989) (lf 1135012667535654928)) (node (node (lf 8707709976289488486564) (lf 1130537660177088582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564376788) (lf 3506485) (lf 9297942726354516951070))) (node (node (node (lf 2617319431) (lf 810742496027377708) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 9002803823975835500566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927719) (lf 819744752982736926)) (node (node (lf 3557007381) (lf 98962489573428) (lf 3557007381) (lf 3557007381)) (lf 12819292319) (lf 16443662517) (lf 139648916504652)) (node (node (lf 12953313437) (lf 1144031961552781398) (lf 12953313437) (lf 12953313437)) (lf 5839167571) (lf 8523849793) (lf 95667980976156)) (node (node (lf 96218744414351) (lf 8559955857719852957704) (lf 96218744414351) (lf 96218744414351)) (lf 1826971) (lf 3547567) (lf 954849988058906654))) (node (node (node (lf 9195012228) (lf 954857684640268332) (lf 9195012228) (lf 9195012228)) (node (lf 1548467) (lf 8560181059691454447664) (lf 1548467) (lf 1548467)) (lf 16040960235) (lf 14362894422)) (node (node (lf 1237015) (lf 1144014369366573110) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 16577880247) (lf 86867861291024)) (node (node (lf 810742502000967812) (lf 1130537656016338952) (lf 810742502000967812) (lf 810742502000967812)) (lf 8117540287063797563540) (lf 3424537) (lf 6715425576528734748700)) (node (node (lf 12953460909) (lf 7969786148149640167432) (lf 12953460909) (lf 12953460909)) (lf 8389369885) (lf 3408225) (lf 11677564974))) (node (node (node (lf 774704907278172292) (lf 9371756733043346669614) (lf 774704907278172292) (lf 774704907278172292)) (lf 4094074925) (lf 1648378493627318318) (lf 1135001675037114412)) (node (node (lf 3825377289) (lf 954868680561950784) (lf 3825377289) (lf 3825377289)) (lf 48933166964805) (lf 16443449529) (lf 1135001672419213328)) (node (node (lf 1400875) (lf 1130511270958104632) (lf 1400875) (lf 1400875)) (lf 8191327264458147414166) (lf 3326245) (lf 85768350040092)) (node (node (lf 64325255864357) (lf 8781541966586139164680) (lf 64325255864357) (lf 64325255864357)) (lf 1826975) (lf 3277175) (lf 139650191573046))))) (node (node (node (node (node (lf 1138821) (lf 138551351017536) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 8781623031379431981064) (lf 134702322573461) (lf 134702322573461)) (lf 1892581) (lf 3441021)) (node (node (lf 94568470126724) (lf 864786792409727022) (lf 94568470126724) (lf 94568470126724)) (lf 8389107741) (lf 16040943791) (lf 95668450983982)) (node (node (lf 1261056277933637640) (lf 1135012667535917120) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 57729259986953) (lf 1108019664322756792) (lf 98961147199504)) (node (node (lf 11745452171) (lf 1130522266879852612) (lf 11745452171) (lf 11745452171)) (lf 1777753) (lf 3326247) (lf 9372080982320913285148))) (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 6493992582353198022670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676901) (lf 783715955829489692)) (node (node (lf 10035244958226898321416) (lf 819754094670823476) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4228309039) (lf 130857723297968) (lf 1144014371850010678)) (node (node (lf 14832345237) (lf 1144030862041055308) (lf 14832345237) (lf 14832345237)) (lf 12249124504285601103884) (lf 1139548160517701820) (lf 139646433067024)) (node (node (lf 1433647) (lf 1130537662458789992) (lf 1433647) (lf 1433647)) (lf 680011) (lf 3359035) (lf 7822230222052832739358))) (node (node (node (lf 9597689991) (lf 7084369473998944649260) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 7969885242734605287460) (lf 4362543157) (lf 4362543157)) (lf 16577847527) (lf 107212987695134)) (node (node (lf 99516339626131) (lf 963869282746941492) (lf 99516339626131) (lf 99516339626131)) (lf 1581121) (lf 16443547861) (lf 138549404860512)) (node (node (lf 319523) (lf 1130484879457419272) (lf 319523) (lf 319523)) (lf 64327135043605) (lf 3350935) (lf 116558702215196)) (node (node (lf 8781505959783715618958) (lf 7231799291609604079624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9224371956932425629850) (lf 3457357) (lf 1134993975838244894))) (node (node (node (lf 1006739467) (lf 94564443062316) (lf 1006739467) (lf 1006739467)) (node (lf 2056383) (lf 8560181070686570725444) (lf 2056383) (lf 2056383)) (lf 68726792233005) (lf 17046986878)) (node (node (lf 118208171532435) (lf 9372080996614564446262) (lf 118208171532435) (lf 118208171532435)) (lf 46734412161093) (lf 16577781943) (lf 12214255632)) (node (node (lf 10847144907794593103878) (lf 972854491231772684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1761367) (lf 3440925) (lf 7822239228152575868956)) (node (node (lf 12148170899) (lf 8781478916191355863048) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3195235) (lf 12080218164)))) (node (node (node (node (lf 1138823) (lf 16912449608) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 7969633027961332547596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876069) (lf 3506559)) (node (node (lf 96217938911371) (lf 1135002771931070510) (lf 96217938911371) (lf 96217938911371)) (lf 16980123837) (lf 2089199) (lf 1144009973803499566)) (node (node (lf 1286299) (lf 139646433067080) (lf 1286299) (lf 1286299)) (lf 57730333745161) (lf 2072827) (lf 864791188308672528)) (node (node (lf 59926672416805) (lf 1130537660042870852) (lf 59926672416805) (lf 59926672416805)) (lf 6510288983) (lf 3506477) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 8707691943194918322190) (lf 105015642742935) (lf 105015642742935)) (lf 9003074085041038983332) (lf 107212853313564)) (node (node (lf 1225005488064790536) (lf 7822284277342989189172) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 8523341871) (lf 16577880275) (lf 1135014321366990912)) (node (node (lf 10551960965571011592206) (lf 139646433230924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1827015) (lf 115457101795695841518534718) (lf 138546787385360)) (node (node (lf 61026184060967) (lf 6124958618387998687240) (lf 61026184060967) (lf 61026184060967)) (lf 1810643) (lf 3350935) (lf 864777994974527518))) (node (node (node (lf 11208351879) (lf 864785691287486508) (lf 11208351879) (lf 11208351879)) (node (lf 12953526453) (lf 7969885243834116915238) (lf 12953526453) (lf 12953526453)) (lf 16577781927) (lf 13087637548)) (node (node (lf 117110136348821) (lf 9372080995515052818484) (lf 117110136348821) (lf 117110136348821)) (lf 12953575601) (lf 139104664330421) (lf 1144052854756982908)) (node (node (lf 1466531) (lf 1130504670667014152) (lf 1466531) (lf 1466531)) (lf 102762974708232082422267924) (lf 3244303) (lf 139648446742556)) (node (node (lf 26941189365777) (lf 7305649318299359805448) (lf 26941189365777) (lf 26941189365777)) (lf 8389402717) (lf 3490133) (lf 105564659515436))) (node (node (node (lf 1155085) (lf 9371900847131911159852) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 8781623064364780814404) (lf 2056363) (lf 2056363)) (lf 16980484325) (lf 878300894926897196)) (node (node (lf 118209782210711) (lf 1144019866924679232) (lf 118209782210711) (lf 118209782210711)) (lf 125357547602052) (lf 16577896681) (lf 786448)) (node (node (lf 127005875364007) (lf 1130531059885998102) (lf 127005875364007) (lf 127005875364007)) (lf 122610110881991) (lf 3359007) (lf 7822284264148849655836)) (node (node (lf 8929043885775664726162) (lf 8707745983091911983112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8523604055) (lf 3342697) (lf 139650057355316)))) (node (node (node (node (lf 1204363) (lf 786508) (lf 1204363) (lf 1204363)) (node (lf 31339772796967) (lf 8781316788803793485836) (lf 31339772796967) (lf 31339772796967)) (lf 7315693637) (lf 100066497314832)) (node (node (lf 10671480967) (lf 954858784957300782) (lf 10671480967) (lf 10671480967)) (lf 12684992669) (lf 16040911023) (lf 98966986031156)) (node (node (lf 1286173) (lf 117654187327560) (lf 1286173) (lf 1286173)) (lf 1925323) (lf 2072701) (lf 1144014369366392848)) (node (node (lf 90673421238057828838834188) (lf 1130531063107223622) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5973385289) (lf 3375413) (lf 139648580960286))) (node (node (node (lf 13221798021) (lf 9371729710346070769708) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 9076770943156391444500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274567) (lf 774708756708950046)) (node (node (lf 7748434236364146507923) (lf 98962489540660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575583) (lf 68727329169461) (lf 116553870311459)) (node (node (lf 12819095703) (lf 1135023662652194900) (lf 12819095703) (lf 12819095703)) (lf 13624729743) (lf 1148555359906676926) (lf 7084261378811794538524)) (node (node (lf 91276186993368266130636814) (lf 6124985639985762959368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1827027) (lf 3473729) (lf 9371810767442782191646))) (node (node (node (lf 7305658333200028598407) (lf 864785692898099244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 417835) (lf 7969876242132420296752) (lf 417835) (lf 417835)) (lf 1908967) (lf 12886237248)) (node (node (lf 954862087049461892) (lf 954863182198439990) (lf 954862087049461892) (lf 954862087049461892)) (lf 869299194305118384) (lf 13798700558169410289718) (lf 85768349646864)) (node (node (lf 125906229502117) (lf 1130531058946473992) (lf 125906229502117) (lf 125906229502117)) (lf 134704738771093) (lf 3522833) (lf 9371720694350722990108)) (node (node (lf 106114751783085) (lf 6789194527430081380360) (lf 106114751783085) (lf 106114751783085)) (lf 6241820701) (lf 3391835) (lf 139649520484396))) (node (node (node (lf 42334217805837) (lf 1144008871808598060) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575925) (lf 8781623065464292442182) (lf 4362575925) (lf 4362575925)) (lf 1135037413930598572) (lf 954857689941966892)) (node (node (lf 963870386419851398) (lf 1135012667535753280) (lf 963870386419851398) (lf 963870386419851398)) (lf 15503909063) (lf 16577667257) (lf 810742494416699408)) (node (node (lf 1035923583015338118) (lf 1130504673351368752) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 118211661586583) (lf 3490079) (lf 1134992876326420508)) (node (node (lf 29140480991253) (lf 7969885227341442498568) (lf 29140480991253) (lf 29140480991253)) (lf 17114587351) (lf 3342703) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 14227865684) (lf 1597587) (lf 1597587)) (node (lf 65424633258023) (lf 6124994650483552600078) (lf 65424633258023) (lf 65424633258023)) (lf 15638241477) (lf 10940022812)) (node (node (lf 9346855575561) (lf 1135002771931267118) (lf 9346855575561) (lf 9346855575561)) (lf 4362592311) (lf 1941737) (lf 954863187500105782)) (node (node (lf 10478164998020038606860) (lf 1144052852273938504) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12249124504285601153092) (lf 114852565098911132447113276) (lf 1144019866924613648)) (node (node (lf 8707655931444491223180) (lf 1130538759688732742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761939) (lf 3359031) (lf 9371729702649489375262))) (node (node (node (lf 1543626759) (lf 7822230229749414133804) (lf 1543626759) (lf 1543626759)) (node (lf 1515577) (lf 9076590800270807924758) (lf 1515577) (lf 1515577)) (lf 7986798631) (lf 107212987498526)) (node (node (lf 5704491029) (lf 1135006070465986612) (lf 5704491029) (lf 5704491029)) (lf 17114325175) (lf 139104664576213) (lf 963886881576763476)) (node (node (lf 1294492) (lf 9372081014206750490710) (lf 1294492) (lf 1294492)) (lf 14430150867) (lf 8523620417) (lf 98966515908636)) (node (node (lf 7010555477762724118670) (lf 9002677715489687502856) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1728715) (lf 3162439) (lf 1134993975838081054))) (node (node (node (lf 9195012228) (lf 94564443029548) (lf 9195012228) (lf 9195012228)) (node (lf 1548459) (lf 7305793459875714990136) (lf 1548459) (lf 1548459)) (lf 15906726059) (lf 1335392)) (node (node (lf 3691241495) (lf 954863183003811894) (lf 3691241495) (lf 3691241495)) (lf 1630403) (lf 17114783975) (lf 1134993975837704208)) (node (node (lf 1026919682631049378) (lf 1130538755527983112) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9003002018649834406036) (lf 3473689) (lf 7084360458003596869660)) (node (node (lf 105564995961004) (lf 8560081958509419560968) (lf 105564995961004) (lf 105564995961004)) (lf 16980353237) (lf 3440993) (lf 116559910174766))) (node (node (node (lf 85771370446980) (lf 819750794525327406) (lf 85771370446980) (lf 85771370446980)) (lf 4094074909) (lf 1648386740300103726) (lf 1144008874291871788)) (node (node (lf 5973155849) (lf 9371900858127027437632) (lf 5973155849) (lf 5973155849)) (lf 57729259987013) (lf 15638143161) (lf 1144008871808172048)) (node (node (lf 3154485291) (lf 1130531062167699512) (lf 3154485291) (lf 3154485291)) (lf 9076798002144061571222) (lf 3162407) (lf 1134992876326453276)) (node (node (lf 93089501971846011145191444) (lf 9002902895471056437256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 17114587295) (lf 3449251) (lf 12885491776))))) (node (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 9002983960264349253640) (lf 134702591025301) (lf 134702591025301)) (lf 1876163) (lf 3539325)) (node (node (lf 1171471) (lf 9298023799943902789678) (lf 1171471) (lf 1171471)) (lf 12953559221) (lf 17114718439) (lf 954858789453594670)) (node (node (lf 1261056277933621256) (lf 1144019866924875840) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 57730333745221) (lf 134155989614776) (lf 98962489376784)) (node (node (lf 15772016811) (lf 1130531062973005892) (lf 15772016811) (lf 15772016811)) (lf 48934106603593) (lf 3391789) (lf 98966650126366))) (node (node (node (lf 10000343173) (lf 139652339056726) (lf 10000343173) (lf 10000343173)) (node (lf 101717107859607) (lf 6789194530728616263694) (lf 101717107859607) (lf 101717107859607)) (lf 16443547845) (lf 810737553593761820)) (node (node (lf 1224988445433233416) (lf 9371765743541136310324) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 4228309023) (lf 7986913395) (lf 963877535526600768)) (node (node (lf 8117414155484147122316) (lf 117654187327564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1663175) (lf 9335178535360133824700) (lf 116554675683344)) (node (node (lf 26941189349415) (lf 1130538761970434152) (lf 26941189349415) (lf 26941189349415)) (lf 679963) (lf 3391803) (lf 9371756724247253647390))) (node (node (node (lf 10134560903) (lf 819749695282135084) (lf 10134560903) (lf 10134560903)) (node (lf 106115288719541) (lf 6789194543922755797030) (lf 106115288719541) (lf 106115288719541)) (lf 16040911047) (lf 1134996726899245086)) (node (node (lf 117108525670547) (lf 9371909858729212428340) (lf 117108525670547) (lf 117108525670547)) (lf 4362543153) (lf 16443547829) (lf 138551552344160)) (node (node (lf 1351843) (lf 1130485978969063432) (lf 1351843) (lf 1351843)) (lf 102762974726248130400632900) (lf 3449251) (lf 117658213859356)) (node (node (lf 8781505959233624260750) (lf 7305586267904576503816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810525) (lf 3391829) (lf 1144001175227203614))) (node (node (node (lf 9597722763) (lf 1144008871808434220) (lf 9597722763) (lf 9597722763)) (node (lf 1466539) (lf 8781541999571487998020) (lf 1466539) (lf 1466539)) (lf 13429788191944845590572) (lf 17047249022)) (node (node (lf 118209782145171) (lf 954868679756546112) (lf 118209782145171) (lf 118209782145171)) (lf 125908377182341) (lf 16577650871) (lf 12885426192)) (node (node (lf 10847144912192639614982) (lf 1130531059214909452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 103367511432038939215151126) (lf 3473693) (lf 819740900531290140)) (node (node (lf 16308936883) (lf 7305793433487435923464) (lf 16308936883) (lf 16308936883)) (lf 6510338135) (lf 3342691) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 17046683720) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 6051198665889813790732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7315726437) (lf 3178881)) (node (node (lf 10671480971) (lf 1144009971320029230) (lf 10671480971) (lf 10671480971)) (lf 12685058221) (lf 17114718383) (lf 819754099167117364)) (node (node (lf 1302683) (lf 116554675683400) (lf 1302683) (lf 1302683)) (lf 12101460469257547055112) (lf 2089211) (lf 100060658843664)) (node (node (lf 59926403915789) (lf 1130538759554515012) (lf 59926403915789) (lf 59926403915789)) (lf 5973401673) (lf 3359023) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 7084333445201925619756) (lf 13221601413) (lf 13221601413)) (node (lf 135801968320663) (lf 8781478919489890746382) (lf 135801968320663) (lf 135801968320663)) (lf 1892455) (lf 954852741669879836)) (node (node (lf 10134659219) (lf 7896071253637961613364) (lf 10134659219) (lf 10134659219)) (lf 8523341855) (lf 16309182643) (lf 1144021520621748288)) (node (node (lf 10551960982613777399830) (lf 1144052852273938508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1958087) (lf 1148555360443678942) (lf 139646433230864)) (node (node (lf 61026184060943) (lf 6493893499862860808200) (lf 61026184060943) (lf 61026184060943)) (lf 1810635) (lf 3375425) (lf 7822284265248361283614))) (node (node (node (lf 11208417415) (lf 864785691555921964) (lf 11208417415) (lf 11208417415)) (node (lf 105565532897460) (lf 8707691961886615994416) (lf 105565532897460) (lf 105565532897460)) (lf 15503777959) (lf 11678277678)) (node (node (lf 117110136283269) (lf 864791189114060854) (lf 117110136283269) (lf 117110136283269)) (lf 12953559225) (lf 9298262528114529304756) (lf 1144052856904466556)) (node (node (lf 1351717) (lf 1130511267736879112) (lf 1351717) (lf 1351717)) (lf 102762974726248130400518164) (lf 3408145) (lf 6420241642551826022428)) (node (node (lf 35737416622097) (lf 7969732104954111623176) (lf 35737416622097) (lf 35737416622097)) (lf 6510321693) (lf 3539285) (lf 11543347244))) (node (node (node (lf 24740957921293) (lf 963864884700430380) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056347) (lf 8781695121958818873412) (lf 2056347) (lf 2056347)) (lf 15906676909) (lf 819749701120606252)) (node (node (lf 819742003734659206) (lf 954868679756578880) (lf 819742003734659206) (lf 819742003734659206)) (lf 1026937276495052932) (lf 16577896633) (lf 16912449552)) (node (node (lf 127005338427527) (lf 1130511269750145062) (lf 127005338427527) (lf 127005338427527)) (lf 135804250415303) (lf 3408159) (lf 864776896805077020)) (node (node (lf 1482805) (lf 8781532959386884407304) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 3342701) (lf 105565330604086)))) (node (node (node (node (lf 1335435) (lf 16912449612) (lf 1335435) (lf 1335435)) (node (lf 31339772698647) (lf 6789194529629104635916) (lf 31339772698647) (lf 31339772698647)) (lf 7315693605) (lf 13086818320)) (node (node (lf 11745222791) (lf 9371900848231422787630) (lf 11745222791) (lf 11745222791)) (lf 16980091053) (lf 17114718383) (lf 1135006073083625524)) (node (node (lf 10478020865789331144716) (lf 1144031961552699464) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1663115) (lf 8389566573) (lf 105558217064464)) (node (node (lf 130303739076749) (lf 1130533262130511942) (lf 130303739076749) (lf 130303739076749)) (lf 6510288969) (lf 3391797) (lf 9371720695450234617886))) (node (node (node (lf 7231862348606289805445) (lf 7084360466799689891884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 6494001593950499291158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047274535) (lf 783715955963707422)) (node (node (lf 1220629) (lf 1135006070465953844) (lf 1220629) (lf 1220629)) (lf 17114341567) (lf 16980549875) (lf 116559171977292)) (node (node (lf 12819095695) (lf 1144030862041153620) (lf 12819095695) (lf 12819095695)) (lf 14966907023) (lf 9408965512754617893054) (lf 9371657643955939688476)) (node (node (lf 91277957943850287122169894) (lf 6789068426640514777096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1827019) (lf 3506497) (lf 1134993975838048286))) (node (node (node (lf 1122313) (lf 9298023798844391161900) (lf 1122313) (lf 1122313)) (node (lf 94905178124558540946620442) (lf 8560172052492199690288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1908965) (lf 13087801408)) (node (node (lf 7822230220957683957892) (lf 100062001201206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 565315) (lf 17114783987) (lf 1134992876326060048)) (node (node (lf 125905692565637) (lf 1130533257969762312) (lf 125905692565637) (lf 125905692565637)) (lf 121510330671253) (lf 3375385) (lf 783712103512260636)) (node (node (lf 11879702701) (lf 7231916385199915925512) (lf 11879702701) (lf 11879702701)) (lf 8389369933) (lf 3318163) (lf 100067235512366))) (node (node (node (lf 95118293049483) (lf 9372080991117006307372) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362575917) (lf 8781695123058330501190) (lf 4362575917) (lf 4362575917)) (lf 1957999) (lf 954870334929666092)) (node (node (lf 7896026205551422750854) (lf 1144019866924712000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14430036103) (lf 16443580633) (lf 864785690750451728)) (node (node (lf 1035927981061849222) (lf 1130511270421233712) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135804116066455) (lf 3178789) (lf 1144000075715379228)) (node (node (lf 64324987412517) (lf 8560181037701221892104) (lf 64324987412517) (lf 64324987412517)) (lf 14967038111) (lf 3482023) (lf 12214599734)))) (node (node (node (node (lf 7158066364012550996100) (lf 138552693194836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 6493929531958414721038) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 13087506460)) (node (node (lf 26939175854093) (lf 9372080992216517935150) (lf 26939175854093) (lf 26939175854093)) (lf 4362592303) (lf 15906709681) (lf 100066497658934)) (node (node (lf 85837127663780156267462668) (lf 963886874261880908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12249052438445024641036) (lf 1139548161054703836) (lf 6443040784)) (node (node (lf 8707709976289488486540) (lf 1130531064315183192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 761931) (lf 3408183) (lf 6715425577628246376478))) (node (node (node (lf 2617368583) (lf 810742497369554988) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558581) (lf 8781478923887937257494) (lf 35737953558581) (lf 35737953558581)) (lf 6912794663) (lf 89620801486878)) (node (node (lf 5704687637) (lf 1144013269854945332) (lf 5704687637) (lf 5704687637)) (lf 12819226783) (lf 16980549861) (lf 116561319559252)) (node (node (lf 1573022) (lf 1144052852273938528) (lf 1573022) (lf 1573022)) (lf 16309199059) (lf 8389402689) (lf 100066027552796)) (node (node (lf 8781505959783715651750) (lf 9076464691784659927048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2056403) (lf 3293511) (lf 1144001175227039774))) (node (node (node (lf 9195012228) (lf 1135001672419442732) (lf 9195012228) (lf 9195012228)) (node (lf 2056381) (lf 8560172056890246201400) (lf 2056381) (lf 2056381)) (lf 9224444023324234301610) (lf 1597536)) (node (node (lf 5838725143) (lf 963870382258569270) (lf 5838725143) (lf 5838725143)) (lf 1663171) (lf 17114783959) (lf 1144001175226662928)) (node (node (lf 1026915284114751620) (lf 639588121155059724) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9002984002601856041108) (lf 3522841) (lf 810733699934355484)) (node (node (lf 1466419) (lf 7231952413996934955016) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3473761) (lf 11677728814))) (node (node (node (lf 94567463469188) (lf 819750796135940142) (lf 94567463469188) (lf 94567463469188)) (lf 8389107765) (lf 1648386740300070958) (lf 810743601377476654)) (node (node (lf 1261038683465875464) (lf 963875879816708160) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 40136939708425) (lf 135256306680024) (lf 95663954444304)) (node (node (lf 11745468587) (lf 891820488761327684) (lf 11745468587) (lf 11745468587)) (lf 9076770979996205891734) (lf 3211559) (lf 1144000075715411996)) (node (node (lf 93091568025198314593337380) (lf 9076689871766028861448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1585320401457348696) (lf 3187075) (lf 12885524544))))))
set_option maxRecDepth 524288 in
private def p15170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x167e2a1859f044116562c68a7b023d0e9e0f08241040216542cd85a50b5a0e9c1a54af785322a5a579c5870b2e2bca0ffc255031607fa57ac48f0a612bce0c9825504012bc6261852295670e841a5416b82d62aca577c46f08d6102a576c5a10ae12bae224817295d315ac2e74ae7867a0dea572c471152d2b8e05d811a83ef07dc2d24ae183c216920cac1f703292b7e13d83d100ea030c08f4adb95b603fa56ec42902b92b6e2a98558958301cc04481cd02622a06054860b8aa215ca301c02d02bd175e169813e895712ac0f6447d805e0baa215c42b08f911fe0c4827088fb00d4177436d864e0da61b68369078910ee0d985d6866f0cd419b438188760e02200c47d080211fa2fec44f02e917ee21481608bcb0cf42f245eb958605d40b08a8502bd16a615882d48b4f162c2d344d589aa16a42f545f7830e102a2fac2c515b117ce1fd81388bcf0fec15d81388bc300fc56045d7886e05922eac44705f1173621182ec8b8b113c17c45bb85b617d22bdc04b0af512a616d84a889971434265411b8212046a095c10b025504c608581308a3b142428e411d8212047208fc109023d045e08481168233042408c452d847e2a02097c10b025d04b6085812c82d305140b44165828a0592179c50b0a590b6616c82f28b4716ec2d1456b8b7615aa2afc5bb0abd15562dd85548b5b17842e640018b5a00022dfc5d70b7d170e2fb85c48b8317dc2e045518bee15422ccc5fd0b310ea630183a88a87180c2a145ab8c06170a2cec60b0b3916a62f985fa8807179c20143a98baa0ea212bc5ab04ad169e2d482568a87169c12b40018a86000219fc511067d2a662878a9895630b6c5584aaf809e2aba2a2c0510a892aae0268aaa816b044405a44b18a2212c20c4c14b031114be287852e8a67143c2994175829205d20b9c14902e5049e086812682c3051c0b0415d828e05720afc14702bd05c60a4817085d70b6c175445f8a26117a291c50d0a45148628685208a3f143428f42f985ba0be20f6c14d03d9056e0a3815a8273043c09c45278a1a149a176c2db05d90ba616d82e8845f013c117449787f2125a1bbc44b06ed2b1e0278ac6810b143c042417980a605e2553c2db154d068e1338263046506760ce825d0345022e032808a95b304a409f460188461802542c2b9150915a62b482570bc216aa2c2c5ad0b092b1615f813e954b011402e422f829208bc55245c7877a0e0a114c149045211340b94177829205da2b1c6030b8d0d5e2b182c886a30d5c1a84a9582922a521c0c14507012a561138a94958310dc5604537958a171a0bbc44d02ed125e24b8536866f0cdc1e2437785ba01441bb82f88beb00cc176447b88f616142d685f48b4b182c2d28256958305145604ad782922a521b1c4e7046d0d7e1af83ad06c52b56013805c95a7139c1bf43b7877a0edc1bc4ad1804a0172567c3bd06f1180616d8600959b06b43f14601805e0bb22f2c3f30789135e26b840a887b18042f2840282cf051401d843d02cd05de11481769597154c2b74ac9830e09c2563c443155d2b1630185db07fd2b0e0a48176958306ac0b242398472161255fc1510bd10e060d6816486ff0dfc1da83808bdb0cf41be44a98952109c20545c9805604842e442398b5a17b42294237846e098411c4abd804a17fa2fcc0290092017a2a6c5f90a992aee003800301dd2a560298a9495330fe4246852e85830b0454c4ab7956e2ae629f853d10592ade414853b10552ad61d883ab057a14ca07ac02500b6003403f40f181ea003c078453189c214c22c5c5f70b1506e60be81b886a30d441e24ab3857208c2033c067013517fe033807e864b0acc19245a18bfa16820c0c19b0346060403e45c980ce01f219fc33f096116f60a58181003d059e10c81668b2717e42c945358bfa1722256c40b0a2212b41e241518bfe16f20a1c14302a114960bf80690135132e2668522810b0ff41618534810302040028084897b042c15380dd025d0e7e26584bd08150c960bf81d503850c86190839f0649108628782b70a690d9e1b385470ae1036628685230a4a12a4210840a81a70764252406381a6001c06c406180c6000c0304ab180660baa2adc5fd0ab514de1608536955f0524557454585ba1512557c22702ed14c615e8530955b05242218174955701a40dd809a8be30a2c09e40f383d609c2057c0af01e514de287853685df0b6c17743758bfe17c2196c327065a0dd41e24aa7885600d4176457b826603bc00a809a8a8b0dc417c41138a8a15ea035c11300d52a7e1988aa68adb2a7c2b64aa98a1e14d2553c32f03852a962268176816702cc0774aa3815e03ba550c09903852a7e30585d8953b032c063801e953705fc0e14a998a1e0fe424b853482f305242278178952f14342924a95889e05da2e8c60b0ba1174e2a985da8b0f180c2c345478a8e174a549c5990bfa1592298c50f0a612a460bf81be951f052c0a68270951b05fc0cf4a81853a2a022b1c5b10aa7180c2b145498a92154a545c2010b62165e301859695130b7c17083c4950f0cec1b34a8583c605fc1478270950704241ed811a90fb0a7c14e887c9503078411245b98aee15f62ff857c8a97152c2dc45918bee16422c7c60b0b1d29fe19e835c94fb182c2b645758bc215d2304c60b0c1129ee2a4856894f302a42b186030a9d) (q (ReplayFast.packedGroup 6 0x28ce16a82b5027921560e781cd10a928be5b3819293ab27543a44a2d858a05024eac9d5028128ae02580ee943b0e6453f49d58fbe0a1c514813d056a0b540e48a1d03c60834107814f016e2884140806f02fa275408b4a1d850e1f7c09e82b505aa07245148829021214241428a2100de05f426d85610ace162c0c8814f041a077c2d28aa9143928a6261874910521f7c5108281039a05f426d85670b16288e5a38814944301143e84a1d854a0ab447149d596ce06424e1c56f0ae6150c2c88b2e938315ac5ca49af85560ab43e349ad856e2aa2306c1090ad117260be856884131f7c0e687d0808b01141048b0f098601122c7c46115ed082610481408af716ac2a8832301520c4c58a451b86460e941a5451986760d9e1f7836687fb0f541fe444595ee05021fec0bd023503662868b37010a0ff422280d8885702744ea437396a2200a177c2b305a908261268208843b0bbc215802f0331082602281db051e0b5415a8208842b04cc19c420996e604f20f3c471094901165bd804505662b120d8c285166103f65cc8570808b2dec02282b7058604fa07dc285150501162c7880316f60b2c5bd82b1008a2bac0b98b0302e2013c15882b50fee2db43c8882b01ba288c2958a20808b2dec15880450fed03c61a084d90976079a023caef08be102a022cb7b056a2e74158829b04c6098441487df16da1e4441584e502160fc42b785750c1a037402280f1143a011c0d889ac81e3142407881ad034e0bcc10c821d145e150c28d8499145903c65138a1f043203c40238a2b135e0dcc07e8a28808b1e4406e83f102161f7c2bd804501f627040d8c059101503ee07d8a39035a0ccc51f40fb8a120a3c10a821905e606b40d889c30a8603ec28c8a33147608242e44b9d859a2dea0a9c04f1659011602281529737078c1184b998ab604125bdc58f100609345bd4b9794fa2e0a2e4c5c903312e56303851c972701f40cc4b7b8b1e2dec4014b91826217ca5bdcb7b051e0b52292c3ab075e0ce2033c52500ce067a2aec1df0a85054e1478ad515a2016c0a9820b04ce0662055c0ab0aa215725c7c271078601aa5bdc1db171d2b6e1428adb1505011e147804700b6054c5bd4b8f8b1e200a50cca1913b60274514458f858a163a5c6c59d0aad2e2e2708b3697130e540834b8783ae05fc5434b7d82fe2a8609f8a87857e2a822c7cb7d1051088e1c48a86836f163c2ce81b70a56088a5c2c4e701da08d25bec53b16f92e0e1f884bc845308a4575817902e22c0c5c0c04f0b8d2dfe0b9817902e2013c1bf4b7d827e2ccc4154b7b804e082a5bcc2430fed2dde2c58572954312445504b7588e22cd25b4cb6903212dce2618b0e96e301cc4954991967a26441fa4b6f88e22bda06cca8901b12db63ef80890f212dae172832083cb05340f24b5f8a26060c13845b7851e0554263820c89cb0fc4272458d8b6e02aa2a4c0a90a921632098c09516bd024e1558130811b024c0464b69829e082a5a6c08905562d325b3c58b0acd2d9615e8aa987f212345544b63809e05d25b0c0c50192007a5afc08f003d0236046801e91bf237c06f87aa83cf079c2584b5d841a083c018815e96b70f5c1ed877a88bf0c5422f41e583ca007a5acc1d10fa116de2a485b696af06fc5a981c28bef2a3c2fb827096ab061403f4833839e07444194b53809a2b0a272c08902610846272821084070a3c1014b51839e1f7a0c4c08701b617ca034c0690311080e0cd820304e12d3e599813e968f11945a34b4d87de04c25a5c55316612d2606d810489b70f6c589416d8816136c0b6823289cb099c0d044db89b613942054b4780e6064a5a2c4830912102a242c4850916102a560c2ab158107fe13d81fe9687109c174412d87de04b2571c27d15c510ee01d843a96770a045944b3585262cd226ec28509b9124e1fc8492965b0fec59d4205840a2cb2587c3e1161d171602985c496530f645944b4187b20d5c5944b3f8196049a59ec27703a20b22598c3d916612cee15f80990271123e24780848bcf03b42f3436786ce04ba305c1310c1602aa59cc3ef01be04ba59bc3fd058614ca59ac4c30a412cce246808489bb0f6c08e4493892613742974b3180e2047226bc4dd09ad2cbe10a81b4965b02c4255441b8046106c0a14197805a10940cb815e86a7109c1a94b2b956e200a2fec0530bf926462c585b49307093416a44df89be0de24bfc4b709611bce379830305fe260a379c97f06122642339c0750de50d4e1a982e88b7f130429145838b0616fc16c4623858e1f3223dc10d021e04f20b2c47b02c9184e339862300e2184a096c0df0259132e1ee829309952ca603a811c964f0fdc27380ed06f92c9614c83e1161e2a5c25b8b1a964716842d94b21829605240de435f879e2b8a067c0cf09920d7a58fc0e501d6007a1d4c3e90a1604241e783a8963b06140e14b1b88da11a42054b1987ce0fa44814b17879e2c4a2aac5550bc52c5604383388b8f0fcc2e3833896270a04037811c96230f7c2608b0f8532148a585c33b07120d2a57bc3e115ed0fd613b81cb1615071626f83f50a6507060e2826303812c3626f8a98892f137c24b4b0b82fa064a0b9c44d02e52c2625a8200960f0d0c05a4b05851a2a5a581c04d02e12c061bb85c504652bfe18b806a95fb130c1064afb884a057257cc4e10a65) (ReplayFast.packedGroup 6 0x11ca5adc3cd16b50d7e13e835e95e709ec5794b4185022d02580c0511601239e1cb839311cd2dee273837896f30a8c14f829d110120261cb839310112dc6140811c96db0fa41f587948d7b0e2c1c886bc96d30fa41f583e70f852d9e1f483eb0dbd024e044809294330fcc1bd4a0d889e102a051c39710c1027e50c809f1366028c5064b61845e0de2530c3cb0792204252dc9df05fa278252bca5705fe296a52fca5f05fe298255fcabf05b105562638154806b00d4175415582aa10b2023c40b0306011a500ca6913bb27a45b38a00935727744eb82fd13b1027e04f80a113552b3e5678338800f0054003807e8a4f0f842934a71879a0f2c40b4a6996c229a417f8a7096cf0bf44fa4b61860a0c2c53147cb87960f24477429187261c620f2c29116c207943e54b5187260e3447c41cb8dfa1c040e5871c84230f3c1e583c90ef100d601a8210967f0aac4404b2f87262082595c281050a2caa096c12d0bb11df61e683cf07961df2373c5531675108e21182e88dc715b40974211851e00bc0198210864f0cf42f2832706f51b8637087d90dce1f32370c6e10dc52cae1cb885e8dcf07343734b29879a0f2c1e489228f97049c00f83ad01691b9612186e48dc712e437146e183a2073c3e5430f872e016418744b983961b82215c4b9085507e61ee81f896470a8c15087c696430aac59c48df83c22a32064c0c911bd28ae25f8a2a962b1fdc3f4823f10050366161810d0a1e0a6406c44c5853a131225fc015001e026a239c473097e14821f7c8c1071223120c8c2a707dd047e1ee8358818304240608191023d01e61ef829500f22cfa179c2a905e5182e044860a89cb0ab42724afb87ee17b256ecadd15f61482584c28d13830ac44e04af9851a16fa578c275040102e615f80b895db09d413b883e95c303b45964aa984ea07841648aa90b61015607582f700a92b6e13683c495a313641a08378959313642718aee9553165c550c0bf0401069e0d38220895b112c2564a93817e2c2a471c2a7055e238a546c17d04f6150a541c27f0a3928fe1208200800b001400a80d48a07139c1cc8502898b08fc262447584fa11d425d42258482089251dc2a515c1289e0f08568890b121457146a984fa12ec54986a8895f12bc1a181ec944714ec3e241fd848207f2179c3ed05e5285e19984a49383092c16a45bf87ba16fa23ac0c308e925d614e82a311c5169e5498116888312fc28f42558882102a0fcc4c10a3d07ce04385e6832307e40f985a70321030613d80c083e307842b48b28837b062c2d240c18ac2159c2d2858b04aa07c40c840b98b3a16940bd8b2d0132036c0de81630441000605c80c10001241612e8a8690e708ac0de47c182fe2a34362c19b005a107c0b046ab89720cfa296c0bb15b51316262852c8d53030c58445fb87b62b8a262cb23059112ee13e83d50186046a224c2bf089112162b2859903f90fbe07183ef044a2bb409742ef83b20bba23aca930401016e003800f00b510ae262840a841f0f6c14289c109b908260cf819b005a17ea0b6c017001201f20b5c4e305ea11420a4ca170856289a022c04516e605240a0400d801a000c03f415387e20abc097414984120acc022829303b2260a074cb79100503164ad851712ad023614e82c8808b0824022813f091e2caa022c20903b20112036c09901890116036808d027e01141048a8701322cb4248818703822b1c55784a5080a11d2064c0e101ba1f02062c49103810236126806d8412011451f810d0522288c03681e3057228ec06286c50d8e04fc0b6808c818b28fc511806d041201140a9813f011a0b040b5408d8292078c07482b90522043410780c9018a0484046840716b9023600f808d030a2e3a0b5c1491592078c14882b9021a28ec0b641498572052459081331735054e511880281d303a40b5406d80da099c5118aa1041101b65418a23147e0a44086804502a621cc4708905053a09dc0e8824312ea2cf413885b102f6161c0368b71142d054e0a982c10411054e5418a23147e082409f848509221aac148820d028e083c06280c90412023458e81c102a6007a242ca230412131c25d8aa90d521aac24246a98d5214ec3644aa9947e288c10482911506043451d804515521aae3558ac98a761b2a554ca7f0976131c205845508ea1292541ca23158a082253fc14b029206fa527c34301dd290618a85e4831f293c520818f142d28fe511814085e7134c179416d83c6131c25d816c9477144c564444981322cb4224804f0379288e104828705dd11260e181bd08922b0a22dc29315e1036654783e1021a2bdc06c845b010908261048b73144508261048a2302762d3c511820902762caa514cad515a2049a104c209049a04fa511c209049a0502510c33d0c020d824eac343078926be2b8855b0205215615d8b84819b13241ef80cc8c072154301820a857b0af457c4855841610a4107420984122d3c4ea8b731056215429d882890ab0824401406d852201b40908b688aeb15d4272483390662154442420984122dcc4ea412d94fa04b2066c0cd143908264d682088aeb15d412b4347841a10945ae42098412275409d879084131f7c4ea813b135e28840228209068e15bc2c3817d10520a0c511434789ca20aa18ec39505ca0d1c1d2831c93ab05044ea8a290526148425089d50526))) (q (q (ReplayFast.packedGroup 6 0xb6c17084cd07ba0d8202ec50d021a0f845444053817a1ae2024c0bd172900ee29c86ac8047010c0a840218016004c02e82dd05b6264c01186f3007a014c24d849d094601ac04280770042197c01d82ff14d629b420b818d0872116402481430aee15e41ba859308f214f40e9403b8946102416e801300160064539803b031a2b0c0ba864d150a1f040ce829500f9021616d82dd004600f42038409094601ac24e849b00a61bcc4c98013001605840af85eb166a0a3c04582ff149a021453a408b85b6292c5368085835a198c32f86510a7e26bc32b403b85ba0b6c5318a4d14e629d401d818d08360e0203bc05300460b7416d8a43148901ae029802305ba0b6c02fca5505fe2962029c05f0cc6197c29c838b0cce014c32d405f811619641c8865e807b29a4181830d06122992011c0850a2a101c00582db00be27a404e849d0946126c59a8a0313b628140b0841508b2273c011818d08ce17bc089803c80bf021404582dd05b6101c00582e100ee01ac24e84a300be2cd40b084f909da272c4e6837907562a5c5828297018a0bec4f680b513ad03164fc89d9016b0634311406b85ba0b6c03580af85f60c044f5405f810a022c03b82dd05b60b8424e8b350a3e2e141d5837900be13cc4e68b1507221962045c4c10115021605a86c7018a1b2c02980af091a1b0c16e801d00260b6c04285310c8a1a8407b80e3138e0bec4e240c5816a1b1c16d80f9018a0bec18089eb093a126c4f689ef0a2e14ac4f884ed13e503e605a86c7013a127424d8a07140a13b42958a08818b0b7416d89e7060e27dc24e849b13f227ec28b852b13fa13b44ff40b58cc614e433389ad0a7214fc35780530d4e0e2c057c09d093a281c2768a98813b0b7416d89dc81170b6c170811e80ef1af436183870d7d014e1fc805280d7279c032c30713ed017e16e82e116f5015e14389ae80a70b7417084de80a302fc05d8744809b1f9c05e873c809306940d781ad14620134525403f94ae26aa01ec18d028500e62718378805b2adc016880680030004287880f000214344068539101500b6401853910090006016845500c22a9c01e8001132600b420f84fd09ee051c2888513081613c44ce825f04ca143424d84a3093a0b5401c894b129a031416386ac807b01845538001005a107c4c984f1133a144c288850d0a1e051c24d89990a5600f4221840b09ee1274367899b0a2e265a01ec061154e0004016899309e2267424d89990a5625c4251899904da099428781bf159a25e201cc50f05fe262c4bb897b0a560b1c403402d805a01840008aa7132900b60008061154e00a64f0895105fa253a000c0010bf200a2000c02d011600045538986805b0004186802d154e261401c898d007a25bc56b85c504260cbc1b2836f1316263c2188453094e135201ec437065e262c22985e90afa10ec4b4403985ba0bc42898511028e10a427d8a0d081626044bd896f085e059a016c00105ba0bc428983c304de097c1dc8265076209a40a3840d081e28342568b9b154e26142dc8981131213ec250823312f60b544bb8219058e1fba014c001154e253a000c1470a22144c16e80010816111c2178a0d00ae0c2c20985f9129225641988943036600fc014894b04721782014c4a112ae11640b2400180ae0c1c1858429084a104c16b826504d20cc4000803900a2014c02489471292254c4ab895b128610dc197895908b206cc014895d09ea08c42254029828a129c10f84030b0a05a2000c405066210a4212841305ae0b8c12f83b1077e0be4197805f005200c4016815912a6255c4ad894312b225141b08127128215141b7843108b20d1418d8065128e25743bc88b90d6a00f425380010805017e2028331084a0b7413683c304be0ee4132814700be254c2a2813900ee01ac09f813d03ca056c0ed819e80ef1014198854504ca0ee409c82dd04be09a41df8147027e04f409080b5003e01dc0ad824d0c05015e04580570bf22552045c147083e095202bc30905c6267c02b808b013a25b427a89a715ae25cc10f826d04ca0cbc19889a3038e13ac4b5409d89ea09b41328269047617f459685d7153d022e27a89a709f62694253841905ae0b8c028854506e22a542ea842f066225cc4d1896b028a00ec0d980af042605a42bf8581087a153422c89a1032e259c04e808a815f0ec41df80af06c20e6a02bc05704da0994134897d01f22e74028854506e2269c2ea844f16020cc44d18973038e25ac10c84eb83661f5a225c5110a1e112c27540f981f225f24b4c33112d12836289851105ba28325cec37713290956289851105ba09524c0c513078609bc1dc83b1131e260416e84ac82cf08e40b34b9b954e25ba07cc0f912d913ae1b784ea93c30c141858980933b25744ce82ff131d25c64a4897105fe25ba4c9c9e112a6264c17f898493c327844a783031301278617d830912a126564ca898705fe25522dcc4130822263220dc5b9083526be12682ee90e7099c43942d981ba12f412089ae82a3054416c49df93ae0bec4ec49cd93be0bec4f049cb93960bec4e64a4385fe290a1d7c3bd075e0d625ccc4e715ad281e5018517140d2e5608c8b8f8ba60ffa5c2c28d0a4114de1e483e70a6e2c2a565cae315962ce2026c04d1559295e52b830b060a294a0aec15b02ba000c2028ac283cf076c0f34473852e) (ReplayFast.packedGroup 6 0x11a429184ff04b6115419f805c83df0a64293405187aa0142057c303015d07161308872803b097c00e40c1850203020dbc2a9036d00d62118034801708e400541bd84ea13120d7c283168d06860e784b880ab025402a416d94e20f2c1e78743053216fc530414d8bfa08da03fc1cd00fd051e0a5814d0a1e0adc13840e3847e0784578409b81360a5c0a5814708e2068457b816c8137143404d80e3051a0b3454783b302a7128458240e38282026c0ee8ac505b5035e1f58ac0818709f4598409b8012050409f82db0586021632e86550a7a1992041c4990942070203fc09301122a02035c33b01c5005e037811680230f840424009801201ac159864b0c9e0734308400980d60ad4158800904b205340a3824d041a082c00884c3002e0acc15b829b0c9618cc332864f0cc205f408583f10a160a0c06e84bd0c2228e404489c280230044551401b803601fc10c8a3880ff087c10b8a468037294410b8a3c802f01ac00482b1056e1a940f78259049a0b7435185390d3d0026061806b056a18cc004806b056e0acc33e82b10d4a0ad4008801b01de03743468011002e026c0d786188013020c03582b301ae006c03582b100220ad407782b3002e026c004864b038a1842004c06b0566004400b82b501360ac4004801b028e19bc351868f0c2a05f40e68af904f6022403f8a2501aa07d450d40d78cd20ac415986810cfe142c08582b50022006c07780dd01ae15bc0a940d785620acc340824103c209ec14d85970a8607fc1658a38810701ac15982b1056e0ad414d8083018619ec36686970c8e1a8c16c868a8187030c03582b305620adc14d850901ae042c1f581bd0d3219f4352868d04fe05f40f085430ade12f20dec5390185035e061806b056e0ad429c8648818701ac15982b1056e0ad414d86790d92190c34f868905b21a52041c4b3161e002400b806b04b2148c04183c700362be406b82b305620adc15a829b059e06f434c86a50c921a3435d86310d8209ec0f0810b02fa2b7c03a80c30ac225842d241bd8036002406b81bd0c721a3c348862700ea09cc5b841bd8a1609ec0de863f0c8218ec31b861b15be07840be860c837b09ec285810b037a18bc343869d0d6e05f40f841bd821609ec2858147037a1a0434d862b02fa2b7c03a80c30ac207dc50741bd821609ec285814703c20b6431286850976030c03a8561141e06f450842d983c2042c2858a8d0ade2e0a167c06b05620adc15a867d0cd618d433786750c4212ec139cb970ac101ae035850d0a1e0346330807b8cca14e432e406b82960534035828d05f101ae17d82cf0c960a2c14382730012005c30e866107b601ec3088b1305b215ac303861d07b6194c004801b028e034403542fb8296053417cc47b04e10bc614480090296051c00b81db17250bb61968ace8323134c0c8422589a60892171c1e10d510b8602c8b8885bf01644d442dd829a051c57e868e85b704342868299151d0b66325806f0c3908960f0822485af01cc0388754858f011438f4295815e279a147c3d9017a014417285670aca170c29a831f074a0d22137c3d10639024e1f5809284d301bc5178b1684372c2c10d8b3881c70f5406180e2843714d42b842178436085c5244219947a086451b42558a460eac1d98533151e074a023c3eb0dc60ffa005c00b008d091e005842a8477002c564423980162d12119c00b172104c6005813083cb002c2fb41d38016135a0c0c00b15dd05860058b1e82b7002c592411b80162c6a08cc00b153903de00585bc816b002c1cf405d8016102a00fc00b003d014e219841108a50006000826d04be0664300801c805f049c1ad835d005e109c1764051817a0462026c2f50b8d00ee028804c8033006440e838d103500661c983891045004e1c9886c8017197c009800b007600640a0402185660754548400b8cbe004c01081db0512101c0058053049a05840f2805d08e20602029c02103b60a2432f801314662dbc0f240218466008430f40498aaa0ffa010c2330cbe074c0098af9004201241f48666809303dc1ff85db0aa6014c30980490ced01ae05d80b480a70a0459d811b016e014c05d806b02b5081e14083fc80430e140108206846701740e9c1d30cbd08c61578b38835b0164056407f8216142c1578574803b09b40d64019803a002c00c829907c22dcc5b7807e840f0e4c359407d850e01f20fdc3930091079633385390cc5074e33180130a72199a0e2c0dd035f02240e68a1e807700ec367853f0d5d00ee29e803a835b00040cd4029805226520a8c3cf02a106761438982832f13c459b418d8b86177a0b3c6e70bb505961c983ff0ba60ff20afc2c30389056e349866d167618a2009c2dd00260b7c00c83f9091a0ce459982c10135056605f82d882a30ffc2e9835e828b15b41ff414385562b2a07bc3cf079618b2045c2ab0c1501765878af708e20a641f0808b024e04ec07b82ef00ba0f9400e800b028600841aa8b7301a9050e30b86710d6218f4560868281ef2c3c14c83e10116049c00e800b040e03da03fc07f01ee049a08fcaf30b61044e14b84710a4103e614b8ae481ef16fc06a40e389762ba41a5407780ee297c4f140c588e22c1205aca131422283c0fd818d0a39027615b81c48117002c00c8b6f00fd021614c812680fb091c2d4407794b60c141858a5c80d7)) (q (ReplayFast.packedGroup 6 0xf7c03083f316da29c415c839700b20ffc4a985dd064e156c5a4402185f2076c03083f3042e04ec086809d0512019c0bf82b309220c44192802116ae025c0bb8ad7088610141c182e9016609c401482b880cf2ca417c823d042e04ec04e8067070a0c6a18ec88f0a72223218dcb6d05720ffc02c85d90bba29f42ad8105020e0c6c04980dd0fad0c6e3c680bf0f0d019e17c82170452076c030813b013a0a2403382f79012027c23e82b900b2276c4d989d313d206ac3ee82e50fb50ae640785391019019e1f98a2b04f2019c50b82f705710c461df84af04e10c3e1a084af16be0172186c4af06f20df417b80b28603152c16442f985f2013e07c83b316ea1434165804e85f7078405d8a3e85f32c34016425991ea14e447b4041872602fc25a82e50082071c23185350c0a2a0a020c393017e0b9402c81c70b96173c2e0855f04b20c44080843500822afc2294165879e0592178c397008d0b760018aa285b7131c22b8506806b0ba4213803485b3061400542d189a22cda167c0bd12490b3619e8399164d07d647e88b109761dc2027c3f3037e03e414b847302260eb425b814b0016138c22a82f508a214941c1804f155612fc0fa80ee85972e1c1f980f908e6044c1d684b70016052c271845505ea11441c1804f01da05c2088c11113a9055e0ab842c83a709240e942c787261caa15ec3930e510ae6279837e856f018401b428f85ea138c1bf427988de056c1be83410232133c22a84fe84e70d041be426d84860914453426b804e004212fc3410961089e1e48226809b138c244804c82ab0464005845702a90966172830e84ab0f241e587ba844f0f2c49241838f6a14e43d940f781ee09c2067c1830a7e033a0c1c71d0a721c6a0a9c21f031a003c09e8113096e11cc5ba81db08e20a3415a82d5041213e40c181e709120172007c153043e063412a8af91612208c3c7816d044d000e007800301a9054e10f818d01630f840a94015802a02c423f42558276063211cca8d0a9d038e05f80e2831b06340a041bf852e11c40df8112831b063447f813f124e1bac02288c5043e036449d82a304722e1c43781d100e6091459e85b50aa206b448a4239843e036449d82a3124e1bac02288c5113208e44378073048a2cf42d885870b1e0fd211ccb6f043d06360a0821f0dd60f8457b8b0f01f2118425982550a7a096457b846107c203e411c82c1125221c45b48073162224cc48b83cb07220b941ff818d064108e61f080f901a2124c11c4259843e03645888b731266231c10f80d912521bac438807303a2091405f8af30a9e06b448b4255843e0f8407c86eb11e2214c03982590f620fac58784b315ee118412a425991e21bac10f83e101f2214c0398b0f09662bdc23080d9163209565888b73115e23e41e58b51017e0ffc2ed85ab0ac6146a123c3c90796247a11dc0bf0205047613e811c84731f0c44d892901ae21c2079c51101e5085e1448216846f01cc0be81cd032506be0e6817d035d08b60388395051d08ae2b385510359087e1158939043e08b447f853b166624ea115c237043e08b4599822a846f08b410f89010a7a2ccc49e423383b60672116c21f027d08ae29c853f1205089e3fa8019054e0374023421f843e26b4413421f904614e4412421987c203120d3c56f0ae2150c2d081a6842f076c4e041eb89c20af41da81eb156a14c42438481016a110402e41eb83d625fa08dc50d08b62cd414984c3075a0eac236846904aa046c13084b10a5e121c05a400983f20e64004846d08d2138c26c805c82730a5c2df40eb87ee03ac09c420d85ee2862105c4e9010907fe19b838283df00441f08a2103dd07de27d852283e32d0c58741e584f209141ab8ae2837b03840de41d383c621520e3c34d073a0d3a0e2c0450e5906fe0bf81d70411068e41a853d105d061e039817d039a15240d74181858e22d2004c00903e1002e004800a82c30024123415b801208ea0a5c0090471051e004823282630024098411b8012074a08cc009030103ae004816081a300240ad40b58012046a04dc0090231021600480b480bb002402e407b81b204fa004c09b0cc2061c3308085001201ec178408581a203ac0ec808481d70b04068c0d10136052c33040d181a2076c32a40d181d6026c06840eb83ba0b440a383bb091a108203dc0eb00f5061e32a814b8a7e1972075c10d0516051a048c33d073217b45cc837a803f02440ec801f027d0246248818507e6052c048833d073207040758ad703ee2b9a075c1c10732139c15c85ed03862abc0e2825d04d609b40754185867a0e641f982f5007103ae0c386ab03ca091c22b85048123052c19e839907e603ac27385ed06f20bd40c282270122144c1238502830b03ac27382b9003e12440df81a3049604fa075c49107e60614048826504da06fa048c14b0122025c075801f027903ae19e839907e604341ef80eb0232179419b835b062a0de401c84a8830b0cf41cc8ad700722d4a0a5c01f092229fc159813e81d70f7c08c8a1c819f14f4398401f965a03940758ae101320afc248833d07320fcc0fb806d038e0764133814b030a061c00f80cf06ee1364271833900ba091c17383ae819f0cf41cc83f306f20bd412384b100ba115c1738505019e093a0fbcad716c107d6116822b04e107a60f48b0683e30f7426081f908da) (ReplayFast.packedGroup 6 0x1bec389870902fa005459d41ff855a142c46f41e983d21df20fdc4b3170907be571883a83db0e5c48641e995f208420e9c13b0dbd072e09d8754837f2cac598414d89ce092c0a68ad281ef0a342618b3516ea06741268261068d02ce22a82f501ee02cc0a3c4a1161101060768041028d068e02c8073039a02b20d0c74f00a220c20ccc19900e201cc3a741998ce61b4a0b8c2d70db201d437e41618a7a20620afc27d05f5055e28a821e819f0aa4067415396ea06fa08fc00102a503ce1f982ec81cb0e3429b40cf81c2089203cc28104d101a61e783fe802b0a045134009827e0024000815f019e01e410985e7010e005429e853f02e2247444f8877048a016414f81cf0b1a2cf200ac00902be055c004815f04b2033c03c85e7010e000400a8539030e216200ac90910ae0fa40e680e4801301a40af80090a7a224c16581a30e0201cc0e8814115ee223c23080908013057c034850d053e14f400080090576179c0a0801516222bdc58781f1096e02d417a84550942068401f880e8013000403c87150dfa072c392824304ee0f2c5a0800905921b64163872b0b622dcc58785630e16058425980bf156501a603487d8811f0f2c08f40698a1a0fdc08782f9033e050414c8af708d2074c15d80ed0bce023c04a801500d2066407981f1016a0bd422a81dd0dc200fc3fe41d3961e12cc1f080790e1a1c5c37b871d054a0f2c0be850b1622116c38c82910e0606de05f827b074d06661f0850d067a026c0cc81ff041607ba0cfc0d9028105c646681d311c9058638582c7048a0ffc18085e282af221c29c888882ab0a040b2411f80ea07ea071c1e10b9102461cb81ad00fb0f2c2a785510b56177c19183a307fd01e600086e100f201f404883e90a72038c03980e502820f2c1f980d116222bdc24482f508c2044447383fe8223176c2bd85de81cb01cc1e580e50aa2177c1ff839711d503960d688ea81c701e403e80911106233c0be8141161a09641f480d116222dcc271848905ea115422887cb11de22ac0b1839303c209041ff81b70bb10246586888911ee05f403980910a9e154c2c38b17035e1dc44848b7315ee22c4230827b0325024658681ad11d901f65868001108a213c42c83cb0a72215c0a08b1116e62c3c428883709660e4c05f824103aa0b84426407980022c345bc853d0a7e01e403e81d1039e068a03ecb7900fa0244039814116f22c445b98af7161e038c44b826d08c212cc43d8b3d017e047a071cb7315ee09b4230899081232de4425814104862c445b98b0f10da210c2598aa880fb219c46d827704860b242d885530b2e2c5c3bf8b1116e62c3c49288bf0966038a03ccb0d125e21dc47281d104ee01cc12182c90b6a1544012c1ad123900561f08299021e0fcc0108abd02620044088831500290086012826a80030be410b82f900022e1c09e82190042125c02b801f0451015610186f080030be40ed807d0002015409e4001830a0fcc1cc833d021a0f7c03c819902c20d641ae80010b9a16ec20e83510652129202ac2f903b60a2415a82d5049a0be410b82f900fa076c14482b505aa04ec1cc809100c20154072817102b613cc50b40e583b60a2415a82d501ca115c27c82d9093a13cc19f8267033d03960c2839903b6055c07284a480fb07a417c81db00fa0a2411980f1049a098413185b7043a052c07880b302aa11540b541e983da04f401082f9043207a40ed8289138208a65b3822904be14e436e87090e520564389425f8dbe1cac38581590e2908a615e8539058d07b617c828903b6270415a82d5047a04ec0f48021059607b4101c5390ddd07b639887150e561c2c17186d883d326b417c409187e606145b1809083ab15642ad85630bba2acc1ff41998a26290207bc4e308a1007600e828904060b52073c9251186030c3c04053879e07ea027c13b05ba0042020c0e703d1008e3b188bf00e201443b1402185f20a24010802302fe07544e084490279008e17c828900420104027802309f6044a011c04f05f20a24010802309fa01060ed8a328047013c17c82890042076c51984f509f6093410b8399013a08a41f1806100c60d9415c8041007601640878945137626fc4de89b506da10cc02989b9004617a2027c04f05f20a2407b819905f2093414480f703da115c22a84f309f2002c12f8267093a067e362819e83db0be4030828901ee27045bf824d004207b40c28157142e129409e805501c9055e235826481cb043c0c283f3090612641978161003a2b4416c80e505ce055a132c15b02c213fa0f6c2f900c203dc010813d07e609340f6813304f2285a0f6c28913822dfc04e82f683330084519417787820c3a07bc1db05f1039614482b50be603940f680f682e70f041884171827a04cc57d402196de00820a2c7950a721e4a01ac5390fc100be1c98397122614e4488402185f2085c010805701e2033401a815509c6115424482f501661142010c2f903b6085c09d809d05120d9401082ef05aa098c132802f008102ce0bc8b0315d605c40b98b80805f043419e839907be06142f28315005e05840908359154e0662049c79d0a721e6a020cb2916da20241ff80930bb229f40208067097a1f5a020cb290f1a1e1c3c580410f25024e04980670639024e3dc85390f6d019e1f581450125008617c813b021a027411e80210732)))) (q (q (ReplayFast.packedGroup 6 0x55445c40258e8609ec0b28810800314e4004805703b200d409e810d0516000402982ef004a143457c8066804b015c3de88d9117a009400f892280f32b8c10388b8809707bc3a840358012012c5708b2d0002125c0878091028200d400f8b2f0126143457b83e116e603440f88461065a1154030824f00f21f540398807101e01f40e881ac80f31c7437280770e4100d60258009012205042488ae1079614f41f4801f11ce0ffc2ed809300f22c3c57b8b7301a212cc23080348127125c016409180960024596849115c2026400082bf03b204ec543806d163a097407582d5158e1294040801f00ae108c031815d056d01e629e8078811f090411d40358796165c2d5803500e60c8c18983f701320bd419c40358e1a1c6401a870280f300043e6406984b62152033cb0f07c2034427784fb09160a3c0278abb0bfe03ca025c009092e04fc00482b3009600040ec805700a605142868af9051a11ec09e82ef07c203440fb84e307e60c341478271009e2aec5aa404b80120b04025813e80ab1fb441080250ff5012e00481d900a60154146813d05de0f8457b80d103ee126427183f305ea0a3c1bc83b70672012c52740558012076402983cb00aa1fec06e82a7008e007c5974055879614e4157801f0ff203740238393103d014e2f889c0808305bc0e04035848200d201bc1830a7a14fc3e4403583c209ec550402587d60252009cae31676210a004c009013a004c3ed80130fc6009405983e900122be400083cb002600d41ff83930fb900d60cc85db0aa6068459d873a804b004c0048035113e014c3ac8041001200d4009889f00a61d641458701000220d403983cb07d6009444082a7006d014e0098001106a11943808073079606c42b385530b86176c191888f074602d2020c13b012500de06e82f1063900d60098034804b0f2c4e081c900820c72009c16d00120274009401580e202f4029805107460e842b385650b8614d419180ed0695004e00a8001004a219c392801300122be4492839302fa073403387bf02761dfc58980790aca154c23085350bb62c145c283ff07ba12cc1d08925059e0d2a012c013002a0024012803701ae073403980550e9a04ec57b846101221ee202ac025039a2cec2b3855100e606b44074037802a1bc2012c0010fa9004e00a8009002600943df803702761dfa01bc01500261c940008867039a2c4c03785670aa202b402c890c804b1c940f680668027002400a8013004a00dc02a8069011e04ec3e4408f80e6073400a800908ca024409d87b880d3002400a8013004a00dc02a8073039a1e1423280910eed015600481d30db100de00081cb0f2d0096004801500260154000811502e203dc2b385510b1601a401b81cd035e009201bc28102fa042439886df0e2a119415a82a5011e00dc0e4819d0e1501a600a80010dfa01a4436822d10c101a60048013000200543cb82b500aa212c43b811502e203dc2a985db0aca16642b385c3019a028c03440cd87460c8c28b80e302be210a02ac00100aa033409d8794819b1e143aa86d90e6e07cc0c34055800204540b880f70ace15442c580cd00aa06bc41640cd84961bf43cb85e710aa021c12d80a903922702009c015000200241f5816702d60aac0a68195097a03742b780470726068c066872b01ae004a0d1c00101460aac08580d70e621c2c28488de832b1c5406b884a829b092c27382b100020aac0a68b2f05560fac0858067008e0ffc37e873101b6176c0be82830a12157411a414d8732053406d82f1101d05ae3aa80d70db1059e0948115027903de26e8b3b10ed03b623081fa811f2cec03a8a2e806f0a0c2328509167601d42b08567041e16942c58194802b0054156850b001203dc57c802f006e023c0ac817d01da04ec58787bb0f461ea42598393036d03b6004801501ee00bc01b8159055a142c37487e502fa09ec3f981e101da1d0a0acc0010f9d023e00082ad07d2059c0be808f0726068c068845502b2073427280890ae616440da81b902c611dc0b541598e0a056438741a3825204f20b3c84710c620ec04ac39302b100de00480f7005e2be41468001002a2b7404a878b027602040318061006d025607b8009025204f457b809501a103de00a80f18a72205a076c1090ad22c4a05ac39707fd023e085886311aa22e45c181ff0add005600a808f0167034457b8009012b1224059408f8002005429c8529001204ec3e980550a52035c0a2401587d2000400a87390da201cc0e680498e8201061cb80490359005600080810012005457c802f00c60a3415683e90a16042409e8add00c200dc020817d16760a042b085a51676154c2ed808f07fe0e5c07888b2808302d413e815102ca0e5c42d4037856a139c07685e7049601041b1814d012a00dc55683530a0103c60f087f0805f130c0788b35049a00bc07b40b590721bd4116883c805f02d424f84e30a01005615683e90a72142c004813d0002020400a853907d214a401783ff0bb6177c2a9855102ce1d4c36b81a30ee9059e59d86fb10be08b4435401580020ad419e8399164e038c00a87690ea61b5c3ba8761039a01cc1cb81ad03c2259411c40e3830a0e640788287049a13240ce82db16ba141c0a5805d04ce127c22f4015802a038c0a883ff02ce2102071c109072e2cac0df885f11a6038c45b40158212) (q (ReplayFast.packedGroup 6 0x35e0008b58819b000441940c580021e42060c00115d902f600088028173000440540b5800223a438f81cf111501e600080788167288c3e340af80020712022c001008902b600087f680d309ec11b4053849627040348052811b08fc04640a98a1628ea051ca790239023613a808c80d70e5c035403787a600da04ac28d05dd02460008878807b2b5c01e8ac280cb0cbc0e0403d889a0dfa009ca01002600f405780648083122c020404796ea011a047c2b50465020e08580dd034e04ac0d581a90b3d01f61ed81e480f727ec50582fd13dd01e6474891b0a762462035c395071e24c2033c20105ca0e542cd85ad038d015e0f0805680a30fb40284035819e03841c4803480af0914545807e80ab1154252404b83c2064200ec17f0566076c14480c508e2044c1d9801d041101262728b77035d009605c85608047125422783310381004e500803d052900060008b33027e26b4000c0130002009401183cd125e2c4411340018092008c0128001162204ec29e87ca8003012401183c9073a009400980011622091c12a838d01be0abc1b384d311aa14f403387ca8047004c40c802500922dcc012853d0026008c09d87fe8047009402483e10532148c259853d0026012c1c68b110046019c45587ad11de0abc02b402380461e8c3dd87a91526033c2d185ce8047037c11882af00aa22e401188a080ab15c42d0856f0ac62a4c06788d480970094000800e809314e40098816804b00940098160804b004c02a807907ce04f400980250092096447b876b16ea132c023884f11de233c10380e109a601ac2b040498026012403d402580f20504009807b0e86004c40c838d0026009402585610b3a1f9406787f280972be4031828d15c6012c45c88a103b6044c05e84d3146613bc27d8a34804b142c57c8063051a004c10b824b1612020417781c90fb60ab43f280bb0dd21f3c037817d004901ee078881880f3004c0008812809701e40254055879e07a43b5401380260b1403e805500f6023a03fc24504ea0b2202ac07d002614f4162800100fe023c1f08af7161e03e425980d116e62c441fd818d071a0f9c244846107960ffc2ed85df0b0e158c2a88091012a074403980a902220fd4043844f0106015204ac72b15261c2a048c843152621b2047ca2d002501f603e8b3300ff004c162813e80fb2ae4009406b8ba2088a02bc0bf0435015644b8a9310f5008e26985188027004c599813f135a004a00ac00d024d004e00980150276008c5b9802c80a30384269822280470004009801502762c641e5800f071a008c57b8b0f1622118425983ff00a2176c45685ab0ac609bc454405189660e341e583ff0bb6158c54988008047004c00a8019827600b200ac023002604fc000800f16d2006402b8b73002a014200cc01915f2019c03580550f2901ae00c800100ce003c5b4838d07960ffc2ec8a7d0b3a08c43c480cf0f0d019e0a38af6803300040078b690032019c1c683cb0159019e145824b05de01461c683cb07fe176453e805100ce01cc0a2807f0fc5019e36f8b210e0101463cb86fd169a20d200cc00f16d200561c683cb07fe176453e82310289004e011813d0282014402483cb002a0e341f3801907fe176c2a980130e99012615a8b350942067200ccaf9009200641f4838d07960ffc2ec859d0e7e033c39e404995f22c240e4801907960fa439c86d100e60122012c0c1142500661f4838d07960ffc0a885db0aa6009459d883c802b2be400086eb07961d1c40d801900290146000821f07ce0e34028817100ce03dc3a6406787962e3a028c38d07ce14e43a5853907960ffc2ed855316761f4a023c29309862cd412481e3068d00d65c6808e80470f2c000803502262dbc09c8b750966008c58c8b51023e0ffc2ed855303ea0f2c023875d004a22b2023c5630aa60d7c03e4023822612cc5ba813916de0a5c1e581db042e047c51983e7071a13e41ff802303ce17642ed84770c12154c2b182f3008e1d6c01288a2808f0d7c5498764806f12d45494035800200dc016813b056a087c11980470e9a0e341f383cb07fe00d40a885db050a2d2c38540478a721d2c01ac38d07ce05443f5402387960f9c1ff85db0aa601440738035004500de0008037023e0e34089815316ea12cc07c83dd08e22bdc1e5804700ce02d43b888b102862222033c7a10e6a01ac3d74047871a054c5ba80f907ba11c457b8b69042e0ffc2ec85db14fa16742e88553008e028c03340478462024426980e1019e088c3d2403780020f2c04a821f071a011c01b80b31211011e10b80cd071a0f2c3e488e501be0a9c02340cd8f2602d61c683cb0167037c1578046812b00045b483cb0a72087c1c680b3006e02d414d82ab111205fc0eb8491012a070a05ac0df071a0f2c02340b3871a00045b483cb042e02b61ff81450bb229f425e87fa814712f459f8b38812b021c09683fe8127086409e40918e662b8c3cf407d95261db2033c73715c61e9a028c70b06be1b6201ac0bf01c900962b18553071a0f2c19d80bd00a20ea418c8348801324144e04001806a00240128497000214f429f892f07c20a6458785bf08b612cc1138925117e091405f83930e4a24340ea82e08003000401a87fe804b0504000c009006a000424b88188003002402b803507d214e4000813b102e2be40ac80250ebe) (ReplayFast.packedGroup 6 0x4ec002801b162203440088b6f03e20bd422a80f5004e1b840ee803e804f006c02d802516de001400880f501a20bd422a8b1103e204ec57080770171006e012813b166600b2002c0050576009409d805b049e001415f82bb00360bd40a6805b00ce000c56a82c3016e009409d80d1004d00a602c80b8804f03a40bc803100b22744197833102ce05644f289b10a7606cc096401b8036053402d806700062b5400282bb057e009409d824f00aa03a409b81210946052200dc05b00ce000c56a800505760afc05b80250276006c55880770061006e0028135000a0094068813700990016002801b004a04ec1fb8b3300f2034417a8039051e12241de8214800b006c0028033004e009409d83f700522b44009845508ae01740a5831506720264251805500bd00a60a68005004e00cc00d8029004a043c19885f3024a0cb2014c02b00b2254c4a7830712a9006e0028033004e009409d801b013600ac01482f5066215142f9402b88aa115c071401b870a001405b80250276016c00d85e70be6036c1b8805701da06a401581e50206078414e85570ab616742d98221011a058c0e4806d0169015e2f38033004e009409d805b00ae034422a807680af179c019802700b6009409d805700ef093c074807680af065c016401b804a049400d403181da06a40ea80b503ca21f40938275096a015a00dc10f01c2006a015c0ed048a06a200dc025024604cc04c8005005600c402d8067000604ec1fb807b08aa13f4278845700aa05d41c18363068205cc074817700ba077422e801b031e060a03dcb33004a026404380050066009c03380b70276053402d809d06d60ccc03d8b6f15ee0334250803f807e02e203dc07900b201ec050811f038a06ac172852b13e5028602c80a10a7606540dc811d048a12d4172807709f627c2050c059041206640df81cf048a02ac170409d87ee043c050400580b6019c002802502760fdc08780d501d6049404e80a186560f1204ec50f0a1a00b204dc50d0a1e01e2033c02507ee043c19e83df0732032c06381210262019c075831715b62bfa033c0cb018e04c4090833d04c604d457f820d0135009603382cd02ca053402d8025033a000411681a2804b027411e806710aa096c0128165050a05040a68a33039202e40548150813b019c01281650176016c0318141029a092c42a81df0d52075402c8061136d019e0a0812902b60094050827f0212142405681e1029a17ec2b080a70282027408e82a90b4a05ec03381cb073206141208b5b017612140a783f7003e03c40a1805902fa14b40bf80db0512076c08c819a814f028401280ad029a09040a082b5017201c42fd85670aa2016405381890a59019e0a6806703da079c11681e480cf009405084b503c2090423a815f00ce0582054cb3100e208aa012c02502a1028e03880730e71009601280a180b605ba012c165044e028c0b3814d010209f459885650ab6159c2a8856107b201c40848b33014206b401280e701e603940f2817d0151009613e814103b2258c079802503c9028659980bb029a09f40e48233165a02640a0809501b608f407f8059014203cc0f2895f004b0aa40124233839205340a082b5051a28cc11e823501b608cc07f4235829a17cc04380a70467016407281cd01cd08c612080ac81470534113816507b201c457085e7010e028c114c16d039a05aa113c1410016059a0b2ca2d044e0592005c1db0015089e094815a8273142c28481108227024409c84bb0385015610c814c801711c42398113096e002c0a5805480cf09fc25a80bf00cd0096084824103c2009457140d5867a0d0c06a407b80f6089c18282ff14dd089e53b830b14cd017e02f89df13b5017e02f83090606294a097c045032103f61f882af01fa04ba0fec1d902d9056e0a980b182760312042c2810b2a064a02dc0450299010605d85a702b50086010804500b603d400880d505160f845148aa501622a5c2918469010a01040b6418183c2090425e856f0b2e02fc07cc3e1051603e429184b3040209ec0b5415b83c202ec0fe411982b609cc08c400180020602064c0010191089600083ee84470004591421d8002238a10dc00112e903a600080e8843300041b9421180021c42107c0010dfd082e00087988413000444e4203800224aa0fdc0010f0507d6000872283e700042a041ef800221fa0f6c0010ecd07a600088a483cf000446b41e5800223420f1c00111c10756000890e83a7000439341cb800224820e3c00111b9071600088fa8387000444a41bf800224d20dcc001126d06de000886e836b000449c41b180021eaa0d7c0010db506ae00088f28353000447441a7800220fa0d1c001117506860008706833b00044604199800223220cac0011195064600086f883070004424417f800221920b8c00110d105be00087e882db00043ef416b80021f420b3c00110510596000876e82c300043b9415f80021dea0aec0010da90566000882a82ab000440e415380021d220a8c0011029053600086ec828b000439641438002224209cc0010ead04b60008884825700043e241278002246208fc001120d0476000892c8223000449f410d80021cba07bc00110e903ce000891a81e3000448540ed800222d2073c00111150396000885c802f0a0400b40e38a22144c02e40e1866a0da2059c0010165))) (q (q (ReplayFast.packedGroup 5 0xb440ac40358052022a019c02300520412018c22f007900360e4805516fa0032015c33115ae0192013c14d03b607240a8802703fa00ac017c00702cd00ae00980a307ae054c0b580bb02fa1194042402783b605ac0a881fd022a056c00389ad02b201240b34023871e02e200ec43f003900861528082803b010c2c181688037063457c821e802f0e5405c4013808a05ba008c0b900b2029404381150176005c2b28141027a156c15a8007000a17cc10f80db071e0402005c2e50171001e28a80010016051c0a6800b08e205ac0058471008e11840a08b11161e12cc05e80c103d605440e88073000e094c12882a3032606540dc8589048a02fc2cc8af0800f07440398011033a004c2d880070591004e03985ab16d603b2008c1d100fe16c40e8824500262bca005c00b042e1112005c1f915ee05340058081008e0534031803b00c20b7c05c4007817a09140b740018002001c0b38011035e050406c810d04222dcc58880050342074c01a818c802702fc0aa401182ce001c0088b6f028100460b38007027e067c002800d01d2063402280bd0436030416485af0b3a02b40b780cf02b1003606b80bc8017028c00d817e800f000400381e302562ccc0578199028a044409d81fb04fa02ec00581170ac2167406780050369002e0388202800f000400384cb008a074c10881af0276046c0ae810d011e04bc10385610ba2014400286ea800f002c003800102b5001e08a813d015a053400381a702fe030c2b0859d135a001407b80cf036d001e0a6816f0502045400d808102120a3416281e1048202ec02081170aca29ec2cc820109662e1429183dd00c6284c4b082d3142207340c58257055207cc30783750802126450a400195b2059c01383f1021604a4003800d002212f42b780930002064410781ff03410006094809307e212f42b985510026068c04881a7039a01cc0d68000802704a404983f1002612f42b7855315f2044c0c081c280270fc412081e1097a15bc2cb855315f2042c0ff817f02e2030c05f80f90e71004610881e703de07a4272856f0aa6161c06181ed16de2bdc0c1846100d1003601383f1099601140e98211097a15c42a38051005e1baa003c129027a0f8422d8129027a2c3c1f08095047a11ec0ec82b3003a0694013828d0a1a053457c80d103ee13bc27c81f10042122c0158011000e003407784ab04e2008c0e08ad7007a004c00781e500960002015c129027a053423d82b3051a143409082050006013c13880230382027c01e806b001e089402581e4804706ec0118450804f26b40ac402583ae2a6a00dc01b03ea01d40ae401b80e601bc0af4005804a) (ReplayFast.packedGroup 4 0x5c00380b3001e00b200cc009027d005e00b82a1053e0a7400c848f15ea06c200bc2230012086a008c011025500560148023020d004600481e280170314001c007029a000c0058229004e05b4044803507e20474088818701ed002e00181290022002c0b64011812604fa005c02702b2009c09c8003029a016c1f88035043205bc0b3827f0016085c056400b83c209040104003825204f456c81d9051627040018ad905160bbc013821d029a04a411e801f003603240178b388007053456c828b05660764248805b0052009c030802b05aa004400580970006009429280148023005c0aa400b847a00040d2801d09fa13ec0698423002203f406e81e7038e07a400580308023065400881b9006312d44f8401d8252007406d8abb01fa0bac00889e8803b27d409489c901be032406e801d06fe00c44e9402f8ae2156c0194027935a2b6200cc20b001207ba008c1b900160472004cb650032009c57c8167004e085c0138011034a07f40044011804e05ac09d8153029a136c00985670aa208a40a6806f002100b60a9807d0025009e003802c803300bc007815300b600ec00c80fb0aca14d40a6802700a6055c009803702a9006609f8141001f016c017800f1716145400c400f8276053400680bd02de02b404685af0b3a001400780cf037a)) (q (ReplayFast.packedGroup 1 0x2c0948009027600040a980130bf602ec11885650ab60052000c0010426001c00840038006001409e4003800602c4006c0bd0bea00640068001169e) (ReplayFast.packedGroup 0 0x29a000c0068007043e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15170 : (runProg 6 (evenMask 217) (s15170,get4 s15170 0) p15170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h84 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15170 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5366 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1330,Z6863,Z1330,Z1330⟩,(R u49 Z2495 49),Z3868⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5531,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u29 Z1508 29),(R u120 Z2815 120),Z4374⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5741,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1826,(R (R u124 Z3100 124) u128 128),(R Z4825 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2240,Z3501,Z5177⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5402 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,Z7064,Z1381,Z1381⟩,(R u113 Z2553 113),Z4130⟩,⟨⟨Z359,(R Z5589 u102 102),Z359,Z359⟩,(R u29 Z1556 29),(R u120 (R u104 Z2882 104) 120),(R Z4496 u112 112)⟩,⟨⟨(R u80 Z708 80),(R (R Z5797 u102 102) u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,(R Z1947 u40 40),(R Z3206 u128 128),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨Z1146,Z6656,Z1146,Z1146⟩,(R u45 Z2302 45),Z3575,Z5236⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5441,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u12 Z1416 12),Z7501,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2604 113),Z4226⟩,⟨⟨Z476,(R Z5633 u112 112),Z476,Z476⟩,(R u93 Z1594 93),(R u124 Z2984 124),Z4670⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z5956,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,(R u109 Z2121 109),(R u64 (R Z3288 u56 56) 64),(R (R (R Z5078 u20 20) u84 84) u100 100)⟩,⟨⟨Z1197,Z6766,Z1197,Z1197⟩,(R u109 Z2324 109),Z3656,(R Z5298 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z5472 u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1489 93),Z7699,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2734,(R (R Z4306 u20 20) u84 84)⟩,⟨⟨(R u12 Z522 12),(R Z5700 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3032 124),(R (R (R Z4784 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z933 u84 84),Z6035,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2187,Z3451,Z5125⟩,⟨⟨(R u29 Z1255 29),Z6830,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2365 109),Z3763,(R (R Z5338 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1353,Z6867,Z1353,Z1353⟩,(R u113 Z2513 113),Z3880⟩,⟨⟨Z308,Z5541,Z308,Z308⟩,(R u93 Z1528 93),(R u120 (R u103 Z2819 103) 120),(R Z4402 u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5752,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1833,(R u45 (R u29 Z3115 29) 45),(R Z4836 u72 72)⟩,⟨⟨Z1091,Z6552,Z1091,Z1091⟩,(R u12 Z2246 12),Z3530,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5410 u20 20) u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1395,Z7111,Z1395,Z1395⟩,(R u113 Z2557 113),Z4140⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5598 u100 100),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,(R u29 Z1566 29),(R u113 Z2921 113),(R Z4534 u112 112)⟩,⟨⟨Z724,(R Z5806 u102 102),Z724,Z724⟩,(R u104 (R u103 Z2006 103) 104),Z3211,(R Z4887 u72 72)⟩,⟨⟨Z1151,Z6714,Z1151,Z1151⟩,(R u45 Z2312 45),Z3594,(R Z5249 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5449 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u124 Z1443 124),Z7576,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2614 113),Z4250⟩,⟨⟨Z502,(R Z5645 u112 112),Z502,Z502⟩,(R Z1627 u16 16),(R u124 Z2988 124),(R Z4706 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2158,Z3337,(R (R (R Z5083 u20 20) u84 84) u112 112)⟩,⟨⟨Z1201,Z6772,Z1201,Z1201⟩,(R u45 Z2330 45),Z3710,Z5312⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5489 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1495 93),Z7748,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u120 Z2762 120),Z4314⟩,⟨⟨Z555,(R (R Z5712 u100 100) u112 112),Z555,Z555⟩,(R (R Z1759 u100 100) u102 102),Z3045,(R (R (R (R Z4790 u20 20) u72 72) u84 84) u102 102)⟩,⟨⟨Z962,Z6132,Z962,Z962⟩,Z2217,Z3456,Z5136⟩,⟨⟨(R u93 Z1292 93),Z6841,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2385 45),Z3793,(R (R (R Z5347 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1358,Z6905,Z1358,Z1358⟩,(R u49 Z2524 49),(R (R (R Z3986 u20 20) u72 72) u84 84)⟩,⟨⟨(R u103 Z342 103),(R (R Z5554 u102 102) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1532 93),(R u120 (R u103 Z2823 103) 120),(R Z4434 u102 102)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5772 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1844 u40 40),(R u109 (R u93 Z3150 93) 109),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1116,Z6574,Z1116,Z1116⟩,Z2253,Z3540,(R (R (R Z5203 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1407,Z7130,Z1407,Z1407⟩,(R u49 Z2576 49),Z4186⟩,⟨⟨(R u65 Z440 65),Z5607,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1580 93),Z2942,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨(R Z748 u16 16),(R Z5838 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u104 (R u103 Z2010 103) 104),(R Z3259 u128 128),(R Z4903 u72 72)⟩,⟨⟨Z1161,Z6737,Z1161,Z1161⟩,(R u109 Z2316 109),Z3615,Z5262⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5457,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1473 29),Z7641,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2626,(R (R Z4260 u20 20) u84 84)⟩,⟨⟨(R Z506 u76 76),(R (R Z5667 u100 100) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u80 Z1646 80),Z2999,(R (R (R Z4752 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z906 u20 20),Z5996,(R Z906 u20 20),(R Z906 u20 20)⟩,Z2171,Z3395,(R Z5093 u102 102)⟩,⟨⟨Z1215,Z6807,Z1215,Z1215⟩,(R u45 Z2334 45),Z3716,(R (R (R Z5322 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z262,Z5498,Z262,Z262⟩,⟨(R u93 Z1499 93),Z7776,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2775 120),(R Z4332 u100 100)⟩,⟨⟨(R Z561 u76 76),(R Z5719 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1765,(R u124 Z3086 124),(R (R (R Z4798 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z983 u84 84),Z6416,(R Z983 u84 84),(R Z983 u84 84)⟩,Z2224,Z3463,Z5147⟩,⟨⟨Z1309,Z6845,Z1309,Z1309⟩,(R u45 Z2398 45),Z3818,(R (R (R Z5353 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5389 u20 20) u84 84) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,Z6975,Z1369,Z1369⟩,(R u49 Z2530 49),(R Z4046 u72 72)⟩,⟨⟨(R u103 Z346 103),(R Z5572 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u93 Z1536 93),(R u120 (R u104 Z2869 104) 120),Z4466⟩,⟨⟨(R Z693 u16 16),(R (R Z5781 u100 100) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1931,(R u64 Z3171 64),(R Z4852 u72 72)⟩,⟨⟨Z1142,Z6588,Z1142,Z1142⟩,(R u124 Z2271 124),Z3566,(R Z5230 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5433 u100 100),Z88,Z88⟩,⟨Z1411,Z7332,Z1411,Z1411⟩,(R u49 Z2587 49),Z4202⟩,⟨⟨Z465,(R Z5618 u102 102),Z465,Z465⟩,(R u93 Z1590 93),(R u124 Z2975 124),(R Z4596 u102 102)⟩,⟨⟨Z776,(R Z5855 u112 112),Z776,Z776⟩,(R u103 Z2029 103),(R u64 Z3267 64),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z1172,Z6755,Z1172,Z1172⟩,(R u109 Z2320 109),Z3619,(R Z5276 u100 100)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5463,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1484 93),Z7653,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2682 49),(R (R Z4288 u20 20) u84 84)⟩,⟨⟨(R Z511 u76 76),(R Z5678 u102 102),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3028 124),(R Z4767 u72 72)⟩,⟨⟨Z929,Z6016,Z929,Z929⟩,Z2183,Z3433,Z5114⟩,⟨⟨(R u120 Z1236 120),Z6820,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u45 Z2338 45),Z3758,(R (R Z5329 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5516 u112 112),Z290,Z290⟩,(R u29 Z1503 29),(R Z2809 u56 56),(R Z4350 u112 112)⟩,⟨⟨(R u12 Z573 12),Z5732,(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1815 u100 100),(R u124 Z3093 124),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z988,Z6460,Z988,Z988⟩,Z2236,Z3491,(R Z5158 u102 102)⟩,⟨⟨Z1321,Z6851,Z1321,Z1321⟩,(R u109 (R u103 Z2422 103) 109),Z3854,(R (R Z5361 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5368 u20 20) u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1335,Z6864,Z1335,Z1335⟩,(R u49 Z2505 49),Z3875⟩,⟨⟨(R Z298 u102 102),(R Z5533 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u29 Z1509 29),(R u120 (R u103 Z2816 103) 120),(R Z4384 u100 100)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5742,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1827,(R (R u124 Z3101 124) u128 128),(R Z4827 u72 72)⟩,⟨⟨(R u93 Z1077 93),Z6542,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2241,Z3505,(R Z5185 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z7066,Z1382,Z1382⟩,(R u113 Z2554 113),Z4132⟩,⟨⟨Z365,Z5591,Z365,Z365⟩,(R u29 Z1557 29),(R u120 (R u104 Z2885 104) 120),Z4506⟩,⟨⟨(R u80 Z709 80),(R Z5800 u102 102),(R u80 Z709 80),(R u80 Z709 80)⟩,(R Z1948 u40 40),(R Z3207 u128 128),(R (R (R Z4871 u72 72) u102 102) u112 112)⟩,⟨⟨Z1147,Z6660,Z1147,Z1147⟩,(R u45 Z2303 45),Z3579,(R Z5238 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5442,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1419 12),Z7524,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2605 113),(R Z4234 u112 112)⟩,⟨⟨Z478,Z5637,Z478,Z478⟩,(R u93 Z1595 93),(R u124 Z2985 124),(R Z4676 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2122 109),Z3327,(R (R (R Z5079 u20 20) u84 84) u102 102)⟩,⟨⟨Z1198,Z6767,Z1198,Z1198⟩,(R u109 Z2325 109),Z3672,Z5302⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R Z5474 u102 102),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1490 93),Z7734,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2751,(R (R Z4308 u20 20) u84 84)⟩,⟨⟨Z531,(R Z5701 u112 112),Z531,Z531⟩,Z1712,(R u124 Z3033 124),(R (R (R Z4785 u20 20) u72 72) u84 84)⟩,⟨⟨Z936,Z6055,Z936,Z936⟩,Z2188,Z3452,Z5126⟩,⟨⟨(R u93 Z1281 93),Z6833,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2381 u102 102) u112 112),Z3764,(R (R Z5339 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5377 u20 20) u84 84) u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1354,Z6870,Z1354,Z1354⟩,(R u113 Z2521 113),Z3881⟩,⟨⟨(R Z323 u39 39),(R (R Z5546 u100 100) u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1529 93),(R u120 Z2820 120),Z4414⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1834,(R u45 (R u29 Z3121 29) 45),(R Z4837 u72 72)⟩,⟨⟨Z1096,Z6556,Z1096,Z1096⟩,Z2247,Z3531,(R (R (R Z5199 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5411 u20 20) u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1400,Z7116,Z1400,Z1400⟩,(R u113 Z2558 113),Z4142⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5599 u102 102),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,(R u29 Z1567 29),(R u113 Z2928 113),(R Z4536 u112 112)⟩,⟨⟨(R Z745 u16 16),(R (R Z5809 u102 102) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u104 (R u103 Z2007 103) 104),(R u64 Z3216 64),(R Z4888 u72 72)⟩,⟨⟨Z1154,Z6724,Z1154,Z1154⟩,(R u109 Z2313 109),Z3595,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5453,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1446 124),Z7590,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2615 113),(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z503,(R Z5646 u112 112),Z503,Z503⟩,(R u80 Z1638 80),Z2989,(R Z4708 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5984,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2159,Z3339,(R (R Z5086 u20 20) u84 84)⟩,⟨⟨Z1203,Z6796,Z1203,Z1203⟩,(R u45 Z2331 45),Z3712,(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨Z244,Z5492,Z244,Z244⟩,⟨(R u93 Z1496 93),Z7749,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2764 120),Z4318⟩,⟨⟨Z556,(R Z5715 u100 100),Z556,Z556⟩,(R (R Z1760 u100 100) u102 102),Z3051,(R (R (R Z4793 u20 20) u72 72) u84 84)⟩,⟨⟨Z979,Z6148,Z979,Z979⟩,Z2218,Z3458,(R Z5139 u102 102)⟩,⟨⟨(R u93 Z1293 93),Z6842,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2386 45),Z3797,(R (R Z5350 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1360,Z6906,Z1360,Z1360⟩,(R u49 Z2525 49),(R Z3992 u72 72)⟩,⟨⟨Z343,(R Z5558 u102 102),Z343,Z343⟩,(R u93 Z1533 93),(R u103 Z2830 103),(R Z4436 u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5773 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1871,(R u109 (R u93 Z3151 93) 109),(R Z4847 u72 72)⟩,⟨⟨Z1119,Z6576,Z1119,Z1119⟩,(R u12 Z2255 12),Z3547,(R (R Z5206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5426 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1408,Z7176,Z1408,Z1408⟩,(R u49 Z2577 49),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨(R u65 Z446 65),(R Z5610 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1581 93),Z2946,(R Z4564 u100 100)⟩,⟨⟨(R u80 Z755 80),Z5842,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u104 (R u103 Z2013 103) 104),(R Z3260 u128 128),Z5061⟩,⟨⟨Z1167,Z6741,Z1167,Z1167⟩,(R u109 Z2317 109),Z3616,Z5266⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5458,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1474 29),Z7643,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R Z508 u76 76),(R Z5670 u100 100),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u80 Z1649 80),Z3018,(R Z4754 u72 72)⟩,⟨⟨Z926,Z6004,Z926,Z926⟩,Z2176,Z3397,Z5100⟩,⟨⟨(R (R Z1223 u20 20) u56 56),Z6811,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u45 Z2335 45),Z3719,(R (R Z5325 u20 20) u84 84)⟩⟩,⟨⟨⟨Z263,(R Z5501 u112 112),Z263,Z263⟩,⟨Z1500,Z7777,Z1500,Z1500⟩,Z2778,(R Z4336 u102 102)⟩,⟨⟨(R Z562 u76 76),(R (R Z5720 u102 102) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1791 u39 39),(R u124 Z3087 124),(R Z4799 u72 72)⟩,⟨⟨(R Z984 u84 84),Z6428,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2225,Z3464,(R (R Z5152 u100 100) u112 112)⟩,⟨⟨Z1310,Z6846,Z1310,Z1310⟩,(R u109 (R u103 Z2419 103) 109),Z3823,(R (R (R Z5354 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5397 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,Z7041,Z1370,Z1370⟩,(R u49 Z2532 49),Z4122⟩,⟨⟨(R Z347 u72 72),Z5576,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1553,(R u120 (R u104 Z2872 104) 120),(R Z4478 u102 102)⟩,⟨⟨(R Z694 u16 16),(R (R Z5782 u100 100) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1943,(R u64 Z3173 64),(R Z4857 u72 72)⟩,⟨⟨Z1143,Z6592,Z1143,Z1143⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3569,Z5233⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5434 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z7340,Z1412,Z1412⟩,(R u49 Z2588 49),Z4206⟩,⟨⟨(R u12 Z471 12),(R (R Z5620 u102 102) u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 Z1591 93),(R u124 Z2976 124),(R Z4618 u102 102)⟩,⟨⟨(R u80 Z806 80),(R Z5856 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u45 Z2084 45),(R u64 Z3268 64),(R (R Z5074 u20 20) u84 84)⟩,⟨⟨Z1186,Z6758,Z1186,Z1186⟩,(R u109 Z2321 109),Z3620,(R Z5278 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5466 u100 100),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1485 93),Z7654,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2708 113),(R (R Z4292 u20 20) u84 84)⟩,⟨⟨Z512,(R Z5679 u102 102),Z512,Z512⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z3029 124),(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R Z930 u84 84),Z6020,(R Z930 u84 84),(R Z930 u84 84)⟩,Z2184,Z3434,Z5115⟩,⟨⟨(R u120 Z1242 120),Z6822,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u45 Z2339 45),Z3759,(R (R (R Z5331 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5520,(R Z294 u72 72),(R Z294 u72 72)⟩,(R u29 Z1505 29),(R (R Z2810 u39 39) u56 56),Z4362⟩,⟨⟨(R u12 Z579 12),(R Z5733 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,Z1820,(R u124 Z3094 124),(R Z4811 u72 72)⟩,⟨⟨Z1042,Z6496,Z1042,Z1042⟩,Z2237,Z3496,(R (R Z5160 u102 102) u112 112)⟩,⟨⟨Z1322,Z6852,Z1322,Z1322⟩,(R u109 (R u103 Z2423 103) 109),Z3855,(R (R Z5362 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5371 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,Z6865,Z1343,Z1343⟩,(R u113 Z2506 113),Z3876⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5537 u112 112),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u29 Z1510 29),(R u120 Z2817 120),(R Z4386 u102 102)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5745 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,Z1828,(R u124 Z3102 124),(R (R Z4829 u72 72) u102 102)⟩,⟨⟨(R u93 Z1082 93),Z6544,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2242,Z3506,Z5192⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5406 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,Z7083,Z1383,Z1383⟩,(R u113 Z2555 113),Z4134⟩,⟨⟨(R Z374 u16 16),(R Z5593 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u29 Z1564 29),(R (R u120 Z2888 120) u128 128),Z4510⟩,⟨⟨(R u80 Z710 80),(R Z5801 u102 102),(R u80 Z710 80),(R u80 Z710 80)⟩,(R Z1950 u40 40),(R Z3208 u128 128),(R (R Z4875 u72 72) u102 102)⟩,⟨⟨Z1148,Z6664,Z1148,Z1148⟩,(R u45 Z2306 45),Z3589,Z5240⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5443,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u12 Z1425 12),Z7532,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2612 113),(R Z4236 u112 112)⟩,⟨⟨Z491,(R Z5638 u112 112),Z491,Z491⟩,Z1606,(R u124 Z2986 124),(R Z4702 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5964,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2156,Z3328,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨Z1199,Z6769,Z1199,Z1199⟩,(R u109 Z2328 109),Z3675,(R Z5305 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5476 u102 102) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1492 93),Z7735,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2754,(R (R Z4310 u20 20) u84 84)⟩,⟨⟨Z551,Z5707,Z551,Z551⟩,Z1723,(R u124 Z3034 124),(R (R (R Z4787 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z959 u20 20),Z6073,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2189,Z3454,Z5131⟩,⟨⟨(R u93 Z1286 93),Z6835,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2382,Z3767,(R (R (R Z5343 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5380 u20 20) u84 84) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,Z6894,Z1355,Z1355⟩,Z2522,Z3885⟩,⟨⟨Z340,(R Z5549 u100 100),Z340,Z340⟩,(R u93 Z1530 93),(R u120 (R u103 Z2821 103) 120),Z4418⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5760 u100 100) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1838,(R u109 (R u93 Z3141 93) 109),(R Z4838 u72 72)⟩,⟨⟨Z1108,Z6560,Z1108,Z1108⟩,(R u12 Z2249 12),Z3533,(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5417 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1403,Z7123,Z1403,Z1403⟩,Z2574,(R Z4156 u102 102)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5601,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R u29 Z1568 29),(R u113 Z2933 113),Z4548⟩,⟨⟨(R Z746 u16 16),(R (R Z5810 u102 102) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u104 (R u103 Z2008 103) 104),Z3237,(R (R Z4896 u72 72) u112 112)⟩,⟨⟨Z1155,Z6735,Z1155,Z1155⟩,(R u109 Z2314 109),Z3613,(R Z5259 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5454 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1452 124),Z7598,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2616 113),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨Z504,Z5652,Z504,Z504⟩,(R u80 Z1640 80),Z2991,Z4730⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5988,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2160,Z3385,(R (R Z5087 u20 20) u84 84)⟩,⟨⟨Z1204,Z6797,Z1204,Z1204⟩,(R u45 Z2332 45),Z3713,(R (R Z5316 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,Z5493,Z247,Z247⟩,⟨(R u93 Z1497 93),Z7750,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2771 120),Z4320⟩,⟨⟨Z557,(R Z5716 u100 100),Z557,Z557⟩,(R (R Z1761 u100 100) u102 102),(R u124 Z3080 124),(R (R (R (R Z4794 u20 20) u72 72) u84 84) u112 112)⟩,⟨⟨Z980,Z6272,Z980,Z980⟩,Z2220,Z3460,Z5141⟩,⟨⟨Z1304,Z6843,Z1304,Z1304⟩,(R u45 Z2394 45),Z3800,(R (R Z5351 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1362,Z6913,Z1362,Z1362⟩,(R u49 Z2528 49),(R Z4002 u72 72)⟩,⟨⟨(R u103 Z344 103),(R Z5567 u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u93 Z1534 93),(R u103 Z2832 103),(R Z4450 u112 112)⟩,⟨⟨Z671,(R (R Z5774 u100 100) u112 112),Z671,Z671⟩,(R u109 (R u103 Z1911 103) 109),Z3158,(R Z4848 u72 72)⟩,⟨⟨Z1120,Z6580,Z1120,Z1120⟩,(R u12 Z2257 12),Z3563,(R (R Z5207 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1409,Z7276,Z1409,Z1409⟩,(R u49 Z2578 49),Z4194⟩,⟨⟨Z455,(R (R Z5612 u100 100) u112 112),Z455,Z455⟩,(R u93 Z1582 93),Z2965,(R Z4593 u102 102)⟩,⟨⟨(R u80 Z756 80),(R Z5845 u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,(R u103 Z2016 103),(R Z3261 u128 128),Z5062⟩,⟨⟨Z1169,Z6751,Z1169,Z1169⟩,(R u109 Z2318 109),Z3617,Z5267⟩⟩,⟨⟨⟨Z139,(R Z5459 u112 112),Z139,Z139⟩,⟨(R u29 Z1477 29),Z7645,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4270 u20 20) u84 84)⟩,⟨⟨(R Z509 u76 76),(R Z5673 u102 102),(R Z509 u76 76),(R Z509 u76 76)⟩,(R Z1654 u128 128),(R Z3023 u60 60),(R (R Z4763 u72 72) u112 112)⟩,⟨⟨Z927,Z6008,Z927,Z927⟩,Z2178,Z3399,Z5101⟩,⟨⟨Z1229,Z6818,Z1229,Z1229⟩,(R u45 Z2336 45),Z3735,(R (R Z5326 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5502 u112 112),Z267,Z267⟩,⟨(R u29 Z1501 29),Z7778,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2785 u102 102),Z4342⟩,⟨⟨(R Z563 u76 76),(R Z5723 u102 102),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u103 Z1808 103),(R u124 Z3088 124),(R Z4800 u72 72)⟩,⟨⟨(R Z985 u84 84),Z6452,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2230,Z3465,(R Z5155 u100 100)⟩,⟨⟨Z1315,Z6849,Z1315,Z1315⟩,(R u109 Z2420 109),Z3825,(R (R Z5357 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5398 u20 20) u84 84) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1375,Z7055,Z1375,Z1375⟩,(R u113 Z2551 113),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z354,(R Z5579 u112 112),Z354,Z354⟩,(R u29 Z1554 29),(R u120 (R u104 Z2878 104) 120),Z4486⟩,⟨⟨(R Z695 u16 16),(R Z5788 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1945 u40 40),Z3183,(R Z4858 u72 72)⟩,⟨⟨Z1144,Z6596,Z1144,Z1144⟩,(R u45 Z2298 45),Z3572,Z5234⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5436,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1413,Z7341,Z1413,Z1413⟩,(R u49 Z2590 49),(R Z4216 u100 100)⟩,⟨⟨(R u12 Z472 12),(R Z5623 u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u93 Z1592 93),Z2978,Z4652⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z5862,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,(R u109 Z2110 109),(R u64 Z3274 64),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z1195,Z6761,Z1195,Z1195⟩,(R u109 Z2322 109),Z3642,(R Z5283 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5468 u100 100) u112 112),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1486 93),Z7688,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2714 113),(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨(R u12 Z518 12),(R Z5688 u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3030 124),(R Z4782 u72 72)⟩,⟨⟨(R Z931 u84 84),Z6024,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2185,Z3436,Z5116⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z6823,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2361 109),Z3760,(R (R Z5333 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z5522 u100 100),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u29 Z1506 29),(R (R Z2811 u39 39) u56 56),Z4366⟩,⟨⟨(R u12 Z585 12),Z5737,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1821,(R u124 Z3098 124),(R Z4812 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6512,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2238,Z3498,(R Z5163 u102 102)⟩,⟨⟨Z1328,Z6853,Z1328,Z1328⟩,(R u109 Z2424 109),Z3861,(R (R (R Z5363 u20 20) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5372 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,Z6866,Z1349,Z1349⟩,(R u113 Z2509 113),Z3879⟩,⟨⟨Z300,Z5540,Z300,Z300⟩,(R u93 Z1527 93),(R u120 Z2818 120),Z4394⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5746 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z1832,(R (R u124 Z3104 124) u128 128),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6548,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2244,Z3528,(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5407 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1394,Z7107,Z1394,Z1394⟩,(R u113 Z2556 113),Z4138⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5597,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u29 Z1565 29),(R u49 Z2895 49),Z4532⟩,⟨⟨Z722,(R (R Z5802 u102 102) u112 112),Z722,Z722⟩,(R u104 (R u103 Z2004 103) 104),Z3209,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨Z1149,Z6668,Z1149,Z1149⟩,(R u45 Z2308 45),Z3591,Z5246⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5445 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1440,Z7567,Z1440,Z1440⟩,(R u113 Z2613 113),Z4246⟩,⟨⟨Z492,Z5642,Z492,Z492⟩,(R u64 Z1624 64),(R u124 Z2987 124),(R Z4704 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5968,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2157,Z3333,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨Z1200,Z6770,Z1200,Z1200⟩,Z2329,Z3708,(R Z5306 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5480 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1493 93),Z7737,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2756 u56 56),(R (R Z4312 u20 20) u84 84)⟩,⟨⟨Z554,(R Z5710 u100 100),Z554,Z554⟩,Z1758,(R u124 Z3035 124),(R (R (R Z4788 u20 20) u72 72) u84 84)⟩,⟨⟨(R Z960 u20 20),Z6080,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2212,Z3455,(R Z5133 u112 112)⟩,⟨⟨(R u93 Z1287 93),Z6839,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2383 45),Z3774,(R (R Z5345 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z6903,Z1356,Z1356⟩,(R u49 Z2523 49),Z3887⟩,⟨⟨(R u103 Z341 103),(R Z5550 u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1531 93),(R u120 Z2822 120),Z4422⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5769 u100 100) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1840 u40 40),(R u109 (R u93 Z3147 93) 109),(R (R Z4840 u72 72) u102 102)⟩,⟨⟨Z1114,Z6564,Z1114,Z1114⟩,(R u12 Z2251 12),Z3536,(R (R Z5202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1406,Z7124,Z1406,Z1406⟩,Z2575,Z4162⟩,⟨⟨(R u65 Z434 65),Z5602,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1569 29),(R u113 Z2939 113),Z4552⟩,⟨⟨(R Z747 u16 16),(R Z5816 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u104 (R u103 Z2009 103) 104),(R Z3258 u128 128),(R (R Z4897 u72 72) u112 112)⟩,⟨⟨Z1158,Z6736,Z1158,Z1158⟩,(R u109 Z2315 109),Z3614,Z5261⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5455 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z7638,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2617 113),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨Z505,(R Z5654 u102 102),Z505,Z505⟩,(R u80 Z1644 80),Z2997,Z4732⟩,⟨⟨Z883,Z5992,Z883,Z883⟩,Z2162,Z3393,Z5088⟩,⟨⟨Z1209,Z6799,Z1209,Z1209⟩,(R u45 Z2333 45),Z3715,(R (R (R Z5318 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨Z261,(R Z5494 u112 112),Z261,Z261⟩,⟨(R u93 Z1498 93),Z7755,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2773 120),Z4322⟩,⟨⟨(R Z559 u76 76),(R Z5718 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1763 u102 102),(R u124 Z3082 124),(R (R (R Z4797 u20 20) u72 72) u84 84)⟩,⟨⟨Z981,Z6412,Z981,Z981⟩,Z2223,Z3462,(R Z5143 u112 112)⟩,⟨⟨Z1307,Z6844,Z1307,Z1307⟩,(R u45 Z2395 45),Z3817,(R (R Z5352 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5388 u20 20) u84 84) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1368,Z6971,Z1368,Z1368⟩,(R u49 Z2529 49),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u103 Z345 103),Z5571,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1535 93),(R u103 Z2833 103),Z4462⟩,⟨⟨(R Z692 u16 16),(R Z5778 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u109 (R u103 Z1912 103) 109),(R u64 Z3169 64),(R (R Z4850 u72 72) u102 102)⟩,⟨⟨Z1140,Z6584,Z1140,Z1140⟩,(R u12 Z2260 12),Z3564,Z5221⟩⟩,⟨⟨⟨Z87,Z5432,Z87,Z87⟩,⟨Z1410,Z7320,Z1410,Z1410⟩,(R u49 Z2579 49),Z4198⟩,⟨⟨Z459,(R Z5615 u100 100),Z459,Z459⟩,(R u93 Z1583 93),(R u124 Z2973 124),(R Z4594 u102 102)⟩,⟨⟨(R u80 Z758 80),(R Z5846 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u103 Z2021 103),Z3263,Z5072⟩,⟨⟨Z1170,Z6753,Z1170,Z1170⟩,(R u109 Z2319 109),Z3618,(R Z5275 u100 100)⟩⟩,⟨⟨⟨Z141,Z5462,Z141,Z141⟩,⟨(R u29 Z1483 29),Z7646,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u124 (R u120 Z2665 120) 124),(R (R Z4272 u20 20) u84 84)⟩,⟨⟨Z510,(R (R Z5675 u102 102) u112 112),Z510,Z510⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z3026 124),(R Z4766 u72 72)⟩,⟨⟨Z928,Z6012,Z928,Z928⟩,Z2180,Z3432,(R Z5110 u112 112)⟩,⟨⟨(R u120 Z1231 120),Z6819,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u45 Z2337 45),Z3756,(R (R Z5328 u20 20) u84 84)⟩⟩,⟨⟨⟨Z281,Z5508,Z281,Z281⟩,⟨(R u29 Z1502 29),Z7783,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2787,Z4344⟩,⟨⟨Z564,(R Z5724 u102 102),Z564,Z564⟩,(R u103 Z1809 103),(R u124 Z3092 124),(R Z4802 u72 72)⟩,⟨⟨(R Z986 u84 84),Z6456,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2235,Z3488,(R Z5156 u100 100)⟩,⟨⟨Z1316,Z6850,Z1316,Z1316⟩,(R u109 Z2421 109),Z3830,(R (R (R Z5358 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5401 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1380,Z7056,Z1380,Z1380⟩,(R u113 Z2552 113),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z356,Z5586,Z356,Z356⟩,(R u29 Z1555 29),(R u120 Z2879 120),(R Z4494 u112 112)⟩,⟨⟨Z696,(R Z5796 u102 102),Z696,Z696⟩,(R Z1946 u40 40),(R Z3205 u128 128),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z1145,Z6632,Z1145,Z1145⟩,(R u45 Z2299 45),Z3574,Z5235⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5438 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1414,Z7349,Z1414,Z1414⟩,(R u49 Z2591 49),(R Z4218 u102 102)⟩,⟨⟨(R u12 Z475 12),(R Z5624 u102 102),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1593 93),(R u124 Z2983 124),(R Z4656 u112 112)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z5868 u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,(R u109 Z2115 109),(R u64 Z3280 64),(R (R Z5076 u20 20) u84 84)⟩,⟨⟨Z1196,Z6762,Z1196,Z1196⟩,(R u109 Z2323 109),Z3649,(R Z5284 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5471 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1488 93),Z7691,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2731,(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨(R u12 Z519 12),(R Z5693 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3031 124),(R Z4783 u72 72)⟩,⟨⟨(R Z932 u84 84),Z6031,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2186,Z3439,(R Z5118 u102 102)⟩,⟨⟨Z1254,Z6829,Z1254,Z1254⟩,(R u109 Z2362 109),Z3761,(R (R (R Z5335 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5527 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1507 29),(R (R Z2812 u39 39) u56 56),Z4370⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5738 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1822,(R (R u124 Z3099 124) u128 128),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6534,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2239,Z3500,(R Z5164 u102 102)⟩,⟨⟨Z1329,Z6854,Z1329,Z1329⟩,(R (R Z2457 u16 16) u40 40),Z3866,(R (R (R Z5364 u20 20) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15170 ok15170)
