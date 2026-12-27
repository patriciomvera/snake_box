import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s14193 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 129753378816036) (lf 90117) (lf 90117)) (lf 1396146674501828646) (lf 16443416757) (lf 918817892639277080)) (node (lf 81000833945388945089052676) (lf 57730333745221) (lf 3408193) (lf 112155958018078)) (node (lf 83573018345606) (lf 15101206673) (lf 89620667170844) (lf 1008916274136809526)) (node (lf 7046897703) (lf 761885) (lf 79170608939024) (lf 7674728314962298044424))) (node (node (node (lf 4630618117) (lf 6789149506826970382372) (lf 4630618117) (lf 4630618117)) (lf 417835) (lf 3162371) (lf 774704903586414620)) (node (lf 9731956875) (lf 8560262142083443769480) (lf 3244369) (lf 1008900880973955116)) (node (lf 101715094462601) (lf 8117540287063797563540) (lf 123156241842222) (lf 954873077937373256)) (node (lf 90673421238059478307651596) (lf 123709823844560) (lf 8265060158517142978576) (lf 91268994875406))) (node (node (node (lf 10134560903) (lf 7969786164642314584102) (lf 10134560903) (lf 10134560903)) (lf 1614019) (lf 3424537) (lf 1008892084880932892)) (node (lf 1204243) (lf 121509793800333) (lf 3490145) (lf 112155286831150)) (node (lf 10537304204) (lf 53332287332425) (lf 1008918479804039244) (lf 8559964864919107715080)) (node (lf 1450033) (lf 16443547813) (lf 954846689523646488) (lf 9002839851673342902292))) (node (node (node (lf 110511187435657) (lf 7969876242132420296752) (lf 110511187435657) (lf 110511187435657)) (lf 1630279) (lf 3457325) (lf 1008905279020367902)) (node (lf 99516071190661) (lf 53331750395921) (lf 89619861717008) (lf 918833285130879028)) (node (lf 810742502000967812) (lf 778333) (lf 702640711002193936) (lf 8560027915313891016712)) (node (lf 64325255864341) (lf 15906676909) (lf 83568655450136) (lf 6789194535126662774806)))) (node (node (node (node (lf 1204357) (lf 114360350015526) (lf 1204357) (lf 1204357)) (lf 35737953558581) (lf 2007225) (lf 774704900767727644)) (node (lf 95118293082253) (lf 48933703852041) (lf 3547567) (lf 94562295332908)) (node (lf 1253401) (lf 1744981) (lf 89620667351068) (lf 123151745466422)) (node (lf 7046832165) (lf 14832804045) (lf 810727103535677456) (lf 8560181037701221892104))) (node (node (node (lf 11074084997) (lf 7305703376888051138596) (lf 11074084997) (lf 11074084997)) (lf 4362575901) (lf 3482023) (lf 85767678705692)) (node (lf 44531361898509) (lf 15772262603) (lf 3359063) (lf 8265042159511796252716)) (node (lf 119309428007049) (lf 9003002018649834291348) (lf 954862087988478004) (lf 1008918473160179788)) (node (lf 96768634421388) (lf 1876131) (lf 6346382606463792283672) (lf 82473304375316))) (node (node (node (lf 13355835527) (lf 7305739406784581795878) (lf 13355835527) (lf 13355835527)) (lf 1613893) (lf 3440925) (lf 8265096193911231774748)) (node (lf 1220629) (lf 8707800064226900869260) (lf 3482023) (lf 918844280247222318)) (node (lf 120956816359564) (lf 12691792317210438565960) (lf 684626310210977808) (lf 101164197019656)) (node (lf 4362477615) (lf 1621353597059760200) (lf 774702702415675416) (lf 101165136543766))) (node (node (node (lf 900803497552822404) (lf 8560226100085774745656) (lf 900803497552822404) (lf 900803497552822404)) (lf 1646665) (lf 3391797) (lf 116553870131230)) (node (lf 117110136348821) (lf 15101206733) (lf 89620398456856) (lf 8265042163909842763828)) (node (lf 3691372583) (lf 1810635) (lf 900799095143383056) (lf 7969741112153366380552)) (node (lf 101716973625493) (lf 15906709681) (lf 8264952076524132401176) (lf 8560117995003019984918)))) (node (node (node (node (lf 1335431) (lf 127555160834096) (lf 1335431) (lf 1335431)) (lf 35737953558553) (lf 16443580633) (lf 900805692213149724)) (node (lf 112711552966797) (lf 128107668906183) (lf 3260741) (lf 8264952087519248678956)) (node (lf 31337759301641) (lf 102762089264516544363790356) (lf 10939269150) (lf 1008916274136809536)) (node (lf 3825606665) (lf 6510338079) (lf 79170609004560) (lf 90169349013516))) (node (node (node (lf 13221601413) (lf 7969822192339821985828) (lf 13221601413) (lf 13221601413)) (lf 499765) (lf 3244303) (lf 85766202376220)) (node (lf 10035389090457605750792) (lf 59928820162629) (lf 3539287) (lf 8265096202707324796972)) (node (lf 972878684850651272) (lf 12617996333166656798742) (lf 116559171977270) (lf 11006148635)) (node (lf 129753983254668) (lf 7047258181) (lf 7379400274593406222360) (lf 96766955749396))) (node (node (node (lf 1677860873) (lf 9002839861568947552294) (lf 1677860873) (lf 1677860873)) (lf 97926681115941660810297348) (lf 3359007) (lf 954857684640038942)) (node (lf 46732801187861) (lf 13624729743) (lf 3219847) (lf 112155958018094)) (node (lf 1288081172555055118) (lf 15101272277) (lf 684626311821590544) (lf 118756383326216)) (node (lf 3288702993) (lf 15906726091) (lf 7822194189957278826520) (lf 129752439291926))) (node (node (node (lf 5033287691) (lf 8560226106682844512324) (lf 5033287691) (lf 5033287691)) (lf 48933703852103) (lf 3424567) (lf 112155286831134)) (node (lf 7822230218758660702340) (lf 15101206673) (lf 89620398735384) (lf 109955995140150)) (node (lf 3288653861) (lf 6510321741) (lf 774698303832293392) (lf 7674638242969750470664)) (node (lf 134152768102564) (lf 15839592624) (lf 83568655515672) (lf 91270471270436)))) (node (node (node (node (lf 1597579) (lf 127556503011396) (lf 1597579) (lf 1597579)) (lf 3825639449) (lf 134155989614776) (lf 774704900902060060)) (node (lf 7527046286980976582788) (lf 128106595131529) (lf 3260743) (lf 900814488306450476)) (node (lf 10330573028832560988180) (lf 119311307415701) (lf 94568939110444) (lf 116554004594752)) (node (lf 3154485291) (lf 6510288977) (lf 79170609086480) (lf 129751768203276))) (node (node (node (lf 2617368583) (lf 8560262117887677497380) (lf 2617368583) (lf 2617368583)) (lf 4362543153) (lf 3490065) (lf 900805692213428252)) (node (lf 97316510998665) (lf 100344827939109294114897932) (lf 3473755) (lf 4295409710)) (node (lf 10478020865789331144716) (lf 48934106603545) (lf 112161125400640) (lf 82472499068936)) (node (lf 61026184060967) (lf 16443613413) (lf 83565970964504) (lf 127553281785876))) (node (node (node (lf 84122371432583) (lf 7969822198936891752496) (lf 84122371432583) (lf 84122371432583)) (lf 7822338331541218279556) (lf 3490079) (lf 109955994992670)) (node (lf 117108525670547) (lf 13557612686) (lf 3473789) (lf 123151745466414)) (node (lf 1351717) (lf 15101272265) (lf 684626313969074192) (lf 6125057697579801018376)) (node (lf 11879678096) (lf 15906726093) (lf 83567179055128) (lf 6789140491931134230550))) (node (node (lf 24740957921293) (lf 57729259986953) (lf 3391803) (lf 954873077803057182)) (node (lf 47830836387863) (lf 123709085556881) (lf 89620666892316) (lf 123151745286198)) (node (lf 3825606695) (lf 761941) (lf 774698306516647952) (lf 7674674271766769500168)) (node (lf 31339772796967) (lf 2007157) (lf 954846689523925016) (lf 108862657576996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 134151425392676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1396146674501828630) (lf 134705476960436) (lf 8265060162915189489688)) (node (lf 86321394720907) (lf 48933166948361) (lf 3440961) (lf 1008918473160097822)) (node (lf 10201784466) (lf 5839167571) (lf 900809546141335580) (lf 112155958018102)) (node (lf 7046750217) (lf 15101305045) (lf 1008885487811018768) (lf 7969876220142187741192))) (node (node (node (lf 4630683653) (lf 7969741127546529169444) (lf 4630683653) (lf 4630683653)) (lf 1414163271698956314) (lf 3195139) (lf 8264916049926136627228)) (node (lf 9731956871) (lf 8560262142083443753096) (lf 3391829) (lf 7527172396562072010796)) (node (lf 119307280507017) (lf 9003002018649834406036) (lf 123158389325870) (lf 1008916274136924232)) (node (lf 90673421238057828838834188) (lf 15101296856) (lf 8265096187314162008080) (lf 96766553096206))) (node (node (node (lf 11208302727) (lf 8560081975002093977638) (lf 11208302727) (lf 11208302727)) (lf 1630403) (lf 3522841) (lf 900805693153017884)) (node (lf 1543675923) (lf 130305886822541) (lf 3514795) (lf 116553870213166)) (node (lf 120956816359564) (lf 53332287332377) (lf 123156241842262) (lf 90169080578056)) (node (lf 3288719405) (lf 15369543845) (lf 83568655319064) (lf 90170020102166))) (node (node (node (lf 684626317392527492) (lf 7969930285327948841008) (lf 684626317392527492) (lf 684626317392527492)) (lf 12027736542807803314182) (lf 3506477) (lf 4295409694)) (node (lf 117108257235077) (lf 53331750363153) (lf 89619861864464) (lf 954862082686713908)) (node (lf 1026919682631049378) (lf 761931) (lf 7822122127965194256400) (lf 6494001586253917896712)) (node (lf 64324987297813) (lf 15906480301) (lf 1008889885857529880) (lf 8560081966206000955414)))) (node (node (node (node (lf 1335429) (lf 127554489745446) (lf 1335429) (lf 1335429)) (lf 3825655861) (lf 1908953) (lf 85764994220060)) (node (lf 112710479126669) (lf 57729796874249) (lf 3178821) (lf 94563771727916)) (node (lf 13745439023113) (lf 64327403610181) (lf 1008895937198424092) (lf 918844280247222336)) (node (lf 3825508361) (lf 14832803997) (lf 8264952072126085890064) (lf 7969930263337716285448))) (node (node (node (lf 13221568645) (lf 7969786163542802956324) (lf 13221568645) (lf 13221568645)) (lf 532541) (lf 3514795) (lf 1008892084880785436)) (node (lf 44533509398543) (lf 13758980235) (lf 3408215) (lf 918828887755554860)) (node (lf 828746454143238280) (lf 48934106587159) (lf 1008905283517022260) (lf 1008922871206690900)) (node (lf 129754184655012) (lf 1925283) (lf 702645107840745496) (lf 6124994653782087483412))) (node (node (node (lf 13355901063) (lf 7674674288259443916838) (lf 13355901063) (lf 13355901063)) (lf 46734412161093) (lf 3473693) (lf 1008892084881113116)) (node (lf 29139004497941) (lf 8707854109071898132620) (lf 3252619) (lf 954873077803057198)) (node (lf 1288046537603203086) (lf 12691760790363645214744) (lf 6346364587667236257808) (lf 107761266884616)) (node (lf 3288719377) (lf 1908965) (lf 774702703086764056) (lf 114359276273686))) (node (node (node (lf 900803498022609030) (lf 7674737355146901635140) (lf 900803498022609030) (lf 900803498022609030)) (lf 44535120453701) (lf 3424565) (lf 5771804702)) (node (lf 6641530511650192507012) (lf 1712333) (lf 89620398587928) (lf 8265060178308352278580)) (node (lf 1368226) (lf 1728715) (lf 954842291477135376) (lf 8560036922513145774088)) (node (lf 134702591025317) (lf 15906513073) (lf 83567179120664) (lf 7674728322658879438870)))) (node (node (node (node (lf 1597575) (lf 118759604551736) (lf 1597575) (lf 1597575)) (lf 3825655833) (lf 16443580601) (lf 954848888546902044)) (node (lf 7526974222789667537028) (lf 119310502125705) (lf 3162439) (lf 94562295398444)) (node (lf 48932092846103) (lf 102762974726248130400632852) (lf 116559171977246) (lf 954875276826345536)) (node (lf 7046897713) (lf 6376054815) (lf 1008885487811084304) (lf 91268860657676))) (node (node (node (lf 11074183301) (lf 8560118002699601379364) (lf 11074183301) (lf 11074183301)) (lf 4094009373) (lf 3375377) (lf 900805692213346332)) (node (lf 10035389090457605734408) (lf 44535388872717) (lf 3277145) (lf 1008900880974135340)) (node (lf 237595) (lf 1777753) (lf 123156241842230) (lf 11811553307)) (node (lf 26941189349415) (lf 7852564549) (lf 702645110525100056) (lf 101165002326036))) (node (node (node (lf 40133852274697) (lf 8560262118987189125158) (lf 40133852274697) (lf 40133852274697)) (lf 117111747322053) (lf 3408159) (lf 94563771711518)) (node (lf 83418980732527781374738436) (lf 13960298694) (lf 3375485) (lf 1008918473160097838)) (node (lf 319523) (lf 123709622493337) (lf 684626312492679184) (lf 127552476479496)) (node (lf 35737416605713) (lf 15839617226) (lf 774702704563159064) (lf 10067230742))) (node (node (node (lf 9597722763) (lf 8560262135479863541828) (lf 9597722763) (lf 9597722763)) (lf 57729796874311) (lf 3506487) (lf 116553870213150)) (node (lf 7822230220957683957892) (lf 1712273) (lf 954852741401444376) (lf 112155286831158)) (node (lf 3825524773) (lf 794717) (lf 774698305040252944) (lf 7969786148149640167432)) (node (lf 134152768102548) (lf 15839396016) (lf 1008889885857595416) (lf 96768029491236)))) (node (node (node (node (lf 1335443) (lf 129755526299716) (lf 1335443) (lf 1335443)) (lf 4362543129) (lf 958573) (lf 774704901438930972)) (node (lf 1171471) (lf 128107668906121) (lf 3457357) (lf 918828887084367916)) (node (lf 10330573028832560988168) (lf 134705007206549) (lf 94568939257900) (lf 1008922871206674496)) (node (lf 59926403915789) (lf 12986944728738600517712) (lf 1008885487811166224) (lf 6789149493632830849036))) (node (node (node (lf 4764852231) (lf 6789194543922755797030) (lf 4764852231) (lf 4764852231)) (lf 1441187618913452080) (lf 3522833) (lf 918820090991345692)) (node (lf 114908697043081) (lf 114912724082885) (lf 3375457) (lf 109955995058222)) (node (lf 10478164998020038606868) (lf 53332287348809) (lf 10939449408) (lf 6493929528659879837704)) (node (lf 25841409253391) (lf 15906676933) (lf 83567178924056) (lf 134150351650836))) (node (node (node (lf 110510650499207) (lf 8560118009296671146032) (lf 110510650499207) (lf 110510650499207)) (lf 8412634141899923931268) (lf 3522847) (lf 116553870065694)) (node (lf 86321931657349) (lf 1712209) (lf 3506557) (lf 98960341909556)) (node (lf 3557138469) (lf 15101272217) (lf 8264825971336519286800) (lf 6493992579054663139336)) (node (lf 3691421747) (lf 15906726061) (lf 900803493190025240) (lf 6494001593950499291158))) (node (node (lf 42333143965709) (lf 48933703852101) (lf 3440955) (lf 109956934729758)) (node (lf 47832447000599) (lf 14027432081) (lf 89620667023388) (lf 918844280247222326)) (node (lf 3288653833) (lf 6241820701) (lf 8264916043329066860560) (lf 7969822176946659196936)) (node (lf 31339772698647) (lf 7852433461) (lf 83568655597592) (lf 114360215797796))))) (node (node (node (node (node (lf 1106053) (lf 96768163708966) (lf 1106053) (lf 1106053)) (lf 1396146674501730326) (lf 2007273) (lf 8265096191712208519192)) (node (lf 112710479093899) (lf 57729259970569) (lf 3473729) (lf 1008922871206674462)) (node (lf 10201784454) (lf 14295916691) (lf 918823944650850332) (lf 1008918473160097846)) (node (lf 3825606693) (lf 15101305037) (lf 810727102059282448) (lf 8560172030501967134728))) (node (node (node (lf 9463472261) (lf 8560036937906308562980) (lf 9463472261) (lf 9463472261)) (lf 4362575925) (lf 3219847) (lf 85766202310684)) (node (lf 79174434898054) (lf 1663051) (lf 3424597) (lf 7822320301741961707564)) (node (lf 101715094446217) (lf 9002984002601856041108) (lf 98966985687092) (lf 954875276960628812)) (node (lf 130304007577765) (lf 15101296848) (lf 1008885487811346448) (lf 101164599672846))) (node (node (node (lf 13355786375) (lf 9002803832771928522790) (lf 13355786375) (lf 13355786375)) (lf 1663171) (lf 3375389) (lf 8265042150715703230492)) (node (lf 14161191059) (lf 8707854109071898132676) (lf 3178857) (lf 5771886638)) (node (lf 14765236372) (lf 48933972287513) (lf 123158389325910) (lf 91268592222216)) (node (lf 35737416622125) (lf 7047274535) (lf 1008889885857398808) (lf 91269531746326))) (node (node (node (lf 7379382255801213173892) (lf 7674728341350577111096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 13490512007) (lf 3359023) (lf 109955995058206)) (node (lf 117110136316053) (lf 12396644407632368042000) (lf 1008895936393117712) (lf 98961818386484)) (node (lf 1026915284114751620) (lf 12765570287955020955674) (lf 8264843985735028801552) (lf 6789149491433807593480)) (node (lf 93091568025198314593337380) (lf 1067481769849749676) (lf 810731499434704920) (lf 8707655918795945803798)))) (node (node (node (node (lf 1138823) (lf 101166881374256) (lf 1138823) (lf 1138823)) (lf 31339772813337) (lf 1908921) (lf 85765531090972)) (node (lf 112711552868493) (lf 57730333745161) (lf 3195205) (lf 1008900880973807660)) (node (lf 31337759301653) (lf 48933972254741) (lf 1008913529384468508) (lf 954873077803057216)) (node (lf 7046897701) (lf 14832738461) (lf 79169132609552) (lf 8560226073697495678984))) (node (node (node (lf 10000375941) (lf 8560081973902582349860) (lf 10000375941) (lf 10000375941)) (lf 4094074925) (lf 3547567) (lf 810733699129049116)) (node (lf 10035244958226898321416) (lf 1925323) (lf 3424599) (lf 8265060173910305767468)) (node (lf 972878684850667668) (lf 48934106488855) (lf 1008913530995081268) (lf 10066550806)) (node (lf 1062946280693858444) (lf 128658162860194) (lf 702645108377616408) (lf 9002686729286012026900))) (node (node (node (lf 13356032135) (lf 8560118003799113007142) (lf 13356032135) (lf 13356032135)) (lf 97926090784102505085681668) (lf 3490077) (lf 94561087356958)) (node (lf 46731190542357) (lf 8707854109071898083468) (lf 3449251) (lf 109956934729774)) (node (lf 10551960965571011592206) (lf 12691792317210438467608) (lf 684626311284719632) (lf 108860778528776)) (node (lf 35737416622097) (lf 15638241481) (lf 7379472332187444281368) (lf 118757322850326))) (node (node (node (lf 900803498022609028) (lf 8560181070686570725444) (lf 900803498022609028) (lf 900803498022609028)) (lf 57729259987013) (lf 3359031) (lf 123151745204254)) (node (lf 7822122132367603810436) (lf 1712329) (lf 810737553325326360) (lf 8265096207105371308084)) (node (lf 11208507526) (lf 14765670602) (lf 79170608807952) (lf 6789194527430081380360)) (node (lf 134702591025301) (lf 15638077617) (lf 900803493190090776) (lf 8560172038198548529174)))) (node (node (node (node (lf 1204363) (lf 12348932152) (lf 1204363) (lf 1204363)) (lf 4362543157) (lf 16443449529) (lf 85767678574620)) (node (lf 7527046280383705464964) (lf 128106595147913) (lf 3211591) (lf 94563771793452)) (node (lf 31337759285257) (lf 119311307530437) (lf 123156241842206) (lf 112155958018112)) (node (lf 7046832137) (lf 1843297) (lf 900799095143661584) (lf 96766418878476))) (node (node (node (lf 13221666949) (lf 9002839860469435924516) (lf 13221666949) (lf 13221666949)) (lf 499757) (lf 3408145) (lf 85767678771228)) (node (lf 97316511015053) (lf 100344827885064449117683724) (lf 3359067) (lf 98960341893166)) (node (lf 253979) (lf 53332287348821) (lf 123158389325878) (lf 828752495148040219)) (node (lf 26941189349391) (lf 15638241477) (lf 8264843990133075312664) (lf 114359142055956))) (node (node (node (lf 4899086345) (lf 7231952435987167510576) (lf 4899086345) (lf 4899086345)) (lf 125908377247941) (lf 3440927) (lf 1008900880973791262)) (node (lf 83418980840614172431630340) (lf 13960298638) (lf 3391869) (lf 116554004594734)) (node (lf 1351843) (lf 14564368585) (lf 7526956208386795044880) (lf 129751499767816)) (node (lf 4362477585) (lf 1941613) (lf 8264916047727113371672) (lf 134150485868566))) (node (node (node (lf 13624270987) (lf 8560226107782356140102) (lf 13624270987) (lf 13624270987)) (lf 44535120453641) (lf 3522871) (lf 5771886622)) (node (lf 7822230220957885309060) (lf 14027432137) (lf 89620398915608) (lf 116553870213174)) (node (lf 2617548809) (lf 6510321693) (lf 7379472327789397770256) (lf 8560081958509419560968)) (node (lf 134152566636692) (lf 15570960560) (lf 900803493190172696) (lf 101166076067876)))) (node (node (node (node (lf 7158066364012550996100) (lf 127556637229126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12416622745) (lf 1711431637323710524) (lf 774704902110019612)) (node (lf 25840603766799) (lf 8560262142083443769540) (lf 3490125) (lf 954857684640202796)) (node (lf 10330573028832560971784) (lf 134704470204565) (lf 98966985670702) (lf 123151745466432)) (node (lf 90671650296583557193433100) (lf 123709890961617) (lf 7822320286348798918672) (lf 82472901722126))) (node (node (node (lf 4765048839) (lf 7231916401692590342182) (lf 4765048839) (lf 4765048839)) (lf 565315) (lf 3277077) (lf 954848888547180572)) (node (lf 936845489248256136) (lf 112713566560397) (lf 3408225) (lf 123151745204270)) (node (lf 10478164998020038606860) (lf 53332287348761) (lf 123156241842240) (lf 7231799291609604079624)) (node (lf 61026049810471) (lf 15906676901) (lf 900803493189894168) (lf 9002749779680795328532))) (node (node (node (lf 110510650499205) (lf 9002839867066505691184) (lf 110510650499205) (lf 110510650499205)) (lf 8412670170696942895236) (lf 3375405) (lf 123151745138718)) (node (lf 99516339658901) (lf 53331750395977) (lf 3539325) (lf 1008905279020384308)) (node (lf 99517413499013) (lf 14564270233) (lf 6346382602065745772560) (lf 6789140484234552836104)) (node (lf 1482805) (lf 130307900154029) (lf 918817891967942680) (lf 6789149499130388987926))) (node (node (lf 42334217707533) (lf 57729796874309) (lf 3506491) (lf 1008916274136809502)) (node (lf 47832447049751) (lf 15101206729) (lf 810737553593761820) (lf 954873077803057206)) (node (lf 7046832167) (lf 761933) (lf 79169132544016) (lf 8560117987306438590472)) (node (lf 30239992635415) (lf 16443547861) (lf 1008889885857677336) (lf 118758262374436))))) (node (node (node (node (node (lf 1138821) (lf 101166210285606) (lf 1138821) (lf 1138821)) (lf 1515577) (lf 2007257) (lf 1008889885857857560)) (node (lf 86321394720901) (lf 57730333810761) (lf 3522881) (lf 123151745466398)) (node (lf 10134634630) (lf 116562394103954) (lf 954852741669879836) (lf 1008922871206674486)) (node (lf 3288637449) (lf 15101304989) (lf 7822230214356251344912) (lf 7674737322161552801800))) (node (node (node (lf 10000343173) (lf 6789194542823244169252) (lf 10000343173) (lf 10000343173)) (lf 4362575917) (lf 3449251) (lf 900805692213280796)) (node (lf 1187857) (lf 1679563) (lf 3539285) (lf 900814489246040108)) (node (lf 119307280490633) (lf 9003002017000365523092) (lf 98966985769012) (lf 8265096220299510841420)) (node (lf 130304007577741) (lf 15101264080) (lf 702645106767003672) (lf 127552879132686))) (node (node (node (lf 11208351879) (lf 7231952430489609371686) (lf 11208351879) (lf 11208351879)) (lf 1728707) (lf 3391773) (lf 8265060165114212745244)) (node (lf 14161207443) (lf 8117504253868195217548) (lf 3285391) (lf 123151745286190)) (node (lf 14765236364) (lf 53332287234073) (lf 5756068777307456864272) (lf 96766150443016)) (node (lf 26941189365777) (lf 6912794663) (lf 774702701878804504) (lf 96767089967126))) (node (node (node (lf 900799099506311300) (lf 8560172056890246201400) (lf 900799099506311300) (lf 900799099506311300)) (lf 109964519030918) (lf 3457327) (lf 112155286749214)) (node (lf 117108525670533) (lf 1513262256791027728) (lf 734172511369134104) (lf 1008905279020466228)) (node (lf 8412526040113556504708) (lf 1810643) (lf 79169132412944) (lf 7674593206973476683784)) (node (lf 93091568025198314593337364) (lf 15906709713) (lf 810731500105793560) (lf 9002803823975835500566)))) (node (node (node (node (lf 1204359) (lf 118759067680816) (lf 1204359) (lf 1204359)) (lf 4362543159) (lf 1777849) (lf 85766202179612)) (node (lf 112710479093893) (lf 110514274869385) (lf 3227973) (lf 810742495222071340)) (node (lf 48929945346069) (lf 102762974726248130400632900) (lf 98966985670686) (lf 109956934729792)) (node (lf 7046733833) (lf 6510338135) (lf 900799095143579664) (lf 8560262102494514708488))) (node (node (node (lf 11074117765) (lf 9002803831672416895012) (lf 11074117765) (lf 11074117765)) (lf 4094074909) (lf 3195149) (lf 8264952078723155656732)) (node (lf 10035389090457605750796) (lf 1679437) (lf 3490135) (lf 954857684774584364)) (node (lf 972878684850667656) (lf 12617996333166656897046) (lf 10939269174) (lf 747680004065943574)) (node (lf 129754184654988) (lf 7315726437) (lf 702645109048705048) (lf 90169885884436))) (node (node (node (lf 1122313) (lf 8707691956389057855526) (lf 1122313) (lf 1122313)) (lf 97926681079912863791333380) (lf 3522845) (lf 94562295316510)) (node (lf 46732801155093) (lf 14027415751) (lf 3187075) (lf 1008916274136809518)) (node (lf 1288081172555055126) (lf 12691792317210304249880) (lf 6641512492847125954576) (lf 114358336749576)) (node (lf 4362477613) (lf 1908937) (lf 7527046284777389129752) (lf 127553416003606))) (node (node (node (lf 1006739467) (lf 7969930296323065118788) (lf 1006739467) (lf 1006739467)) (lf 40136939708425) (lf 3408183) (lf 109955995140126)) (node (lf 7822230220957885309074) (lf 1843409) (lf 89620398653464) (lf 1008905279020646452)) (node (lf 11208507526) (lf 1810525) (lf 1008885487810887696) (lf 7231916385199915925512)) (node (lf 101167217803412) (lf 15839592656) (lf 918817891968008216) (lf 8560226081394077073430)))) (node (node (node (node (lf 1335435) (lf 108864805060676) (lf 1335435) (lf 1335435)) (lf 35737953542169) (lf 15638143161) (lf 1008892084880654364)) (node (lf 7527046286980976582794) (lf 119310502109321) (lf 3227975) (lf 1008900880973873196)) (node (lf 48932092846101) (lf 134704470319253) (lf 123158389325854) (lf 1008918473160097856)) (node (lf 7046897673) (lf 53332690018385) (lf 954842291477413904) (lf 114358605185036))) (node (node (node (lf 13221798021) (lf 8560181053094384680996) (lf 13221798021) (lf 13221798021)) (lf 499741) (lf 3457297) (lf 1008892084880850972)) (node (lf 97316511015049) (lf 100344827939109294114947084) (lf 3391835) (lf 1008905279020367918)) (node (lf 1286173) (lf 48934106603593) (lf 109962102112320) (lf 81372987424776)) (node (lf 26941189316623) (lf 15638241445) (lf 774702701744472088) (lf 118757188632596))) (node (node (node (lf 4899151881) (lf 7674674293757002055728) (lf 4899151881) (lf 4899151881)) (lf 8412670172896167502018) (lf 3473695) (lf 4295344158)) (node (lf 117108257235091) (lf 13960265870) (lf 3416479) (lf 1008922871206674478)) (node (lf 1368227) (lf 14564368537) (lf 7822104113566684741648) (lf 134149546344456)) (node (lf 11879686289) (lf 7315497005) (lf 83566507966488) (lf 6493992586751244533782))) (node (node (node (lf 1155085) (lf 8560262142076933308496) (lf 1155085) (lf 1155085)) (lf 57730333745223) (lf 3359035) (lf 123151745286174)) (node (lf 30238650343447) (lf 15101206733) (lf 1008895936929988632) (lf 5771886646)) (node (lf 7046750245) (lf 6241820749) (lf 7527046280379342618640) (lf 7231952413996934955016)) (node (lf 1098979476296204436) (lf 129757943038128) (lf 918817891968090136) (lf 107763145932836)))) (node (node (node (node (lf 1409392645) (lf 6494001601647080685604) (lf 1409392645) (lf 1409392645)) (lf 12416614552) (lf 794689) (lf 7822194192156302082076)) (node (lf 9961448974183116652550) (lf 8560226109437932765320) (lf 3539277) (lf 94563771875372)) (node (lf 84122774184073) (lf 9003002018649834406084) (lf 10939269166) (lf 7822338331533634011208)) (node (lf 90673421238059478307651620) (lf 123709823844560) (lf 8265042144118633463824) (lf 90169483231246))) (node (node (node (lf 9597689991) (lf 7674638259462424887334) (lf 9597689991) (lf 9597689991)) (lf 581699) (lf 3408153) (lf 85767678853148)) (node (lf 936845489248239752) (lf 130306960629957) (lf 3473761) (lf 109955995140142)) (node (lf 85837127663780156267462668) (lf 48934106505241) (lf 123158389325888) (lf 7674521149379438624776)) (node (lf 11142049619144025096206) (lf 16443547845) (lf 918817891967811608) (lf 6494001592850987663380))) (node (node (node (lf 110511187370117) (lf 7674728336952530599984) (lf 110511187370117) (lf 110511187370117)) (lf 8412670172895966150788) (lf 3391789) (lf 98960341893150)) (node (lf 117108525703317) (lf 44535388905489) (lf 3383707) (lf 900818886352961588)) (node (lf 125906229502117) (lf 1008925627771322520) (lf 6641530507245635469328) (lf 7969732104954111623176)) (node (lf 64324987412517) (lf 15906676941) (lf 954846689523777560) (lf 7969741119849947774998))) (node (node (lf 42334217805837) (lf 44535120437257) (lf 3375425) (lf 954875276826345502)) (node (lf 83573018345606) (lf 14027399313) (lf 89620667088924) (lf 109956934729782)) (node (lf 3825524745) (lf 6241755165) (lf 900799095143514128) (lf 7305793433487435923464)) (node (lf 11437233557518980268054) (lf 16443547829) (lf 8265042148516679974936) (lf 127554355527716))))))
set_option maxRecDepth 524288 in
private def p14193 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30618c8240815700d418e40a9856e11f41b2409f85a20db2040c4dd083901c615483d280df0e24456405d8082019a01ec3c302c900ee014816080730374010c38d0289007e2378202801f0b241b482cc80070dac16a400180861e7c3f887fb000602ac00784cd04d2007c14d82990fe61fdc3fe803b007a06dc24b8431013e000424a848d04a205e43fa84131005007e00f817d0ffd007e00187f2801f1334038889b00071e7c3f8800301a6133414d87fd0ff613340a9803904d200f424c84af047a030c24a842f091a08fc14a829b001e035402e80b90f22007c037802105660204211824d026e030418480ec801f02a401284a1001e01043e184cb07320d341a48113021e0c2418587f50f5e03c40f6880281ab1fec2668269007a125c23d823d0186035417282af05660ac43c88801034e0412061c26905361ff401e8499095e0424127811f0f860cb4061424f87320d3c185830d080a1ef200fc7af003e1e4211ec2990fed034e266800300e30a543fc400380e2000c26680d30fe21fe43ff8269007a124c26283c50fee0ec41e440d3852e1ff2038c7f1099a000c199829d078a13243ff80d3099a09a43fd823d0056029c05480630ff2003401e83b3092620042628070847b1fec266826901aa1fe401e849708f60b9a06ac3990ff5034e266812102120ccc13487fb0ff2132c01e8499095e030e1cc834c80e30ebc1e440238776097a001c7f10f3e133414984c90ffa133402282690ff60a3c00184a101521ffc3c8824f0566123c23d839905c9000e2668121024a1ffc01c8153021208f413487fb01aa01dc3e187310f5e008c23b830d0186122c2488003087a12bc03880d281ab09a43fd87c30f2203543d7428f899a0a3c3fb40d5804601bc15984d081a70354069834f069608bc1ba813d072e0cac23c844489a308f4061830d0006122c126424f8042093a1e3c3c70cf603dc37f43c781f603e433243b580560ed412d40ab81561fca1e2c3c5078e20da25bc4b7106620840be8826899f0dac16344cd91560b5a265c7f90ffa0cb43e144c98fea06043ff4487877622b218ec31d090d02a63cf80a90f21093e159824e8987099c16b401f803e0c34159824c8107020c00e44c1870e050a25cc385074912de25b882d02f2209225bc1810326207a1d0c8b5074112d6119887e8943009445b413b826604ea0a5c1350295054609a8150827b04cc09e413f826604fa09cc1330271093611e824c89130824443414f826a053a0a6c135029911de140847688eb122423a445b8912116a227c489089d110e2448442893b130c260449b8986127223ec4c9093510de264843688d71334235442589ae1092131c4d704c511e626f847888db137c236447b89961282217c4d1085d000e267800286cb12e41b24479896a0d92212c4b706c9088e23e8222884311ec111426388f2088a001c4210005059e0aa8166848f091c44e403d807a098a120c2410849225e120889682c705540b1416582aa059212cc24104b1097e120825e84cf090c1334307848e0c1a0b0c15502c1096e120825a84af090412b44b3848212ca45bc0b900c522d61b482d488ef008c23b48b3852622ae12188aa889b113411184c308f9010e021816e915b0a9c165416b82ae05aa251c4d7094511de11e83b11159111e223823a804f0494013429180960a421b3c2430096099a194c4df08ee088a06ac0c3021e0c3401180d4809b055c0264325864a0d9c1944027804e01a212ec24104b922c61c5814285830a9c16a429184860a4413342bd85820af41b648af8872114a1d9c1a705860252128c23d07660c2c12848ad861a0942243c241090d22ae02282668863132c21848a9800a04020b6c2f107410136026816c914f0bbc1d24813845608d43474105804a018c0068094820704140078102805f055401781608f6f086410582150bd5045e08b87b7102604343e64117822e1ecc08987a8822f045c08787c8914b0bf41ac83a6893f1364230c4c908c1059e1e18166887710ec15a8489093d01ce03980a491470da41694471899a11c2450c0a30179227e00883ac84c70f1c11f8262913b031c18344a5899a1292249c4cf0925226e44d889d101605c43ff489d831205f43f8489b8fe620440bb8804849f08f41d8827d049d026615382c6812f025c003809891330b8405743638712094c16342b9826a03dc0a742b5856a0d8c15c40f5865e109c22a40ef855a0f4a036c0ef001203d2035c06d000a01aa212c03504b1108e0018425084511062668440912f0ed412b44c787120db2259c3c3006e096a257c4c7096511462578450912b0e1415382e9058d039e22884df0975038e07380d90039035e06b80e3003921ee1c5887a86430e24190416f82ae05ba449c3d5033d10f6263843c891b134424644a989be12a2448c4390979117e26b845e895f137c26944ad898612ba213c427095902461c68090911f11ac266844889b7220426d4429885210dc0574447890210e626b8446885710ac21c44698902135c234488d86060cba445c133070204ea444c0dd0289221e0ed8202890f0efc12e442d885a121a233c4c908cd119626f846489ab135c26a488588fe220e26f845088b3130c22c40918122051a440c42b089921fe0998079027a21f60578435888e135c21a487b81be051243cc2ad05a5) (q (ReplayFast.packedGroup 6 0xb6c0fdc1d907e506f605381dd07c20174249822b014e06f434686cf0cba18ac03c838107a612d4222843905b60b7c44184810da6052c11d82a7058207ec03980470f2506f6249822b1006124c115847f0902220c2328439100204d40a5854f037a07ec0df81fd83321aca0dec46d0f4a205402381bd100e07f419448018caa0f4c30b42218d1a0f4c315405d83aa08ac0b5805d04421af432e86d9100203f41c9823b09bb22140a74221813a19b4107888080bb029c0ee83e10456017406e822110ea10cc23f88870e0219b438480550726043c05682df00ee137438248878456200a43ac8830a661e4633685358a9e1c22299c46d08ca05a4107879080bb029c0ee83e104560174110c6bd0cba1b6440080fd10ea08ea02ec22b00ba08ec29a820f0e0214cc3368709056e0e4c02a810f05b60fbc1e5820181de0eb202ec22b014e11fc2408883087208040ae813b019201720aec6170a9e192a02ec1ef03e60574203813100ba04b2100c3610702054430b41bd844206f4100454f813a153a440c169100d21fe03c83d307630ec43d3c46108951e461348221037d0f861e682ed0d3207641edc2ed079e0fbc21f83db07c20adc3c885150a4202743d387a502d606043d041b187c2057c0d84875910a052a3fbc6030e0a1ca410887f6906f220c23f8803841e08ea400c20f0d7913de28a8543092e13da089c103101a203c3e381130be61ff630380fd0b891fe62f9870901f219b23fbc0fb0f911ef60f881f3006605923d7c6970422175229ac20f0a6904160e38199046a0f5c03e84cd08ba220c2328677026a027408286f90f4706fc0fe814a8a7f0f3c1f744dd871a05221e6c4dd079a0bb40ec8698805b05140168146892707340e9868c805b00b404a43cd892614fc29e82b707991e7e36381cb0f461b1c37c804702d2072c40243cd89260bb429e853f01de0fbc1e683ac8927081c115849307b60f8439881c107d610fc11d847f110608741d684f70a2a14842a385328f230eb4245801701491cc61768699879e0fd233dc0fd029510fe122843e89270f3c249455f910a08ea162c253058914b603b88ac89bb1b9c115852b0a5a137435b81cd0cf61a440cc855f08ba13341ef86ea8cf714ac29682b689bb1b9c11584dc899b0f5c266455f9106157c33044dd8dce0f3c26e86b70dde1b740b4820f047611fc236820501fa1982268c35509a1157e04e86ef0a9f0e4c0a84547813a03dc0a544df88fe08ea26ec1c107e1136e07e8393029d135e072832487a70e041e944d184a60c92266c07d0341125617683f489270bb41f74487854e121a21ec38f092905361c9814c83bf08bc0ef41af83ae06ba1dac23308790b4611b849285970e1416540e9846a0b4201ec38b01d100de01b803c85330a641da4167806e059a21ec37f0879132e1bf8447087913261bc80cd046e04ea262c22703a608ea24cc37f0931121e24382c6897302241a740df8116037a257c38505d20e7a07ac0f5029d043e0a8810f0161128617783a0892f0e4c07c814e892b0cd44464493870204f2165c2a705d20b2a246c48d0e221afc3378595013a124c385849506de0e1c31c807b046e04f4222888302a20e4c3874495892a12341d28710892b1234177871089271234173871080e701cc16a448d8b2a0e54246849709260b84385838d028d123633786bf0b2a02741c8815108a610e431c84130d32165424b82db05c2125438582a707c606c400782cb006e0e242464497872a1c441b985950e2219bc1c886bf013a05442298439110612ec24b84a10c72124c0a344a188261a6425082370279128603b807b0e160f8c17588ac892f0dbc1cd84970e1a0e2c1c486390e1608dc24cc07b0279124e33786bf0b2a0274388839102a2115c21b84950925125e19a870e892b165416d82e10e160b04153807380e60124169449380ee165435f81cb015d124611081f90475123e0e281990476088c0fcc1f9037d12361e1825c8917004c44f447b88f6153c066855e88f70344067854688ef00a423b447981da07d223bc1a5069911ae1ac839e887f090c169414d81f2053221ec07f02790f7e1ec83df075910c61dd83b9063d10be238848288470dd40ef441386ea0f4a160c2eb05810f4e119807902790f26438878d04de21d21e2c30306720c4a1d8c227038a0ec206fc0df11610ede02482668767070c1d8c19903410ebe1c388888287022c0a1439787f6079a023c04702dd0dde23581e486cb01dc0ce434f81ba05021a6c3bd02c90d2e1ad8250847b08cc11e83fb089e1374168434983320412195c32908ba067a0b1c3bd02c50c760b481be861b0d6c1d3430b85a2136c09f42e785ee12e2172c463110204fa168c3d706fa1072166c2a705890b261c3824e856f0f841ed83ac85630d6c154c2ef074d05b61c1835102d90a6e1dd825c852f11c422a429582ea210a149c44f094d0a3e06e81f284d305a4100425185e20e9a127c2f1074909361c3835b074508fe1c388a6835f0f8c04681ae83bf032c09d40e981d205120d1c1df034508f6116837700fe034409f41ed86a20e0c1d141a7887210fa0a9c03302c104de1db8162823f01f404e81c702a22264087c43708ad0416194845d034103561e0816281870f0c061403180620962069c3c3006e097a062c36d018a0c1a061c03704b9) (ReplayFast.packedGroup 6 0x122e24580190149134e3ab841b0ea912d6105829783b60a5a24fc133026a185a249c09d021d108606584208923056c3f941e783b6079a242c1b303fd0c3e125830e81670b7c0594469819e0f1222cc199045a098a228c2090abd079e11781e70799113e457854e8857005c00880a4840708341014397845e0f344478396883b0f541fc841c8853073422841e583b608240f24421819e19220f3c0d103cd046607c811886ef0ddc2104113822611221fec35508310fb60ce836b06c50e5e068839687c310bc11d43cd845e0dec068813a852f03f41c98203052e053a0f2c23b08d207921e0c3c10dba085437c43c18416083c37341e7911e079a1dec3fd075902061c0823701020b42049c0170016024a190c1f3006607c2006c00d000a0252111c35d0545017602e802903dd088626986f9042617f20fec0fb01ee1a1a0cec2530641059614b81fe80bb07bc082816480931d4c3a281770e8500fe053803f03b2017401f80490a6a0774053819d0e8e0f34035419d814e0f3425a405d807e029c02e81d909b1056622a811388820462082c1ef078207ca024c049014e05640248105033a00fc29a81fd0332029c02e803d03ba0f84111810306be044c3fb83e9044203a2111c199014e14d40fd810306be1fdc08980e907da08861fc841883fb017401f81dd014e19542ea86ad07c20274354805305be043c1c986b2833b029c02e803d007e14d40ee868d0dae178c1f086cf00a606743698159871a05640a3419d80fa0f5c16f824b087602ca082c03f0d421b1c02481050e2e0e340a380a702b30a9c175807282730e4c19c8484815b1164111407983e20ef43de40498092190402e803f0c56190431182350c2e188c0cc81c70c6e1244215847f085101260ce8159007e124c056804900f204e2024c19d02b2017401f81fd009101be175806e82b3017401f8221088a220c2f1865d092e1b6209cc199046607c40f981590192113c09c419d815a00fc36386a1046a0f4c03c81c70332112c230819d02b207c221bc35d079e1062056c0ad007e1904249862b07f2188c0cc80e90c8e0ffc286850b08ca0eb2056c49f086e00fc0fe8049007e07f40ee81c700f2029c1f084b50159012601f81dd014e1a842ea849307c21aa402980ad00f61ab42ea86a900a6029c15382eb05820b4c02480a5000e01943d7874883fb026c04e8677058207f221bc49f07f200fc1108381089212942008436893f00fc02e86c70d4208d41e981c7033201e4225846103420f541fc86a10d8e071c0cc80e90e2e029c17581fa81d308d4074849f0999113e3d3819c83f3114c22b826308ce07e20c6c18d1085020622780808a831d943ac818d0ed514d60e581d10d1903d6181839301e9069e0d3811c8a2f0dec28b452d881e203a26cc6c70f3e027433b429589b220b414a877489b313640c1818f103d148e1bd82290a2f033409d44f783aa072c36344d98eb605dc3b144378bc61b5c31586d9019a0f120cac237093105760c8819502f6213201fc16b02ba1b1c37c816903ba10dc33b809d014e0f843a2803f0f41131611b888a84030adc1004485860603d221bc0a700aa0f84388443584da1e1a0fac7e708361f92012c02500c900fe01f8067000e0292056c2d1086a02b20d8c1b1031605fc3f841b18e8a05cc3a141a588da11120aec1d504560174269823b09061104242843708fe220c0ae81dd014e0f840358091007a069402881b103ea1af436b865d068a0f6e07b811a83eb1e44028816902d61d120d8c7010d9e151c33e41a58bc617fc30180550b8a0b7c04e80b082bb075402e83db02ba029c0b5840d100a20441fa82ed00d6060c3a3415d80ba0f6c103822b0476120421c847f11061024206815d09ee0b44445849900ee03240d881f5034a0fbc07782eb0a820eb21edc05d014e134c1ed84c489a7086c10785f2898b029c0358749096b014402a85fe892316d41088636891f0bac296446587b201c2072c40101ca07da0d6c3e3035911462238498885702740de442984761314114862286fb08a424c405d843a01721b2c2df04960ad20a4c14903dd057e0af83ff03e106f609a888308ca1e8c194415d82ba18aa04bc15f07fe07da02ec0a703ba0f84115805d092606f404d82c1012e0d9434686bd0cba1b4c1be83d70db20a3c07e839307f2053c228841c86cb08ac04e86550d060664266846109b203a41fc828e812f124c053809703fa1a34367862b0da601e41eb82df0f2a1e641f5879683fb027432a86170d060f5c43f41bd814e07741f0805d092608ac0de80dd03fa1af434b866d03320d94229853486cb117c266870503de0e340a4c15906ca05221b0c42908ad02be057842b08c507f62a281fd0a42148c346865d0db203f40a5845309aa0a3c1fc83ff01d20eb436983df01dd07f6249822b01ba0a3c0f783f908020ffc0aa8159096a04d40fe84d306c2115c22a845908ce109c24786a90d661ac407e8393066e22320fec1350456220c23284910a9e07f419444b58a2e1a1425a83ad06f2118407784d907aa10722a2c47f1106151432e867b0db1151624084d508be11fc44180dd092608ac14781ef07f20ffc0aa8159096a0d860a8854f06c2151420e83ad07aa03ba25ac5170caa0eb40cc889301dd06f602e8493014e06f435e86970c6e21fc1c084b507aa))) (q (ReplayFast.packedGroup 6 0x10ac29d8107064a14ba00bc41f002e14f415981c10a4208ac01f852b042a08ec23f88830a2a153c2a14325813a03f43ce4017847e005a162c24706d90ace27182c5047e0aca162c0170567107c2724033806e00cc19241ef86ba04c20f2c22503c905c60e0817081ff0e2407f408786fe021a0e8c27d0869047e1c8811e811b075c046407187ba01c20d6c1c90a6506a611a84cc8323039401b84d6830f005c290408d811a06b20bdc15502f30b4403b81a880c705e400580110382018c0b8417982ae002c008815502f206140c880630eb105c60ab815502f605c40c387648363114426d4175839a0292076c1d503a2146a052c117013a0d82032c0650a01005e075801706b605d200bc011002e03b405284a081db03b4075417583de002c00d815506a2105423c40ed8696024e005801b02aa07b412880ed081e101c0fb4065812601941628301036213e4273839f070605d20d8c4f909ce0d440bac50702721422032c09302ea024c0d884e70016004420b83cf0a06019402b875105520d1c28541b182ae002c008815505660f3c03281b08567002c008806309d1024e1d4800b09fe0dac20f850b06b603ac1a5821d095e13ec282825f012613ac274815700160044107816900ce1e6c42382fd0566212a275c155080a07c21b5c15501ca03ac162c41f0a1506de39980ba83670e4415c4145838a08ea08bc3910ae503fe17a82c481e3045c0d940eb8562002c00d80eb070e03c2075c2b10752002c00d80eb03da100c27580ff09fa14a406681b681ff03fc06780cb0a0d03fe008801b0f760fec07f853106d6144a078c1ed01e20512275c2b109d613ca0bac00b0022018c0ab815500931a24024880b02ea1ffa0d9c1b309dd0e5e17e869885ab076c1cb4153839a054a0f3c38306a20e7a0dbc4eb0036002c07581b709fa13e41bc83fb05aa14220dbc1570022006c0f385270a1e08a429184450872220c240852501fe03dc2bf87ab029608ec0db851c83cf0fec1d483090806004400d80ff0f5a13b407b81e70a2113b62978217043e1f02275c4ed09ce13c41fd81e709dd06ce0f781b309da1d0c00d801101fe143c07b87c8836713ac0d987430036055c00880ff09f213ec07b81690fb913ae0d980cb0036002c0f780eb0e861eca274c15702aa05fa0d9c4f109ce08bc09981db0e86006c0ab801101fe13a427584f501fa136c0a9845304c606cc3ee457f8afe083410484f08e87082c0f7857f842613b20f7c00b003605540f881ef080203b22a2c54502ae05542b8c7f5100e05c4406454582ae05542b888048407076c101429784120a5a0f3c20903cd0f1626b84b301c90be61bc842485ab0f1416a849685270dec0688292827303e409c42d5894a1152156c38505f20e920c0c39103020e6a100c2ad05a9004e0098200877b004c1de42b780260ada06bc01301ad0f7e00983de81c7004c07143ad80260eb200ec013003912fe05a8146861700ac12c40bb88b21202012c0bb0049021e11b807f0615020e00980870105042e3e4874902161eca21fc193087d12de00488a8887f1c6c38e83390bf9022604481a8831b0bfc34c4189896e06340c2818902e221320c6c43f02e60632139c27305161dfa23ec7fb0a8a15fa0bdc821104e05ec3ae443f907605dc42d4001816e000216cc55f092d091607e80f4848709e43c041a78a2e03340d3401988fa12fa009c2430026091400c82d9014a0bcc21f4159819e0562073c0e70735135e200835709ad0c4e0ad81cf104d0a4e1e6829306250dae07b87a882870e340a141b183620daa364c403083110d614284348d7f032426246b18892129418846a98f1e1d7c0c48772899f1f341cc87ca864f0e2426783268d1301240c781830fe1054e11281db0476054c23f4113819a044c28b415981ee0ae41068158898f0a9c263464d84960c421b5c7f5100e05d43a4431f86d60da418f464791220e6a0a7c4c5115e053a265c1df115e125a211c22f084507a611984ca82fb07a40be46038f0609f43c740ab83e202ac0f740e5843a03922bfc77102ea20fa2b9c09d02a10c8e1b583690645025606e8130802b005400480948a8b05c40c3876685430d741504541850a21ba1a1c093035105760ae857283d712cc12b8241077e07da0c9c1930bf20cf438c419386860cd42fd417d905621040ba877282bb05740f5817d03261d920f5c15d0ed605e43be41e983d21da40b8875e83d3061c0bd8822800f07a40f54005800e0014052450d85c21c2a1ddc3bb03aa072c35f43bb8b2a07242bf41978776095a0c5c50d0a890606073814e82ff05fc0c0818b02ee063c2a0418182fe065c0c0854083171d740c1882082ff05fc301817303161502301c84d02ea1df20bfc833104a05fc3b045ff8bfe180c0bb818f0ed1180e3af8183104517fe41c878f02ea214a2b9c5731076210c0cb87628ae715cc3ba81810ed915ce0c1817f10b515c60b987f289b3071c362446d89b211b20f5c4b303d60c92236c46d0d1207442be44d983aa13622a2c6570386193a29ac2e305c21b22286c1c9039e193226cc1c9039e15c2245c1cd03a6171a236c1cb038615ca0ffc3cd037722bc26d4153826a054a007c02f001d054e441846d0652052c0dd81fe828300bc0a9814083fb07f43fc442b8856122c1d641fd83fa1ff206dc0db0281) (q (ReplayFast.packedGroup 6 0x1bdc1c880ca834b12ec25e88830872125c0d241b785c2191a0dac3fb08d1026607d8098836310041fe41ad85e6035208dc4db0d25046636d84230c6102f619e811880b7028c02d405180a2084c08d405b80b602f2065c0f70195068e11a83d7076a01fc222844b01020ca423081a28357070c248417985ba05e2076c2dd05c215d2005c21301d90026004800a82a708240a941a986ea0e6a065c0cb029d069630781df0cbd06761eb8235076a01fc22584610765064e2e383b50b55061e1188812830b044439b40e78722039c08b417b851a0a043c04179868e06020b8c6f50de6092c378415d80ca0fca0abc3ff079610620a4c20905a9043e23d85630aae032c2c3401d85560072075c3c903a2090c43540b385c6143200cc3710682092c1cd8019056901c61828070814b01941f84083800a03940ea80e502f2001604182b10009020e041822b014a0394343803f0dde1b6404e8709041208ec0d6847e814b107c041c0e50d8a1c7433a811708a6117c21c813501060014052869f046a066420982630c7e0e3437b81db0dca037410e8148814b020c17580d4811322bc209408381ca1c74362871505c219d41c8809d023e043c34f80d505da01543874005814a0394002808301120b9c30040898456170c2f885e1039a027406c85d302aa06640de845c80f701ec075408381060b9c0524083814a001406c80e5114a020c36886ab0d0207340cc809d01121c0a041c1ed01061a2c36686d503a60f5c03e82df049610ec0594083810607341158211047611fc240888308be05542a38652810719ac34a86ff013a0b7c041414b85fa11aa002c0050bf504be18a84c6800b0014052812f01ca18fc0ca8445110619d4362809d029603dc37b4155838e06640d440b380a602ca097c2e70e2903ae43e82d0800b02940758387095e0d64153836d054e0bdc257800500e60c5444a40eb814a039438a82ef03da0aa438c83590e1e014c16f824b01d601ac3c0409384a60d5404940f183b609a2052c0e5014a1c7436c8607007e1bbc10b822b0d0e02740e6823b08fe220c0fe814a814b05c4072815507220dcc20f86c5022e220c25d80a5046e08c431f86e5012200f438a819302b9029620f86c5022e220c25d815707220dcc0bd80f1025e024438a82e1014a0e6c03b81930716051a078c11708a610e41c884230932145c09d86e50e2a1c64064840109a203c4171870e82f7107c0bcc1cb0d890556072841f0d3e1b140aa8199022e027422b8467037e05a437b4171883e19d20aec2e10735055e20f85fa82ab074c26c412f883e18fa078c09d00a2072c08740e581ca03640ec80e50b0203c406c8578823b114c22a826308e21212078c5990b2203c42c4820903b608940e281b7047503c62cc85910b0203c410e816b02d2083c0e4883a81e315642cc85810b2215b40e480f081e70f5c19240f1821203dc08187c681cb169420f8598812f087404b40db879e099a06cc2ef01ab019400983cb07dd023e0b080d5006501c606c819c8017002c06d4037843a135c0728401078610dc00b83c500e200da042c17f02ba075c01b4011810a023c00840ed82d20812002c2a705d20e141608073000a2254243825c81d7090401884c081c70bbc1d0839f076e228a06bc229042e111c0ef40b586f603343588522815f0e1c1d2409f80a2086408e409983be06941014093879e0bd4151408d82e6061441f4089845608440de84de810701f40cc81c7015e06a2037c3b907a2005a005c00b0105004e005801280cf002c1de406580160ada031c00b01ad009e00583de803b002c071401780160eb2008c01d00170044032806700c6005c0ab81550312009c0b883cf0015018e008806500ce0d2c037801702aa138c076806301d60ebc0d583e3068501be00b815702aa08e42b840678022019c0e4806e80cf005c0ab815500ca062400883cf0a6e14f428f81cb09c6070c28d808d0a720b74297816903560f9c40440658022005c0aa806503aa073c0e4851909c2022420f818680cb004400b81550a3e072c0e184e30a360224032806702120d2c04f852f03b614f411b8133002e147c0aa81c30a3614441c88093088a05e2049c883065206d40a84067802e00440e584e302aa070c28d808900ca13c4033853d02f614bc222888303661442033c0170396138c0aa81c30a36022404980ea8023004400b8544804f0acc05a852e8023026400b8157002205542068295092a009a005c00b002201a41a58066816b084c278409982aa055c00b889b002e1ec405a840d02aa005c413840503ee20bc0f08098816b1034202815503ee02d40f1809981d6026205ac01702ae21140b9885c813f13c410e85268133149c20f852a80df107c290401b844a06c200bc06f002e0bcc0eb809907560ea41f282bf05860a9c008801b05820b4c04f830704cd01be04c80170752002c17980f10a7e097416080b500dd03c600b82f301320ea4005853f04b5026600b82f303ae02641d4800b0022006c1f78107080a102c20683cf0f7a099c45182d705a602dc05a831f025e051c07980f08133005c179801703ae005c04c80b906c1026600b83ab07520d8405b809907c90d860ab815507d20122192c07f07620ed204cc8b501310c1e1b183068567083c10d84ee802f0acc1d583a90022006c00b85110a3e) (ReplayFast.packedGroup 6 0xdcc0c082db01a901ce016849708a610e409c863d0d3a104c0ce85968043009c24b8455088200b401080c9017a04e410986f4804f00b4081811900e619cc20087d50836009c3e84073823201cc30784c9037a1112039c11906e60cf41c781bf073601cc255843c80e70b6c016838d0606198c08c810306e60cf41c784a300e6022c0a180c90622092416382a502d210940b5872e80e70b6c0a3872d05f20a9403941bf897606f6254843c812b16ec26d85ea8103009c1f9405b837a107c33a871500b608741c88083006e1c6404a863f010206b434f408180fe0f5c040801907f210dc3874095843a020c25c834f0d3e01dc1eb8019012a1c3a02dc05b0bf506f6041819d85f60a9c16080a305a6036c0ce41b38332070c18e419d804e0fba0b7c2e301cd04be0b7812f083e195c01b86c30d8a067432b833501e9067607e86b8824f0f3c093401985ba0062097c12f02df107c35a412f825e107c2ec412f883e195c0b786b907220dcc07b81b308a610e40de8625046e053c264813d01921b0c03b840109a2040c0ce87cd03020b6c0978326837b195c01e86c302721b120d1c891082505be2ec816f0d81067e19a833b0e19067619e83470d99066e24e839a803f076c22c801e81af0e0406b416585fe088a093c2ff054102e60b1813707e102de07e81650cf5003e0ed816909b603f40b24001816e000433080270782003c35b86dd02d2075c34880b705f60fbc09383cf0dde1ba40b580fd109e212c3ee841b03360d9c428879b1092104405c827504e21da2007c6b70dba05a405b82fb03ae009c007812702d6208204cc3d9002d00061e080990002106c36381d70d420664116815b0cee04d40ce83768003026420d81d707aa0704000868d02b6079435e4001833e06640ad81d7045602dc17d800f000219b40ed8377024e1cd2000c0b705f6075c00787fb033208ac09a837703b6049c1f78001106a0f3c3ae84110e020a2441840998782075c0e0823101321a84363867702b6066409a832b033b076c37c4099833a075c0e08099033f195434b801b0d65026611881c102b606640cf845f090202620cec65d0d7a070400d86d882cf05ec0b3417f8402005a0bdc17f02f606c20bfc27b050e0a243c241678c061e2a05bc167016e03be1e580ee82cf0bcc05b83ee825719540ad8660824f10341f740b783ae049c0b580b70212087a05bc00507d602dc1f481630091049e0eb83e902c6049c110816b020607f43ee87d902ee1fa2093c3eb024e04ac1ab8131016f018402c80b7098504ae0b5812b0772100a095c16307d20fac20c817f016e22cc16b412787d2049c1ab841906360c5c037836c824f058c0b5812708320ee43644127824e05fa02ec05d0255003e0b3800e800300ec00041938672044a04ac06106ba02520aac06103dd03be077801682a706640d1414b83aa200a06cc20f042a179203ec3fb052500160a980d902a6064c00285f70b9e17742aa85bf038a089c0cc8135013a01f423f80990bde07e42a7860080fb06f42f7400580fa17642a6848b0b72175c15481ed0666001412285de80fb01f42e58553046a06640e3815508ba16ec04e81bd0bd501f603e81df029501f61c3807d0297152c0e685c90b6e0aa40f68333000a09142e8407d87ae07140a5819d00fa055422e84631106126c0f680050a9e16f41b285c0833b15242a881bf09b6020a0c9c153032617dc2e785dd0b7e17bc0ce84db0c0106760df85ee83270b240ce81930b72175c222888309b617820cec2c903e2172c0ce85ae83e30b240ef85b70b92174c11581e1839220dc26d41df87ae0c942d385ad037e136c2d941538bfa178c0ef85d502a617a401f81e082a7077c2ea815303c306b42ad41538be617140fe815283bf17142f986070397136c0dfc88308fe083c04c40bb8412076c05d8098836321c443b82830f19069610781c9047500b60b781a5067a0e3c0dc81b102f2125c22a8883084e12ec1b9839b05b6035401641b982de06e420f863a801708440e483e1001506e6081837502de06940d8833d02f2132c0db849708a606e421c841f09921c4a0dcc40108a610e40dc84c5019207ca0dcc40f0f9906de20f86e08363107c33841a5883e1c520bcc0fb01f2199a028c44100a105be20f805a828b085c03ac225047500b6198826101960b4c16b88a300ea00b204cc2270289016e02d8083067a0e5404c8179007a040c08c816f0f9a159c1af82e105da1f2a0bcc083067a040c08c87cd02f2197c331820d081e1f220bcc33d06e205e40c080f5091a0b841aa85968133016c041833d071e0dc404c816f0c1e159c0db819482df016c0418119067a040c3e68371081e102c0bc818101ea123417081b10b2d0266081809880b7016c0b7833d071e04640658261066212c422d8475092e198c005865682df1bdc33a80f703661154238800b0d89032e17982d710f2228c00b83cb097e0fd202dc1030196016c19e81190f9a0bcc06a840f080e102c0f88321069a0fba02dc3710c7e19d437b839101ee0ae40bc84530e1e10e417f83b50d3e075c02d87c70d8a05bc3e981b90f89032e08180ca823303ec07c86628197032c04cc33d071e0dc40d2839b05ba0464307865f0132198a08cc33d01f2125c09c87cd08a6115421c84710232080c37183550dbd032e31f86750dca)))) (q (q (ReplayFast.packedGroup 6 0x1b9c11583c1002d007611f887b0012008432e801d0ade073434283fb004e19540cc80e900c61a0a013c00900421a141bc83fb0cba0244341866d00120c0c06a804705da11bc33e84a3004d008643d824d003a008400482970d79008600e80210462085400b4027866e0c3a010c009003a09342d1858300120c0c1c981350b2603f41048489003e11cc2bd84ad01aa0cbc17683370b3d007611f801c80270024009401d801219dc2cd80090d8e027405b86f8802f07342af854e8027056c34b4011843a057c0094009883e00440048567002e0b6c170805f0ce1005e00880270cbe008410e8009002e003606e828f020a101c009800d0259005e00880270cbe016c01080370ce60cd41c783730012159c307839b046e007425e864f0872126426286710192119404b80168023004402e8021043a009c097811708a613540248373005a0b6c20f80d505c20b6c00480b30d3610dc11a841d03f500b6008800900ba008401b8373004e04bc04180e70072107c016819e809301c416d80d500e20b6c004804880e3009c097801100ba008410e846506e6039c1998157002d00e6013812f083e017408b845708ce027400480110042020c01b837301ce0cd404581b30de90046004808300ba009c03882e1007200440974039804e06da008c05d00e20b8c1cc82db083e03540138011007101c6013812f083e01740388073022e220c25d802706e601dc01686de80e7107c01386e1023e1a3a038c05d004e04bc039841f004e0dcc03886e280e70174013807d025e045c44184bb07c60e24039848f02e901ce013837300ee01cc36f407d804e04bc02e802706e6039c19a807d083e1b8a03ec05d022e220c25d837300ee107c008c05d004e1a3c36f8089002218b202ec00900fa0084041803701020cd402e80f48103002420f859680bb03f402e407d804e002420f858480eb10b40a24071866a039a032c20900e900761c7806480230f3c17a809304a60d54038829d008a00441b1801d07d901de1c782e306760e6a032c33500c9019e09a80ac804f009c004806385d6017e06a804983b20202023c20b01e100b617680d4804f002404180270676002401683cf05da125406a81d8805b002420f848c804f002404181dd004e00b416d804701aa076434c80b90a6a03b404c857c808f0b6c0ee800901aa076434c83f5017203b42058094805b0e3c0238373005a0e6c25d888309b6018a023c0490416011a013c009004e0b6c06a840d03b20fd2013c02700be10340524049809201741b980e680bf00240418027040e070406a82ed00be0dcc016818101fa018e20f86b880bf0e3c023804900ba124c073805506e21bea02ec009083e1632024c41f0cc5011e1c780f106e6066c239402d883e195a013c00903b211b42964009804e002402d841f0dc9009e20f80090dee06b433a86c50d3e04d411881c302b606640ed820b0656106c1bb400f8416003a011c1c302d2207a00ac4db01fa04d4112801b0412076c08e4009802a008c004841f033a03fc2d785d90042179c2fb813502a606b42e54023833a002400a80ff00ed0066181807c802b06740d68015006e0d5c1798003014602840238063011e006413380db00c2012200cc87905a6019c1914015835a107c011800900320bfc1e7806106ba049c151804d01a6005410e815700be097a00ac5ff066a005431e80270dc500660cf8373005a006437982450e2500661c7805d01fa1a4c37a86f100fe0f5c00c405d833e060407a82dd0e1900e636d82450dc5009e0ee8027088a220c26d8039047a1bd2016c63d048a18c2011c1ad00ba03240048373004606440c3802d083e183c33886570cc6193c099807f03b60664226813e80470024011802d043a107c1b9860f0ce219cc327807f046e021c19a8303027e0fe42248437094a1934337405d801202f4004821d006e055420f8373071e183c33886730c9e19bc099807f06060f5c16e80a9054a0bcc169836700b902f60c3802d0316107c30786710cae198c327813300fe076c1eb8348805b107c32f4023883e183c3388673047a193a004c19d083e00240168077026a00842ec85e7035a17ac2e580fd0f6e007a004c2f3035a032c02680091156099c051817f116a0f2c44481410091002643d82f300c209941e780bd0012008c1f740b782d2076c10580b682370ccc0bd410d86f206d2016c1090059041e09786b681ff04240dc40ed81da15dc17186a281c3018405ec3cf02c902b60ed80ad09b5000e45a800306ae05fc1e5843107dd026610a8312804f009c34e83cd0d1d009e1da80270e26034437040958386056c415405f81c2017c09840898112153a045c69d066a1a7a01cc11b0d3d005638a83350e2500361a78039002a0034083402183ba008203bc41f0b7501ce15380fe80cb068c0d4403d821a0612013c23306ea04ea010c41f0042016c2dd8027020617ac04a840101fa114c01e87d5083601943e8403d887210041b985cb046a00f42d7813b027a0f4c1da80c900ee154c2fb82fb0115009e2fc8395087e16ec12285ea8043016c097841f004e008419e80f9005a0dcc0c082db092e114c21c838f080201cc0a782d1019201dc045c32704aa100408187d5083602643e84073807a0dcc0c082db0206133c1aa863902de06742b04021804e0084039833d01f2) (q (ReplayFast.packedGroup 6 0x207c0f18409108900b6016815b020e03a402480ac805b20ac206882d028e099c41440238282024c033802d0045003e10e80a70296019c0dd80a901ce003c04141bb8282052e1038011003a052c0418155045203b400b8156829700741158011029611fc24088830872020c26d8105093206d603180fe807f0a0c01f4193850a00fa02ac055007d060616f803e82ff09fc01f417984fa00fa0bbc289007d059e19f803e82cb0cdc01f414f84f200fa0a3c277007d050e137803e827f09b401f413b851600fa031c19d00c504e6053801c824f0e1c0a3411784f600fa085c0ed0172028a075c13f036903961bc8381010d038e0e781c902f502161a2803e809b01841e780e1024e013404240d580420042034c351073a0312029c053007d01060208068807300e4151803e81a3016445040c982ee1f0a04cc10303461f8a045c02101d2008405c80a880af015c01f408181a206d406d407d853e03ac01f4051849600fa008c07d00220034072404782d61f7420787de807f00fc3878099055e00fc064805101160204023859505e2079c0a7834b0be9026601f870b007e0b9c0644051847e032401fc0d5007e0204028808b0452045c04c80050422038c1a880830216167436584290e3d038e071803e8133026401f411785ce00fa028c03f05ce00fc12680510009035601f81ed01aa00fc040834b0592022c1158117023f067400241178422016c39082d90cf1045610d805a81ab00fc1a581150592079c045822b010203542ed86cb02161b3206ac03f01020b24115808b022a079c1a581c501aa1734352810b0d4d0456178803e821b087c3a4405f85ce001201fc081023e08ac01f888308fe069402f410b81f608440c94051870e01441d140478e16011c337403d821600f408a40dd84261b6a068c21b043202a2061c009014202dc06881348013002409d80888173065405c8217044a029c08640b98042041c05c822b014e005c04140b9804208440a94051870e093c04183c7066608ac040821100a20eec16c40518456020410885690cb2073411d80510905022e045863881570b3406180aa8117020411586110116189c04c85b10c8608440e482d881330d6c07140818de2026437d8665028602042f681ed0dfe04e437e409985ce050a040c143049a050c040834b0b1d020635d863306fa1114441854f0dfd00fe26d81168023018c0b2807d010205fc0b3801101e60262008c011007e02e203ec17f01ba01f40728497110611fc02e816682c308ac11a8092821b0b6404140cf819e02a41148088819f0894117808e8027004c0a940bf81ce02a404781ff025d027e09780db021a129c221809e805f06ec0bc8702805305840178029017d01a625b8068813f033c19c809e827f084410b81528277033405940bb84520df409d80bb01a204fa078c19502ce07240bf40b982ce02e40bf8181044a069421780f0836b085405b414f8e1a18e433780cd0e1e18e41c9814e81b303643db85e681d706d407581d104e506ee0bc80f70d0106e610d82130de506de0b480ec836b03ac0da827f04d61e220dac78504ea21b2098c3690749013e1c9854f0926114c02784390d7e04c20a7c0f9029d0246304861d036a16a4048822b069618642ae861b0c42083c00b41b58122182431081ed0272187a0d0c23305ca068208ac10b0e7204543d441778206068c3e781770f8906ce0338169028106c6167836c83530bcc1f94149827a0524074400980121082000c009000100160048004834700240fe419f80120f020cdc0090441065600484f6831700243844187801217120c2c0090ba90606004859282ff00242c1417b80121a320bac0090cb905be00485e282cf00242cd4165801216820afc0090e55055e00486bc82ab002431b415380121b720a2c0090e09050e00487008283002437c413f80121c9a09ec0090d0904d6004860482670024383412f80121c6a096c0090dad04ae00486b2823f0024391411d8012192a08dc0090e51045e004867c820b002430b40ff80121a0a076c0090cd903a6004866081cf002433b40dd801215ba06dc0090bf9034e00487168193002438840bd80121a4205dc0090dd502e6004858a816f00242f440b380121bb2056c0090ddd02a600486e6814b002430340a3801217ca050c0090b690266004857a812f002434b409580121952049c0090d4102460048622811f0024320408b80121912044c0090c5d021e0048648810300242b2407d8012156a03bc0090da501ce004862a80e3002436c406780121b1a02fc0090d9d017611581c9043608ea02dc229088e148a024c16901fa1f6a023c1bb032900fe004859b0b2608242c5401f8012007c33b86e70c8208bc38e86c7035a1a840cc80670df1007e004834b003e1bbc33081ad0d221b740e58106803f00241a5849f007e192c30b8009035a188c31b862b0412007a01fc0090696000401f81ad05e6067434c83f507e6000c1e583e5076e21e201fc009069600fc023872b0d0a1c1c00480150dad011e004823d035a1acc32a81ff0d2d00fe004834b093e06b40ce86ad0e0a02ec369401f81fa007a01cc167023600e40d8827f10e500e61458540805b0024350815b0dcd009e004812a803b020c006c24d0012007400681070b060086004803e801b0074010821d00190086004858b0cc2) (ReplayFast.packedGroup 6 0xe010819f014e000c02f801d00b5000e0538083000e08ac010819f047611fc44180150006136c240843906fa06d2001c0a7010603b4085800d0726054404d8002802f0c0c19c80b4801b0bbc02482f300220084176800d05b6014c0118065019e006402a801106ae020c00d804f040e005a00dc1070036055a011c2f3002204e4011809d0071008e179801102720bb4179801105b60bac011800480a70bcc00882ed05b601640338139013a036c011c053016210cc441802280b30bcc032801105b6019c04e807b05d6034a01cc03902dd012617980f0807302e40334023829a020a00cc05f01ae022a00ac0090106005400e80110072035402f8019038201240a482370726006c01181068093054c09980ed02ae113c1e6403981aa016200ac01903820024041801101aa005401c40198e6200360048011032a002406a80490106003400a801d00be039402e806d00360064099406d80120354041801100e2114c21c806301750176005801901d1005600480d50106004400a80b9001603a41bc83fb08d201d4253400d8092002404180a9025e039c0a08393017e00340ac80da80930024041801102ca002c0ca813301aa02cc00d812e801300240d68001009206a4206840500f10026004805d0002063417980cb01a2099a02ec08100b7040c0d1821f0f91002600f80150346040c004404980020bcc1fa400980da00243d44039813e02a2009c7630fe60a540b9840d0ed9000600082f103ce0004164809100ee004c03f833300020d6401c80490c52086c02b805d090611041ed86348093024403b821b00b500e603f800106b20244115801300ee1854024803880b7024400981c103ae08ac03b823b090210e402d852303d202143924091802618fc03f801303ae1a7c38c8077046619d419986f701ee084c089405b8d5e016c048408f8e9605e43a940898f6a1ee409d8736810f0224043817f02f21df2044c8650ef2064c43440878eee04ec43340478fde05fc3f64013802601dc00081c1011207b404380390672045404381090c16086c081860d01f6011a043c22b010d004e0008251010a0ccc047801300ee075c00082c901f2125c229843901ea18f434e83b50e25023e0b6800081130b24000401383ae193c32b819900020c04164860f0002075c327807703820e94156836f070619c401c83d70025021e10d82d880ef01dc042c2e7000101fe00082f1074e000203bc005000201dc18640498436012203bc2f1000101ce0cb8073112e0fba039c257077e065c039830b09a501ce08480c300a60bc4087403f807e2184431817f0ee501be07180670386024a02fc06500be06b4048406582aa004401080cf0112023c104811d00e6005c082405f82aa0414047811d00be0a5c044405f820a0474047822700be028410881cf05b1017e01b8087020a047407e839300be0044000818d00ca12c422d84da80cb0c0c0b2832e80bf023c0e980210112019423f8883023a136c082405580be00560c380a5002a06140b7811f002208d406d80d501d6005a00ac005014a061c0b780db0146005405b81af01a9001e00381c1072e0652003c007030201da003c08500de001c02a800500fe0754389863b046e012203bc06f00ee025402a800500a61d3a042c085012a02ba003c06f014e001c04b80d5043d001e03b806f00aa0014029807f021a0d4403b806f00aa0014029807f014e001c3bd81670105001e1a88055014e001c041806f00aa0014029807702ce070420686a8812f01bc02a800500a601fc03b8748812b0bbc042c06f00aa0014029807f00ee029c042405580fe01dc03780a705ce0154042c0d5021901fe042806f00fe065410380a7012a0d4417b838508da0f8c0554095810a12bc0ca408580de01dc042800500a6029c04181670ea10216037819500fe081c1a881eb000a06e40c08053047201dc109817105de1e0203fc1d501b21edc06e4077814e01ac037c19505de065403783a680e303a426d8152809b01343a58753027e1d32037c35b0329016605f8140809b013440c8143103901360a78193102d00fe01f8177022e1dba01fc771007e217a009c07f002501260428057034d002e01c856b009204e42e086730456196c334800b01f6020a024c04d0cfe19cc11580390ad60754309837d08720124240823a809b0b9c09e4049841e19a201cc0490ca200e43394049827a0c040eb815c807304f432d82c90c2603cc0ce867e800300040eb81610092064401c812f027a04b409981e102bd00e602481d702c2016402680e1033a01c41eb805100720fac40d403983ae0004024821d009a038403b83ef00f201bc20382d3115600e203bc3e901dd01360ce81d7000201240c8821d009a07aa038c0d3028a01dc07f81e102350166049817b012e04ac0f08094809301240cd81d702c207040388059026901c608181a3000210043ea841b0fa20fa408181a30f9e05ac06487c508ee060c39c4059825e04f416c815e809307040eb81610612066c0ce81a302060014024814100ce10fc023c169008d01260d1819b005a002c076803b85b2062a016c17505b201c2011c0fd09ba0692009c0cd0341003e0078011035a003c008805900c204840948125043a010c01d80010046038c01680130fae20ac0c5832d115620a2016c0e3005a02f40bd81690f7e))) (q (ReplayFast.packedGroup 4 0xcc00f8013096e096414d8010806300cc00f8031048e0af2019c03302460102019c36700f900960128047032604ec3f540298032030418c82bb0189008600c804b004206c4084802880430064167801d06da00140108246805b0024035401780a2005a012c73f0e7a05e43a04001804a0002014c0c7020100060938000804f01a4000402382620002010c3530001007e1a88000803b0ba4000401b874e000200cc39d000100561c2800080270d6c000401185960002007c35900010036177800080130bc40004007874a0002001c0af0003000400181ad00210006003806f000600440008009006e10040d18103033601540b087e103ea00343f9800f0e76010c3ed81b3005a06dc0b4803a801f000c008800100ae063c1e78098801b0bcc000834d0066105c1fa400780de000c00882f30002001c0408055002a08ac0168013000608ac00880010fe6009c16c800e800f000c00882f3001201bc000801f06ae037c014818d02d60034003401580060044179800100ce024c05481ab0027058c09b83f6801f04ac0d580ac801b000c0088061001e0bcc000800d08160622006c7f303120a640068013022e21640b988408027023442b400d90aa05cc41e4007807e12cc009847d02ee05f2001c00301ce000c0a08003014e008405484b50105) (q (ReplayFast.packedGroup 3 0x103c0318003001e004c0028015002200740008019081622cc0438111011e1d3a000c011003a0054009800f003e001c01080050012020c07d80f9008a0004005802f0232005c3064021800e004400a801300460012008c00f002a00841488010803b102c00a8013000a000c007801d004a008e01e82cf004d007645980158006003c00a801d0816013200ec013001e00b200ac02305a5000e0078013003e000c0148015003a0014185803c802b006425b825905760b12001c003001e007c0158015112d00ae009800f003e00cc015803500c600c2019c00f003e018c12c4015802a001a018c00503d601cc04440118062) (ReplayFast.packedGroup 0 0xd0036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14193 : (runProg 6 (evenMask 217) (s14193,get4 s14193 0) p14193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3030 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have good : Claims4 f s14193 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7406 u16 16) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1382 u31 31) u59 59),(R u124 Z2988 124),(R Z5023 u107 107)⟩,⟨Z269,Z1832,Z3615,(R (R Z5279 u79 79) u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R u120 Z2076 120),(R Z4146 u96 96),(R Z5667 u91 91)⟩,⟨(R u20 Z998 20),(R u62 (R u45 Z2339 45) 62),(R (R Z4820 u87 87) u107 107),Z6840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7490,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1477 29),Z3317,(R Z5096 u107 107)⟩,⟨(R u103 Z330 103),Z1869,Z3691,(R Z5459 u96 96)⟩,⟨Z599,Z2184,(R Z4402 u87 87),(R Z5768 u107 107)⟩,⟨Z1119,(R (R Z2483 u80 80) u111 111),Z4871,(R (R Z7069 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7571,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3434,(R Z5143 u96 96)⟩,⟨Z406,Z1968,Z3762,(R (R Z5533 u87 87) u96 96)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z2253,Z4604,Z6773⟩,⟨Z1201,(R u113 Z2557 113),(R Z4930 u79 79),Z7245⟩⟩,⟨⟨⟨Z185,Z7645,Z185,Z185⟩,Z1765,Z3531,(R Z5242 u79 79)⟩,⟨Z499,Z2045,(R Z3994 u87 87),(R Z5599 u96 96)⟩,⟨(R Z930 u84 84),(R u45 Z2297 45),(R Z4757 u96 96),Z6800⟩,⟨Z1323,(R u120 Z2773 120),(R (R Z4973 u87 87) u107 107),Z7332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7415 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1414,(R u124 (R u123 Z3082 123) 124),(R Z5058 u79 79)⟩,⟨Z287,Z1836,Z3620,(R (R Z5420 u87 87) u96 96)⟩,⟨Z565,Z2136,(R Z4166 u107 107),(R (R Z5693 u91 91) u107 107)⟩,⟨(R u20 Z1002 20),(R u109 Z2360 109),(R Z4832 u107 107),Z6850⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7503,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1503 29),Z3335,(R (R Z5109 u87 87) u107 107)⟩,⟨Z357,(R u109 Z1905 109),Z3716,Z5468⟩,⟨Z611,Z2188,Z4442,(R Z5802 u107 107)⟩,⟨(R (R Z1142 u85 85) u94 94),(R u113 Z2510 113),Z4906,(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7579,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1712,Z3454,Z5173⟩,⟨Z459,Z1973,Z3830,(R Z5542 u87 87)⟩,⟨(R (R Z722 u77 77) u94 94),(R Z2263 u60 60),(R Z4734 u79 79),(R (R Z6782 u16 16) u80 80)⟩,⟨(R u20 Z1206 20),(R (R Z2649 u56 56) u60 60),(R Z4954 u91 91),(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7706,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1818,Z3564,(R (R Z5251 u79 79) u91 91)⟩,⟨Z504,(R u103 Z2058 103),(R Z4054 u79 79),Z5612⟩,⟨(R u20 Z941 20),(R u109 Z2315 109),(R Z4774 u79 79),Z6811⟩,⟨Z1347,(R u120 Z2879 120),Z4986,Z7347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7428 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1419,(R u124 Z3092 124),(R Z5063 u79 79)⟩,⟨Z293,Z1852,Z3637,Z5438⟩,⟨Z573,Z2158,(R (R Z4210 u79 79) u96 96),(R Z5712 u96 96)⟩,⟨(R u20 Z1006 20),(R u45 Z2386 45),(R (R Z4843 u91 91) u107 107),(R (R Z6932 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7515,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u62 (R u29 Z1507 29) 62),Z3385,(R (R Z5127 u91 91) u96 96)⟩,⟨(R Z378 u16 16),Z1936,Z3724,Z5489⟩,⟨(R Z617 u80 80),(R Z2214 u59 59),(R Z4486 u91 91),(R (R Z6293 u16 16) u80 80)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u49 Z2525 49),Z4911,(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z7585,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1736,Z3460,(R Z5215 u79 79)⟩,⟨Z478,(R u103 Z2016 103),Z3868,(R (R Z5553 u87 87) u107 107)⟩,⟨(R (R Z748 u16 16) u31 31),(R u124 Z2280 124),(R Z4739 u91 91),(R (R Z6786 u16 16) u80 80)⟩,⟨(R u20 Z1213 20),(R u113 Z2713 113),Z4959,(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z7742,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1823,Z3575,(R (R Z5259 u79 79) u96 96)⟩,⟨Z509,(R u103 Z2065 103),(R Z4078 u96 96),(R (R Z5653 u91 91) u96 96)⟩,⟨(R u20 Z990 20),(R u45 Z2331 45),(R Z4799 u87 87),Z6821⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R u120 (R Z2888 u119 119) 120) u128 128),(R (R Z4996 u91 91) u107 107),(R (R Z7398 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7447 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u20 Z1427 20),(R (R u124 Z3104 124) u128 128),(R Z5088 u87 87)⟩,⟨Z299,Z1860,Z3647,(R Z5454 u96 96)⟩,⟨(R Z588 u16 16),Z2177,(R Z4314 u87 87),(R (R Z5732 u96 96) u107 107)⟩,⟨(R u29 Z1044 29),(R u64 Z2452 64),(R (R Z4853 u96 96) u107 107),(R (R Z6941 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7546,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u64 Z1624 64),Z3397,(R Z5138 u96 96)⟩,⟨Z391,Z1950,Z3738,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩,⟨(R Z692 u16 16),Z2246,(R Z4518 u96 96),(R (R Z6764 u16 16) u80 80)⟩,⟨Z1155,(R u113 Z2553 113),(R (R Z4923 u79 79) u87 87),(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨⟨Z172,Z7636,Z172,Z172⟩,Z1760,Z3465,(R (R Z5225 u79 79) u87 87)⟩,⟨Z492,(R (R (R u103 Z2029 103) u111 111) u119 119),Z3877,(R (R Z5572 u87 87) u107 107)⟩,⟨Z883,(R u124 Z2285 124),(R Z4745 u107 107),Z6793⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R u120 Z2763 120),(R (R Z4968 u87 87) u96 96),Z7309⟩⟩,⟨⟨Z261,Z1828,Z3591,(R Z5270 u79 79)⟩,⟨Z519,Z2071,(R Z4122 u79 79),(R (R Z5658 u91 91) u96 96)⟩,⟨(R u20 Z994 20),(R u62 (R u45 Z2335 45) 62),(R Z4807 u107 107),Z6831⟩,⟨Z1362,Z2946,(R Z5005 u96 96),(R (R Z7402 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7408 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1383 u31 31) u59 59),(R (R Z2997 u121 121) u126 126),Z5024⟩,⟨Z275,Z1833,Z3616,(R Z5280 u79 79)⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R u45 Z2084 45),Z4150,(R (R Z5674 u91 91) u107 107)⟩,⟨(R u20 Z999 20),(R u109 Z2356 109),(R Z4821 u87 87),Z6841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7494,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u29 Z1483 29) u31 31) u61 61),Z3319,Z5097⟩,⟨(R u103 Z333 103),Z1870,Z3708,Z5464⟩,⟨Z600,Z2185,(R Z4404 u87 87),(R Z5774 u107 107)⟩,⟨Z1120,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4884,(R (R Z7070 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7572,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3439,(R Z5151 u107 107)⟩,⟨(R u1 Z408 1),Z1969,Z3763,(R (R Z5535 u87 87) u96 96)⟩,⟨(R (R Z719 u77 77) u80 80),Z2255,(R Z4674 u107 107),(R (R Z6779 u16 16) u80 80)⟩,⟨(R u20 Z1202 20),(R u113 Z2558 113),(R (R Z4931 u79 79) u107 107),(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z7660,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1788 u39 39),Z3533,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩,⟨Z500,Z2048,(R Z4006 u96 96),(R Z5601 u96 96)⟩,⟨(R Z931 u84 84),(R u45 Z2299 45),Z4761,Z6806⟩,⟨Z1327,(R u120 Z2776 120),(R Z4974 u87 87),Z7337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7417 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1415 20),(R u124 (R u123 Z3086 123) 124),(R (R Z5059 u79 79) u87 87)⟩,⟨Z288,Z1837,Z3632,(R (R Z5425 u87 87) u107 107)⟩,⟨Z567,Z2150,Z4170,(R Z5708 u96 96)⟩,⟨(R u20 Z1003 20),(R u109 Z2362 109),Z4833,Z6856⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7505,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u62 (R u29 Z1504 29) 62),Z3337,(R Z5110 u87 87)⟩,⟨Z363,(R u109 Z1906 109),Z3718,(R Z5475 u107 107)⟩,⟨(R Z612 u80 80),Z2193,Z4450,(R Z5838 u107 107)⟩,⟨(R (R Z1143 u85 85) u94 94),(R u113 Z2517 113),(R Z4907 u87 87),Z7175⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7580,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1723,Z3455,(R Z5178 u107 107)⟩,⟨Z471,Z1974,Z3854,(R Z5544 u87 87)⟩,⟨(R (R Z745 u16 16) u31 31),(R Z2266 u60 60),Z4736,(R (R Z6783 u16 16) u80 80)⟩,⟨(R u20 Z1207 20),(R u124 (R u120 Z2665 120) 124),(R Z4955 u96 96),(R (R Z7299 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z7733,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1819,Z3566,(R (R (R Z5252 u79 79) u91 91) u107 107)⟩,⟨Z506,(R u120 (R u103 Z2059 103) 120),(R Z4066 u87 87),Z5620⟩,⟨(R (R (R (R Z984 u84 84) u87 87) u91 91) u115 115),(R u109 Z2322 109),(R Z4777 u79 79),Z6812⟩,⟨Z1348,(R u120 Z2882 120),(R (R Z4991 u91 91) u96 96),Z7354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7437 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1421 20),(R u124 Z3093 124),(R Z5066 u79 79)⟩,⟨Z295,Z1853,Z3642,(R (R Z5443 u91 91) u96 96)⟩,⟨Z575,Z2159,(R Z4226 u79 79),(R Z5718 u96 96)⟩,⟨(R u20 Z1007 20),(R u45 Z2395 45),(R Z4844 u91 91),(R (R Z6933 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7516,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1508 29),Z3392,(R Z5128 u91 91)⟩,⟨(R Z379 u16 16),Z1937,Z3729,(R Z5494 u107 107)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2242,(R Z4494 u91 91),(R (R Z6301 u16 16) u80 80)⟩,⟨Z1149,(R u49 Z2530 49),(R Z4915 u107 107),(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨Z159,Z7612,Z159,Z159⟩,Z1749,Z3462,(R (R Z5216 u79 79) u107 107)⟩,⟨Z481,(R (R (R u103 Z2024 103) u111 111) u119 119),Z3873,(R Z5554 u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2281,(R Z4740 u96 96),(R (R Z6787 u16 16) u80 80)⟩,⟨Z1215,(R (R (R Z2731 u85 85) u119 119) u125 125),(R Z4960 u107 107),(R (R (R Z7303 u16 16) u80 80) u119 119)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7748,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1824,Z3578,(R (R Z5261 u79 79) u96 96)⟩,⟨Z510,(R u120 (R u103 Z2066 103) 120),Z4094,(R (R Z5654 u91 91) u96 96)⟩,⟨(R u20 Z991 20),(R u62 (R u45 Z2332 45) 62),(R Z4802 u96 96),Z6822⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R u120 (R Z2890 u119 119) 120) u128 128),(R Z4997 u91 91),(R (R Z7399 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7448 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1430 20),(R u64 (R u62 Z3169 62) 64),(R Z5090 u91 91)⟩,⟨Z300,Z1864,Z3675,(R Z5455 u96 96)⟩,⟨(R Z590 u16 16),Z2181,(R Z4326 u96 96),(R Z5733 u96 96)⟩,⟨Z1114,(R Z2457 u16 16),(R Z4854 u96 96),Z6960⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7567,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1627 u16 16) u31 31),Z3399,(R Z5139 u96 96)⟩,⟨Z392,Z1951,Z3758,(R (R Z5522 u87 87) u91 91)⟩,⟨(R Z694 u16 16),Z2247,(R (R Z4530 u96 96) u107 107),Z6767⟩,⟨Z1160,(R u113 Z2554 113),(R (R Z4926 u79 79) u96 96),(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨Z174,Z7637,Z174,Z174⟩,Z1761,Z3467,(R (R Z5228 u79 79) u87 87)⟩,⟨Z496,Z2030,Z3878,(R (R Z5587 u91 91) u96 96)⟩,⟨(R u20 Z894 20),(R u124 Z2287 124),Z4746,Z6794⟩,⟨(R u29 Z1255 29),(R u120 Z2764 120),(R Z4969 u87 87),Z7320⟩⟩,⟨⟨Z262,Z1829,Z3593,(R (R Z5271 u79 79) u107 107)⟩,⟨Z522,(R u120 Z2072 120),(R Z4134 u87 87),(R Z5663 u91 91)⟩,⟨(R u20 Z995 20),(R u45 Z2336 45),Z4808,Z6832⟩,⟨Z1368,(R u62 Z2965 62),(R (R Z5006 u96 96) u107 107),(R (R Z7403 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7411 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1385 u31 31) u59 59),(R u124 (R u123 Z3080 123) 124),Z5037⟩,⟨Z282,Z1834,Z3617,(R Z5293 u79 79)⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R u109 Z2116 109),Z4154,(R Z5675 u91 91)⟩,⟨(R u20 Z1000 20),(R u109 Z2357 109),(R Z4827 u96 96),Z6842⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7495,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1501 29),Z3320,(R (R Z5104 u87 87) u96 96)⟩,⟨(R (R Z347 u79 79) u87 87),Z1871,Z3710,Z5466⟩,⟨Z605,Z2186,(R Z4422 u91 91),(R Z5796 u107 107)⟩,⟨Z1134,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4889 u107 107),(R (R Z7071 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7575,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3451,Z5152⟩,⟨(R u65 Z441 65),Z1971,Z3793,(R (R (R Z5536 u87 87) u96 96) u107 107)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z2257,(R Z4676 u107 107),(R (R Z6780 u16 16) u80 80)⟩,⟨Z1203,(R u49 Z2579 49),(R Z4932 u79 79),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨Z189,Z7689,Z189,Z189⟩,(R u103 Z1798 103),Z3536,(R (R Z5248 u79 79) u91 91)⟩,⟨Z501,(R Z2052 u39 39),Z4030,(R (R Z5602 u96 96) u107 107)⟩,⟨(R Z932 u84 84),(R (R u45 Z2312 45) u61 61),Z4763,Z6807⟩,⟨Z1329,(R Z2785 u126 126),(R Z4979 u91 91),Z7338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7423 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1416,(R u124 (R u123 Z3087 123) 124),(R (R Z5061 u79 79) u91 91)⟩,⟨Z289,Z1838,Z3633,(R Z5426 u87 87)⟩,⟨Z568,Z2151,Z4172,(R Z5710 u96 96)⟩,⟨(R u20 Z1004 20),(R u109 Z2364 109),(R (R Z4838 u91 91) u96 96),Z6857⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7506,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1505 29),Z3339,(R Z5116 u96 96)⟩,⟨(R Z374 u16 16),(R u109 (R u103 Z1911 103) 109),Z3719,Z5476⟩,⟨(R Z614 u80 80),Z2198,Z4452,(R (R Z6233 u16 16) u80 80)⟩,⟨(R Z1144 u85 85),(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z4909 u91 91),Z7185⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7582,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1734,Z3456,(R (R Z5208 u79 79) u87 87)⟩,⟨Z472,Z1976,Z3861,(R (R Z5545 u87 87) u107 107)⟩,⟨(R Z746 u16 16),(R Z2267 u60 60),(R Z4737 u87 87),(R (R Z6784 u16 16) u80 80)⟩,⟨Z1209,(R u120 Z2666 120),Z4956,(R (R Z7300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z7735,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1821,Z3572,(R (R Z5253 u79 79) u91 91)⟩,⟨Z507,(R u120 (R u103 Z2062 103) 120),Z4070,Z5633⟩,⟨(R (R (R Z986 u84 84) u91 91) u115 115),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R Z4778 u79 79) u107 107),Z6818⟩,⟨Z1349,(R u120 Z2885 120),(R Z4992 u91 91),Z7356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u20 Z1424 20),(R u124 Z3094 124),(R (R Z5067 u79 79) u107 107)⟩,⟨Z296,Z1854,Z3644,(R (R Z5448 u91 91) u107 107)⟩,⟨Z579,Z2164,(R Z4234 u79 79),(R (R Z5719 u96 96) u107 107)⟩,⟨(R u20 Z1008 20),Z2435,(R Z4849 u96 96),(R (R Z6934 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7519,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 (R u29 Z1509 29) 62),Z3393,(R (R Z5132 u91 91) u107 107)⟩,⟨Z382,Z1947,Z3733,(R (R Z5510 u87 87) u96 96)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2243,(R Z4496 u91 91),Z6357⟩,⟨Z1151,(R u113 Z2551 113),Z4916,(R (R Z7194 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z7633,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1755,Z3463,(R Z5217 u79 79)⟩,⟨Z483,(R (R (R u103 Z2027 103) u111 111) u119 119),Z3874,(R (R Z5566 u87 87) u107 107)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u124 Z2282 124),Z4742,(R (R Z6788 u16 16) u80 80)⟩,⟨(R u20 Z1218 20),Z2734,Z4961,(R (R Z7304 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7770,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1825,Z3579,(R (R (R Z5262 u79 79) u96 96) u107 107)⟩,⟨Z511,(R u120 Z2068 120),(R Z4098 u107 107),(R (R Z5656 u91 91) u96 96)⟩,⟨(R u20 Z992 20),(R u45 Z2333 45),Z4803,Z6823⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R u120 (R Z2891 u119 119) 120) u128 128),(R Z5002 u96 96),(R (R Z7400 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7455 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u124 Z1455 124),(R u62 (R Z3183 u61 61) 62),(R Z5091 u96 96)⟩,⟨Z308,Z1865,Z3677,(R Z5457 u96 96)⟩,⟨(R Z591 u16 16),Z2182,(R Z4370 u87 87),(R (R Z5738 u96 96) u107 107)⟩,⟨Z1116,Z2472,Z4861,(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7568,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u49 (R u1 Z1669 1) 49),Z3417,(R Z5141 u96 96)⟩,⟨(R Z404 u80 80),Z1957,Z3759,(R (R Z5527 u87 87) u91 91)⟩,⟨(R Z695 u16 16),Z2249,(R Z4534 u96 96),Z6769⟩,⟨Z1161,(R u113 Z2555 113),(R Z4927 u79 79),Z7212⟩⟩,⟨⟨⟨Z180,Z7640,Z180,Z180⟩,Z1762,Z3527,(R (R Z5230 u79 79) u87 87)⟩,⟨Z497,Z2041,Z3879,(R Z5593 u91 91)⟩,⟨Z926,(R u124 Z2288 124),Z4753,Z6795⟩,⟨Z1307,Z2770,(R Z4970 u87 87),Z7321⟩⟩,⟨⟨Z263,Z1830,Z3595,(R Z5272 u79 79)⟩,⟨Z531,(R u120 Z2073 120),Z4138,(R Z5665 u91 91)⟩,⟨(R u20 Z996 20),(R u62 (R u45 Z2337 45) 62),(R (R Z4815 u87 87) u96 96),Z6833⟩,⟨Z1374,(R u124 Z2986 124),(R Z5007 u96 96),(R (R Z7404 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7412 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1413,(R u124 (R u123 Z3081 123) 124),(R Z5042 u107 107)⟩,⟨Z284,Z1835,Z3619,(R (R Z5298 u79 79) u107 107)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R (R Z2133 u107 107) u121 121),Z4162,(R Z5688 u91 91)⟩,⟨(R u20 Z1001 20),(R u109 Z2359 109),Z4831,Z6848⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7501,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1502 29),Z3333,(R Z5105 u87 87)⟩,⟨Z353,(R u109 (R u103 Z1899 103) 109),Z3715,(R Z5467 u107 107)⟩,⟨Z606,Z2187,(R Z4426 u96 96),Z5797⟩,⟨Z1137,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4904 u79 79),(R (R Z7076 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7578,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3452,Z5160⟩,⟨(R u65 Z447 65),Z1972,Z3823,(R (R Z5537 u87 87) u96 96)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z2260,Z4733,(R (R Z6781 u16 16) u80 80)⟩,⟨Z1204,(R u49 Z2591 49),(R Z4952 u87 87),(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z7691,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1815 u107 107) u115 115),Z3540,(R (R Z5249 u79 79) u91 91)⟩,⟨Z503,(R (R Z2055 u39 39) u56 56),Z4050,(R Z5603 u96 96)⟩,⟨Z934,(R u109 Z2314 109),(R (R Z4773 u79 79) u96 96),Z6810⟩,⟨Z1330,(R u120 Z2878 120),(R Z4980 u96 96),Z7340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7427 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1418 20),(R u124 (R u123 Z3088 123) 124),(R (R Z5062 u79 79) u96 96)⟩,⟨Z291,Z1848,Z3635,(R Z5432 u96 96)⟩,⟨Z569,Z2157,(R Z4202 u79 79),(R (R Z5711 u96 96) u107 107)⟩,⟨(R u20 Z1005 20),(R u45 Z2383 45),(R Z4839 u91 91),Z6863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7509,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1506 29),Z3373,Z5122⟩,⟨(R Z377 u16 16),Z1924,Z3722,(R Z5488 u107 107)⟩,⟨(R Z616 u80 80),(R Z2212 u59 59),(R (R Z4470 u91 91) u96 96),Z6241⟩,⟨(R (R Z1145 u85 85) u94 94),(R u49 Z2523 49),(R Z4910 u96 96),(R (R Z7188 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,Z7583,Z141,Z141⟩,Z1735,Z3458,(R (R Z5211 u79 79) u96 96)⟩,⟨Z475,(R u103 Z2004 103),Z3866,(R Z5546 u87 87)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z2268 u60 60),Z4738,(R (R Z6785 u16 16) u80 80)⟩,⟨(R u20 Z1212 20),(R u124 (R u120 Z2671 120) 124),Z4957,(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7741,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1822,Z3574,(R (R Z5258 u79 79) u96 96)⟩,⟨Z508,(R u120 (R u103 Z2064 103) 120),(R Z4074 u91 91),(R Z5638 u107 107)⟩,⟨(R (R (R Z988 u87 87) u91 91) u115 115),Z2329,(R Z4779 u79 79),Z6819⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R u120 (R Z2887 u119 119) 120) u128 128),(R Z4993 u91 91),Z7371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7444 u16 16) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1425,(R u124 Z3098 124),(R Z5068 u79 79)⟩,⟨Z297,Z1859,Z3645,(R Z5449 u91 91)⟩,⟨Z581,Z2172,(R Z4236 u79 79),(R Z5720 u96 96)⟩,⟨(R u20 Z1009 20),Z2440,(R Z4852 u96 96),(R (R Z6938 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7533,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u62 (R u29 Z1510 29) 62),Z3395,(R Z5133 u91 91)⟩,⟨Z385,Z1948,Z3735,(R Z5516 u87 87)⟩,⟨Z671,Z2244,(R Z4514 u96 96),(R (R Z6749 u16 16) u80 80)⟩,⟨Z1154,(R u113 Z2552 113),(R Z4922 u79 79),(R (R Z7195 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7635,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1759,Z3464,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩,⟨Z489,(R (R (R u103 Z2028 103) u111 111) u119 119),Z3875,(R Z5567 u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u124 Z2284 124),Z4744,(R (R Z6790 u16 16) u80 80)⟩,⟨(R u120 Z1243 120),(R u62 Z2754 62),(R (R Z4967 u87 87) u91 91),Z7308⟩⟩,⟨⟨⟨Z247,Z7797,Z247,Z247⟩,Z1826,Z3589,(R (R Z5263 u79 79) u96 96)⟩,⟨Z518,(R u120 Z2070 120),Z4102,(R (R (R Z5657 u91 91) u96 96) u107 107)⟩,⟨(R u20 Z993 20),(R u45 Z2334 45),Z4804,Z6829⟩,⟨(R Z1359 u94 94),(R (R u120 Z2892 120) u128 128),(R Z5003 u96 96),(R (R Z7401 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7489,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1460 u84 84) u91 91) u96 96),(R u64 (R u62 Z3280 62) 64),Z5095⟩,⟨(R Z323 u39 39),Z1867,Z3679,(R (R Z5458 u96 96) u107 107)⟩,⟨Z593,Z2183,(R (R Z4378 u87 87) u96 96),Z5754⟩,⟨Z1117,(R (R Z2482 u111 111) u128 128),Z4863,(R (R Z7068 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7570,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u49 (R u1 Z1675 1) 49),Z3433,(R (R Z5142 u96 96) u107 107)⟩,⟨(R Z405 u80 80),Z1967,Z3761,(R (R Z5532 u87 87) u96 96)⟩,⟨Z696,Z2251,(R Z4536 u96 96),Z6771⟩,⟨(R Z1169 u31 31),(R u113 Z2556 113),(R Z4928 u79 79),Z7215⟩⟩,⟨⟨⟨Z182,Z7644,Z182,Z182⟩,Z1763,Z3528,(R (R Z5236 u79 79) u96 96)⟩,⟨Z498,Z2043,Z3881,(R Z5598 u96 96)⟩,⟨Z927,(R Z2290 u107 107),Z4755,Z6799⟩,⟨Z1316,(R u120 Z2772 120),(R Z4972 u87 87),Z7325⟩⟩,⟨⟨Z267,Z1831,Z3614,(R Z5278 u79 79)⟩,⟨(R (R Z559 u79 79) u91 91),(R u120 Z2075 120),(R Z4142 u91 91),(R (R Z5666 u91 91) u107 107)⟩,⟨(R u20 Z997 20),(R u45 Z2338 45),(R Z4816 u87 87),Z6839⟩,⟨(R Z1381 u31 31),(R u124 Z2987 124),Z5016,(R (R Z7405 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14193 ok14193)
