import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s33273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 6125057700878335901710) (lf 57349)) (node (lf 303113) (lf 1144000076923781148) (lf 303113) (lf 303113)) (node (lf 5436416071) (lf 1135006073687015468) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863))) (node (node (lf 13356032135) (lf 117657408553027) (lf 9002758795676143108132) (lf 13356032135)) (node (lf 7717953587) (lf 1008916277358231624) (lf 7717953587) (lf 7717953587)) (node (lf 61028331806735) (lf 7822320302841473335342) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753462198504) (lf 1130517866685792292) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 79724190736521) (lf 900814488306475052) (lf 1153029269094957112) (lf 79724190736521)) (node (lf 4362543159) (lf 1135006072613273628) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 7822338321638029361206) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 1130517868967493702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286299) (lf 1144021520621748288) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 138550142418974) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 1144037459110920270) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 8707610875103090622472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204359) (lf 3178861) (lf 1153035863346249742) (lf 1204359)) (node (lf 15771984011) (lf 864785696119324716) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 7822320301741961707564) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1130531059349127182) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 900805692213452828) (lf 8707755005684329529380) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 138552693358676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 9371900848231422787630) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 891803996086911014) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 810743593928343587) (lf 9076897063737167347768) (lf 1220629)) (node (lf 417835) (lf 7527172387765978988572) (lf 417835) (lf 417835)) (node (lf 6510256201) (lf 918839882334961728) (lf 6510256201) (lf 6510256201)) (node (lf 17249067261) (lf 1071971070926241872) (lf 17249067261) (lf 17249067261))) (node (node (lf 1843357) (lf 1144024269602144328) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 1008906378532012062) (lf 565315) (lf 565315)) (node (lf 942181) (lf 698139315229851656) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 8560226073697495678984) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 130304812884109) (lf 963865987433283630) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 1135023665873322028) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 1130531059751780372) (lf 16980484301) (lf 16980484301))) (node (node (lf 95118293049483) (lf 94568939094046) (lf 8781713118765142343716) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 954848888546902044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1135012671293751348) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 1130511270958104632) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 1144021519413788718) (lf 8560226107782356140102) (lf 117108525670533)) (node (lf 2056363) (lf 138548934721564) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1135024766727143488) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 140753058619496) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 139651063988302) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1144024264971190302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062934733338279944) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 6125057699778824273932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 107214061830190) (lf 6789149499130388987926) (lf 4764803079)) (node (lf 131404458746023) (lf 100065222443062) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 819750794927980590) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1062934734277804054) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 116561319460894) (lf 8707800042780114944038) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 6715398554930970476572) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1135030263480057908) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144050110474928310) (lf 1130512371275055172) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145171) (lf 138550679461942) (lf 9076861061328427384936) (lf 118209782145171)) (node (lf 16980091061) (lf 900814488306286622) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9371900862525073948744) (lf 16980386013) (lf 16980386013)) (node (lf 3195157) (lf 140754334695542) (lf 3195157) (lf 3195157))) (node (node (lf 819750800901554310) (lf 139654889496702) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 1144037459110920222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 1130493675819008012) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 9076626823570268815372) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 7674584203072756809742) (lf 90119)) (node (lf 7046733833) (lf 105562780467230) (lf 7046733833) (lf 7046733833)) (node (lf 4899528713) (lf 8264961094718503436332) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 738675560569667598) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 16912613443) (lf 7305739405685070168100) (lf 9731907719)) (node (lf 16308936883) (lf 954875280852942924) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 918829986730311726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753327947984) (lf 1130533259848810532) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14026940559) (lf 94568939372588) (lf 1153030368606601272) (lf 14026940559)) (node (lf 466997) (lf 819740899323330588) (lf 466997) (lf 466997)) (node (lf 135804116066455) (lf 1135023666544410678) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 1130533262130511942) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 109956397858883) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325175) (lf 900818886352863262) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 9371954912317672259668) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 7674674271766769500168) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3342701) (lf 1153052356020912142) (lf 1335435)) (node (lf 3020251149) (lf 954857688666898476) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614601) (lf 918828887218683948) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564993069) (lf 1130537656418992142) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624270987) (lf 85767142006812) (lf 1153030367264423972) (lf 13624270987)) (node (lf 134702322573477) (lf 1144031962760986710) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432081) (lf 1135030263077404718) (lf 14027432081) (lf 14027432081)) (node (lf 139104664461493) (lf 1044926383417786406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509573) (lf 900815593925050414) (lf 8707755023276515573828) (lf 46731190509573)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 1549291054145634376) (lf 1135019269168922688) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249067201) (lf 1130538760359821392) (lf 17249067201) (lf 17249067201))) (node (node (lf 123158188490896) (lf 1008918473160097827) (lf 123158188490896) (lf 123158188490896)) (node (lf 1614019) (lf 918839882200645662) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 747682759421771784) (lf 942147) (lf 942147)) (node (lf 3408183) (lf 8707908112678497615880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 1062952877763674252) (lf 864790094165835828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 1135030262943186988) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 1130537656821645332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 100060054863902) (lf 7231952430489609371686) (lf 112709673787525)) (node (lf 31339772698647) (lf 1144000075715035164) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 7822320306140008218676) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 1130517868027969592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1153035867104346182) (lf 1237015)) (node (lf 4362575925) (lf 1135023664799580188) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1144052856703139904) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1099008061853302892) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 1008922871206674499) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 1144026463994478622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1098963530357309448) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8707601870102859120652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 105564056191040) (lf 9002839852772854530070) (lf 2617434119)) (node (lf 1071952929991475342) (lf 900825488254632000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 1135007173332877358) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 1130538756467507222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603750407) (lf 16912769054) (lf 9003056034351061729318) (lf 25840603750407)) (node (lf 135801968320663) (lf 783712102304301084) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 7527136373262611120182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986815033) (lf 1130531062973005892) (lf 7986815033) (lf 7986815033))) (node (node (lf 12416376981) (lf 105558351306816) (lf 9076870070726705397868) (lf 12416376981)) (node (lf 9298023808193998979228) (lf 963864884028997662) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832803997) (lf 1008918473160114252) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 1152998479547695112) (lf 3277079) (lf 3277079))) (node (node (lf 8486322024707295297670) (lf 774704907478728732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 7084333445201925619756) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1130504670935449612) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 8707754992490189996044) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 7674593210272011567118) (lf 548883)) (node (lf 7046897673) (lf 116557896908830) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 864785691690139692) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130504671069667342) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499205) (lf 85766403506204) (lf 9002839860469435924516) (lf 110510650499205)) (node (lf 1482805) (lf 1144026465202847820) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1135019267960963118) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896947) (lf 1107975678689460260) (lf 7986896947) (lf 7986896947))) (node (node (lf 14026940553) (lf 1008900880973791267) (lf 9002947957855609290808) (lf 14026940553)) (node (lf 12953526455) (lf 7379562406379015110684) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 9371954895824997842998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544365527102) (lf 1130538759688732742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312397) (lf 954873085252239432) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702584) (lf 963869282075574302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1144052858850623584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 7305793433487435923464) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7674584206371291693076) (lf 1089541)) (node (lf 7315234829) (lf 1144008873016803372) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 1135019267826745388) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726093) (lf 747682760227078164) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932939) (lf 963856087936163868) (lf 9002947946860493013028) (lf 42333143932939)) (node (lf 134702591025301) (lf 774704900767727644) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206673) (lf 7896026217641687826484) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513980596) (lf 1071947981182058534) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295408787) (lf 954858784151855150) (lf 8707800059272789360708) (lf 14295408787)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1008911876090347584) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 1130533264412213352) (lf 17248821441) (lf 17248821441))) (node (node (lf 417827) (lf 1144026463994478659) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1008911876090232862) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 882790748243132424) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 9003074032256896827400) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 107212853870620) (lf 9076861015148939018260) (lf 11074117765)) (node (lf 3154468903) (lf 954862086713409588) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 7379508373079091216430) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 747682760361295894) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 107215269134366) (lf 8707691956389057855526) (lf 95118293049477)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 8265060178308352278580) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310323415) (lf 1130533261190987832) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256632915856606773254) (lf 1144013269854871604) (lf 1153055658313941062) (lf 10256632915856606773254)) (node (lf 4094074909) (lf 9371909845535072895004) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 1135019269705793608) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 140754334613612) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 1144030862041055299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 139646433083422) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 140747891343368) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 7674593209172499939340) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 109964250185800) (lf 9003056025554968707094) (lf 10134560903)) (node (lf 385069) (lf 963875883037933632) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 864786791201767470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936169) (lf 828752501791981604) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961593105863866925062) (lf 139651063988254) (lf 1153052357631524902) (lf 9961593105863866925062)) (node (lf 9076626847213796245654) (lf 1135002774078341148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667603) (lf 8265006136212335362102) (lf 7986667603) (lf 7986667603)) (node (lf 860217) (lf 1071964471708991556) (lf 860217) (lf 860217))) (node (node (lf 1220745) (lf 1008911876090232867) (lf 1220745) (lf 1220745)) (node (lf 4362592287) (lf 810743593928343582) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 8265105227498765598796) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3440925) (lf 8560027915313891016712) (lf 3440925) (lf 3440925))) (node (node (lf 7046750245) (lf 864776900026302492) (lf 7046750245) (lf 7046750245)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 936833944040112140) (lf 7047274567) (lf 7047274567)) (node (lf 3211601) (lf 9076842996352382992396) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8560117990604973473806) (lf 1204357)) (node (lf 11611234443) (lf 139647641436190) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1135012670756880428) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542600) (lf 1130512367651176462) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 783715955829489692) (lf 7674728330355460833316) (lf 1138699)) (node (lf 64325255864341) (lf 16912613454) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632502292552) (lf 138550142681134) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 828753601303609382) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 138551552737324) (lf 9076843020541638803512) (lf 3422740499)) (node (lf 499739) (lf 7896071240443822080028) (lf 499739) (lf 499739)) (node (lf 712789) (lf 7896107289032050409536) (lf 712789) (lf 712789)) (node (lf 9445881521099734106302) (lf 1044949473161969744) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559293) (lf 864791188308672542) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 698134917183275016) (lf 17248821469) (lf 17248821469)) (node (lf 3195187) (lf 1153029265873731592) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 130303739125925) (lf 900815592649981998) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 1008900880974069804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 891797948303196180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 138548934631452) (lf 8781695104366632828964) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 864776894657314844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718215763) (lf 7527136372163099492404) (lf 7718215763) (lf 7718215763)) (node (lf 1135041811574325428) (lf 1130538757541249062) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12147925125) (lf 138550143377454) (lf 9076843027138708570180) (lf 12147925125)) (node (lf 1466539) (lf 9371864809538799108124) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 1099005860682563688) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 123151745400899) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 109956397858846) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 936833943771676680) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 7231790286609372577804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 94567664214060) (lf 7305649325995941199894) (lf 13221798021)) (node (lf 61026049810471) (lf 1144013271063314484) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 7896017207143898185774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 891797948437413910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 112163272884254) (lf 8560172046994641551398) (lf 6346382602072256233604)) (node (lf 93696104703966975552176150) (lf 8264916049926136627228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 138550545334324) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050111280365782) (lf 1130538758749208632) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14429642899) (lf 963870381587324982) (lf 9076861048134287851600) (lf 14429642899)) (node (lf 12953559197) (lf 783720896249823262) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1008916274136858696) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1130538762373087342) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 138552827994198) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 1144030862041055262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130481581190922252) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 7674674273965792755724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 9664315459) (lf 7305658340891777351716) (lf 11208351879)) (node (lf 167130062766124) (lf 918844284810657864) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854109071898083468) (lf 1135012670891098158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709713) (lf 1130511269615927332) (lf 15906709713) (lf 15906709713))) (node (node (lf 79174434898054) (lf 878300894926897196) (lf 8707746009480191049784) (lf 79174434898054)) (node (lf 35737953558581) (lf 7527082315773431414812) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667543) (lf 7896107283534492270646) (lf 7986667543) (lf 7986667543)) (node (lf 2089211) (lf 140750642962500) (lf 2089211) (lf 2089211))) (node (node (lf 101165137297544) (lf 138551350550592) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341879) (lf 95662746484766) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1008922871206674510) (lf 8523620447) (lf 8523620447)) (node (lf 3359007) (lf 6789149491433807593480) (lf 3359007) (lf 3359007))) (node (node (lf 3825524745) (lf 954848892573876252) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 7527082324569524437036) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1062934733606715404) (lf 7986798663) (lf 7986798663)) (node (lf 3293523) (lf 9076897039547911536652) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 6789140487533087719438) (lf 90117)) (node (lf 860197) (lf 94567664025630) (lf 860197) (lf 860197)) (node (lf 57729796874311) (lf 9371756731943835041836) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1130538755796418572) (lf 15638257831) (lf 15638257831))) (node (node (lf 7305658333200028598407) (lf 123154966773827) (lf 9076545771971115532324) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 138551888052296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 7896107279136445759534) (lf 61028197556239) (lf 61028197556239)) (node (lf 130857723298000) (lf 1044925283906158628) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9731956877) (lf 918828887084204067) (lf 7674737348549831868472) (lf 9731956877)) (node (lf 466999) (lf 9371756723147742019612) (lf 466999) (lf 466999)) (node (lf 135804116164759) (lf 8265060179407863906358) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131196) (lf 1044943975603830854) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 918844280247222307) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 1144009971319816222) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 8265105231896812109908) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 9002758780282980319240) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335431) (lf 3195245) (lf 9003056021156922195982) (lf 1335431)) (node (lf 8633859947400709554314) (lf 900814493138354220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 7896107278036934131756) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1062934733740933134) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 900827138327379996) (lf 8781541981979301953572) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 1144030863249358932) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 8265105211006091182126) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 1130512369261789222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004465171) (lf 819750800632234030) (lf 1153055657374416952) (lf 29139004465171)) (node (lf 1007667) (lf 900805692616146972) (lf 1007667) (lf 1007667)) (node (lf 794709) (lf 7822338327135587500096) (lf 794709) (lf 794709)) (node (lf 141304359002337) (lf 1130534362313244752) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581201) (lf 112161125417036) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 138550679355422) (lf 581699) (lf 581699)) (node (lf 827427) (lf 698140414741495816) (lf 827427) (lf 827427)) (node (lf 3506485) (lf 9002947931467330224136) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 1153022669609173012) (lf 4630683653)) (node (lf 846771849111306380) (lf 1008901983707070510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 9371900847131911159852) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 1062934734143586324) (lf 16980484269) (lf 16980484269))) (node (node (lf 112710479093899) (lf 107213926793246) (lf 9003074047650059616292) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 963856087935860764) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 9371810779537410097204) (lf 16309215443) (lf 16309215443)) (node (lf 8523800663) (lf 891813891691561016) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136348821) (lf 878301994975412276) (lf 8707800060372300988486) (lf 117110136348821)) (node (lf 2056347) (lf 1144000075715428380) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 140754334580840) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 963886879429279828) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 954875276826345502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1130533257969762312) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 98966986424372) (lf 8560036930209727168534) (lf 1543626759)) (node (lf 131403384938639) (lf 954863186225037366) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 7822239238048180518958) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 1071941933532561430) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980976582788) (lf 117653516083230) (lf 8781587019075087368230) (lf 7527046286980976582788)) (node (lf 135802102669463) (lf 7084333436405832597532) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 9371954894725486215220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913385) (lf 936856485035114564) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870385950048390) (lf 138551552819254) (lf 9076897090125446414440) (lf 963870385950048390)) (node (lf 12684992669) (lf 918828887084204062) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1135024767264014408) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 6051162634893771505672) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531652258) (lf 139654889193539) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 139654889193502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 747682759690207244) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 1153022669072302092) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 8560027918612425900046) (lf 155655)) (node (lf 466953) (lf 109960827043870) (lf 466953) (lf 466953)) (node (lf 57729259986953) (lf 1135007173198659628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 747682759824424974) (lf 16577781959) (lf 16577781959))) (node (node (lf 110510650499207) (lf 16913031312) (lf 7674674287159932289060) (lf 110510650499207)) (node (lf 12282388627) (lf 963882480107700300) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 7822338317239982850094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1071946881670430756) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 107213927071788) (lf 8560226100085774745656) (lf 9731940489)) (node (lf 532537) (lf 7822239228152575868956) (lf 532537) (lf 532537)) (node (lf 1108007568553951430) (lf 9371900852629469298742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089087) (lf 1130534361642156102) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 109964249645128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 918833285130780702) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1144052858045317204) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 8560117987306438590472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3244399) (lf 6125057704176870785044) (lf 1597579)) (node (lf 7315234859) (lf 963864887921655852) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147913) (lf 7822338316140471222316) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930162339885) (lf 1130538755930636302) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7453250302387237781643) (lf 107212853329948) (lf 8560226089090658467876) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 138553498665056) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 9371954891426951331886) (lf 15101206729) (lf 15101206729)) (node (lf 139104664330421) (lf 1130531060959739942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 918829992434565166) (lf 9002902928456405270596) (lf 46732801187861)) (node (lf 1548459) (lf 1135017067729715228) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 9371864829330008408128) (lf 778267) (lf 778267)) (node (lf 141304358772929) (lf 140751448268880) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 1008918473160097859) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 105558351282206) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130494775062216712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9003056017858387312648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 9003056024455457079316) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 900818891184865332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 9371954890327439704108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 140747421474836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293082253) (lf 107214597963806) (lf 7305739406784581795878) (lf 95118293082253)) (node (lf 65424767508519) (lf 6641602571436743295004) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 7896107282434980642868) (lf 7852433477) (lf 7852433477)) (node (lf 140204310421719) (lf 1044936279022436408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327059) (lf 1008905279020490804) (lf 9003056051943247773766) (lf 30238650327059)) (node (lf 4362575917) (lf 9371900838335818137628) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 918844280381472840) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1130537662727225452) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 1008922877850550356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 117653516173342) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1130537656016338952) (lf 7315726437) (lf 7315726437)) (node (lf 3260741) (lf 8781388846397831544844) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 105562780491840) (lf 8560172038198548529174) (lf 4764917767)) (node (lf 1071961176664260750) (lf 918839886764146752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 9371765740242601426990) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960233) (lf 140754333909014) (lf 16040960233) (lf 16040960233))) (node (node (lf 43432789794823) (lf 16911982622) (lf 9076843010646034153510) (lf 43432789794823)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 864791189248278582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974905) (lf 1062957274601717828) (lf 974905) (lf 974905))) (node (node (lf 1237129) (lf 954868685058244672) (lf 9076897092324469669996) (lf 1237129)) (node (lf 1564735) (lf 1008900880973791262) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 8265096220299510841420) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 6125057697579801018376) (lf 3293463) (lf 3293463))) (node (node (lf 319525) (lf 783712106733486108) (lf 319525) (lf 319525)) (node (lf 127007083520135) (lf 7527055302971760164908) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 882790748511567884) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 8707800028486463782924) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 8781397854696597929998) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 117657408552990) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 7822284272944942678060) (lf 7047028805) (lf 7047028805)) (node (lf 860233) (lf 882790748645785614) (lf 860233) (lf 860233))) (node (node (lf 13490004101) (lf 107212852936732) (lf 9076626836764408348708) (lf 13490004101)) (node (lf 31339638579221) (lf 116557896908878) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 954858784151945262) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 1130538757407031332) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 1008900880973979692) (lf 1153035866164822072) (lf 936828446616682632)) (node (lf 12953526453) (lf 7527136358968959959068) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 7527172407557188288576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457101795695841518534718) (lf 140750777180230) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 103914386137229) (lf 963880282359513160) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575609) (lf 1008905279020367902) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 85221278965768) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 7674728314962298044424) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8560027921910960783380) (lf 872488965)) (node (lf 59926403915789) (lf 810743600102408238) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 9371864818334892130348) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 828747553519894548) (lf 15906726061) (lf 15906726061))) (node (node (lf 24740957888517) (lf 963877533110681628) (lf 9076734923155465437220) (lf 24740957888517)) (node (lf 103915996881045) (lf 783712100156686364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229187940496) (lf 8264961099116549947444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1135041812513849524) (lf 1130534359494672422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 9002947964452679057476) (lf 117110136283283)) (node (lf 1564843) (lf 7896125283639350624284) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 138551350640704) (lf 1810643) (lf 1810643)) (node (lf 1157564759124213952) (lf 1071984265065775208) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 138551350525982) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130511267736879112) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 9076861008551869251592) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 9664225310) (lf 6125057705276382412822) (lf 13221601413)) (node (lf 3154436111) (lf 963869285968166964) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 7527082325669036064814) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 1130494776001740822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 109955995164702) (lf 9002839861568947552294) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 774704903049543708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1135019268363616308) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323383) (lf 1071957876786708536) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777031044682629126) (lf 864791194952532022) (lf 9003056057440805912656) (lf 10256777031044682629126)) (node (lf 4094009373) (lf 1135030261869445148) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 1099009161364930670) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1008923970718318659) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 963886874261880862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 140746616168456) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 9002758782482003574796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 112159850332195) (lf 9076861016248450646038) (lf 11208302727)) (node (lf 4362461229) (lf 1008911879311720512) (lf 4362461229) (lf 4362461229)) (node (lf 8707800064226900869260) (lf 7822284274044454305838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927441) (lf 828752499644497956) (lf 16040927441) (lf 16040927441))) (node (node (lf 96216999387275) (lf 783720904101576748) (lf 7305793459875714990136) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 9371729701549977747484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151127) (lf 1135012671427969078) (lf 5839151127) (lf 5839151127)) (node (lf 1693418338862825528) (lf 1130534361507938372) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1515669) (lf 1008911880586788928) (lf 1515669) (lf 1515669)) (node (lf 8523358271) (lf 864786790262095902) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1135030265090670668) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8707601867903835865096) (lf 3473693) (lf 3473693))) (node (node (lf 466983) (lf 900805697045331996) (lf 466983) (lf 466983)) (node (lf 8486466154191170060422) (lf 1135002775152082988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 1130517865075179532) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 1153049057351761932) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 9002839848374808018958) (lf 1335429)) (node (lf 15772000427) (lf 783720902826508332) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 9371810775139363586092) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 936833944174329870) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 878297595318222876) (lf 8560172045895129923620) (lf 1006739467)) (node (lf 64324987297813) (lf 139647641436238) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513254010252525640) (lf 7896161322331974303790) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570224147) (lf 1144008874291871788) (lf 1153049060304551992) (lf 5570224147)) (node (lf 1007677) (lf 8265006121918684200988) (lf 1007677) (lf 1007677)) (node (lf 6510272585) (lf 8265042170506912530496) (lf 6510272585) (lf 6510272585)) (node (lf 9445881521099733975230) (lf 1130531063778312272) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572064459407374) (lf 138551887462467) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559289) (lf 900819985864507422) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 1130480481410842632) (lf 17248821457) (lf 17248821457)) (node (lf 3277107) (lf 7674737322161552801800) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7674674278363839266836) (lf 1409392645)) (node (lf 103915460010125) (lf 918829991159496750) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 138550008463404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484325) (lf 936833944576983060) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121271134789636) (lf 138551552606236) (lf 9003056033251550101540) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 900805692213149724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 864790089736650804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 140748629696550) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 138550142591022) (lf 1153049061109858372) (lf 14295408773)) (node (lf 1466523) (lf 954848888547295260) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1135023667215499328) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 1130537662458789992) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 16912072771) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 954873077803057182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1130517864806744072) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 8559955859918876213260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 107213927612460) (lf 7674584207470803320854) (lf 1105927)) (node (lf 61026049777679) (lf 864791193677463606) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 8264952088618760306734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718443) (lf 1130512368188047382) (lf 17114718443) (lf 17114718443))) (node (node (lf 7526974222789667537028) (lf 5235040286) (lf 1153029267886997542) (lf 7526974222789667537028)) (node (lf 93696104730989123407757334) (lf 1135001674566696988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1144013269854961716) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280365750) (lf 140749837656120) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159239) (lf 963877534855512118) (lf 1153051260938453072) (lf 12282159239)) (node (lf 16980123837) (lf 810742494416699422) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 1144024264971239496) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 140754334629998) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 1144031966183538774) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 1008923970718318622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 698139315498287116) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 8560117989505461846028) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 13087408206) (lf 7674593222366639472676) (lf 13355835527)) (node (lf 1466419) (lf 109960827093064) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 9371810776238875213870) (lf 61028331806795) (lf 61028331806795)) (node (lf 17248919761) (lf 891802896575283236) (lf 17248919761) (lf 17248919761))) (node (node (lf 95667176464522) (lf 819749701120606252) (lf 8781532985775163473976) (lf 95667176464522)) (node (lf 3825655861) (lf 810733700068573212) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 8265042165009354391606) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 140750642700356) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 138551552901184) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 954858784151683102) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 138552692867150) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 7231871349203642138632) (lf 3408159) (lf 3408159))) (node (node (lf 7046897703) (lf 963856091828633628) (lf 7046897703) (lf 7046897703)) (node (lf 4899528773) (lf 810742496161595436) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 1130533258238197772) (lf 6912794663) (lf 6912794663)) (node (lf 3342675) (lf 1153055654421626892) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 7231862345302922264590) (lf 155653)) (node (lf 3825508361) (lf 95667175669790) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453641) (lf 819749695416352812) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 140754333827084) (lf 16577847527) (lf 16577847527))) (node (node (lf 1122313) (lf 123158389719136) (lf 1153012775078117412) (lf 1122313)) (node (lf 12282405043) (lf 1144024266179592264) (lf 12282405043) (lf 12282405043)) (node (lf 61028197523471) (lf 1135017068937674798) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753462198480) (lf 1130531060825522212) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9731956873) (lf 918828892922937388) (lf 8560181064089500958776) (lf 9731956873)) (node (lf 4362543157) (lf 7084369465202851627036) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1008906378532208694) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 1130531063107223622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 819754091852234782) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 1135024768069320788) (lf 8523603999) (lf 8523603999)) (node (lf 3227941) (lf 1153012773199069192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3244397) (lf 1153049057485979662) (lf 1597575)) (node (lf 1417261) (lf 918828891647868972) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1135017068803457068) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1071941932995690510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 918820090991370268) (lf 9002902910864219226148) (lf 13624254603)) (node (lf 101716973740197) (lf 1008923973939626070) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 1135024765519183918) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706483601589) (lf 936839992360697894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509587) (lf 878301994572759086) (lf 7674737355146901635140) (lf 46731190509587)) (node (lf 94905178124558540946620442) (lf 7822320292945868685340) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 696393) (lf 7896125303430559924288) (lf 696393) (lf 696393)) (node (lf 141304359002305) (lf 1098992668690514000) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843345) (lf 112163272900684) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 1144014369366392862) (lf 614467) (lf 614467)) (node (lf 876647) (lf 738675560167014408) (lf 876647) (lf 876647)) (node (lf 3522869) (lf 9076734907762302648328) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 8560172037099036901396) (lf 4630814725)) (node (lf 1062952877763674276) (lf 138550143221806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 8265105209906579554348) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 1130533258775068692) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 95668450738206) (lf 9076861023945032040484) (lf 112711552835723)) (node (lf 1499191) (lf 1008892084880654364) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7527172400960118521908) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 1130512370469748792) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 864790095440904244) (lf 9002947965552190685254) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 7896161312436369653788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1135030264285364288) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 1071986464089030764) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 963886874261880899) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 1008918473160097822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1071941932593037320) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 7674584201973245181964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 98965710725172) (lf 7231952421693516349462) (lf 2617368583)) (node (lf 855780147877691534) (lf 963870385479794742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1130534358420930582) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 117660831105054) (lf 1153035864956862502) (lf 1171471)) (node (lf 135801968418983) (lf 7379481341585722294300) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 1144052855897833524) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974965) (lf 1130517868833275972) (lf 974965) (lf 974965))) (node (node (lf 1237141) (lf 1144021519950659638) (lf 1153055660595642472) (lf 1237141)) (node (lf 16980091053) (lf 94563234840606) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1135030264822235208) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 8559919828922833928200) (lf 3162391) (lf 3162391))) (node (node (lf 1035923583015338118) (lf 139654889758846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 6641611587432091074604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130494775330652172) (lf 15906676933) (lf 15906676933)) (node (lf 3539277) (lf 7305793435686459179020) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 8781388847497343172622) (lf 548871)) (node (lf 860217) (lf 112159850332190) (lf 860217) (lf 860217)) (node (lf 5436416069) (lf 7379562415175108132908) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 1130494775464869902) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004103) (lf 139647641436227) (lf 8560118002699601379364) (lf 13490004103)) (node (lf 16308953267) (lf 1008918476381487180) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 7896125293534955274286) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 1130534359360454692) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 954857684640227372) (lf 8707800052675719594040) (lf 114908697043081)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 8265105215404137693238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884496544902529086) (lf 1098987171132375110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478164998020038606860) (lf 954873077803057187) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1144019871287656622) (lf 98961281417246) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843297) (lf 1135030265761759318) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8707691939896383438856) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3285391) (lf 6789140490831622602772) (lf 1597587)) (node (lf 3020201997) (lf 1008900884195442732) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 7896125292435443646508) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 140754333843470) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1155085) (lf 954848888547205148) (lf 8707800041680603316260) (lf 1155085)) (node (lf 101716973625493) (lf 1144037460319125600) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 1144052855495180334) (lf 123709085524113) (lf 123709085524113)) (node (lf 134705544077493) (lf 1062940781927301158) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10182981059645083369476) (lf 918841538044854318) (lf 1153030369411907652) (lf 10182981059645083369476)) (node (lf 1548443) (lf 9371846795140289593372) (lf 1548443) (lf 1548443)) (node (lf 1007691) (lf 954868679756595264) (lf 1007691) (lf 1007691)) (node (lf 17249050849) (lf 140754334384208) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 138552155930691) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 954868679756480542) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 828747552714588168) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 9076842994153359736840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 89620667826204) (lf 9076843000750429503508) (lf 13221568645)) (node (lf 1062952877763625100) (lf 918833289694380084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1144052855360962604) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 140754333892628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479126669) (lf 105564055535646) (lf 7674674288259443916838) (lf 112710479126669)) (node (lf 65424767508503) (lf 6715389547731715719196) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 1135017069340327988) (lf 5704818709) (lf 5704818709)) (node (lf 140204310421687) (lf 1130531062167699512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650327047) (lf 138550545244212) (lf 1153049061244076102) (lf 30238650327047)) (node (lf 4362575901) (lf 8265105201110486532124) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 7822338331533634011208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 1108015261108060268) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 138552692867139) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 123151745400862) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1107970729612066824) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 9002749775282748817420) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 107215269789760) (lf 8560181045397803286550) (lf 4765048839)) (node (lf 1071961176664227982) (lf 105562780581952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 7379562416274619760686) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936173) (lf 747687708499165220) (lf 17248936173) (lf 17248936173))) (node (node (lf 43433863667727) (lf 16913031198) (lf 1153049059096592422) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 7822284278442500816950) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 958569) (lf 1130533261996294212) (lf 958569) (lf 958569))) (node (node (lf 1515671) (lf 954868679756505152) (lf 1153056760375722092) (lf 1515671)) (node (lf 4362592311) (lf 138550008184862) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1135023668020805708) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 6789140484234552836104) (lf 3375389) (lf 3375389))) (node (node (lf 3825524773) (lf 810733704497758236) (lf 3825524773) (lf 3825524773)) (node (lf 1035945575462789314) (lf 783720898397323308) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 1153035863212032012) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1153012773601722382) (lf 1106053)) (node (lf 3154485291) (lf 123154966773790) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 7896071249239915102252) (lf 4899512329) (lf 4899512329)) (node (lf 15638257865) (lf 1130511268139532302) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490069641) (lf 774708756574732316) (lf 1153022670682914852) (lf 13490069641)) (node (lf 31339638464533) (lf 117657408553038) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 963865983540903982) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 140748495478820) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 8707908139066776682552) (lf 1204243)) (node (lf 105565532897460) (lf 864776895597117468) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 900825483825446976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 140750776918086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8117414155484147122316) (lf 963880277192015939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 138550545121310) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 108862054031430) (lf 17248821471) (lf 17248821471)) (node (lf 3326257) (lf 8560172030501967134728) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 6789149498030877360148) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 819750799357165614) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249747652) (lf 954857684640317484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639757) (lf 1130504671472320532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932933) (lf 1008892084880957468) (lf 1153035864822644772) (lf 42333143932933)) (node (lf 134702859460757) (lf 810733698323562524) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 9371765743541136310324) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 1098969578946330662) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12147990677) (lf 963877534318641198) (lf 1153035866970128452) (lf 12147990677)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1144019866924728384) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 1130534363923857512) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 116561319460942) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 1144019866924613662) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 891797947497889800) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1153055654153191432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 13087408158) (lf 6789140491931134230550) (lf 11074183301)) (node (lf 7449468967) (lf 1008905282241953844) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 810743595673223214) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 828747553654112278) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 109964249595934) (lf 9076626837863919976486) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 7822194192156302082076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 9371864822732938641460) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310192311) (lf 1130534360702631992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238822162438) (lf 954863182198366262) (lf 9076843033735778336848) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 9371954881531346681884) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 954873077803106376) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 1130537662861443182) (lf 3195149) (lf 3195149))) (node (node (lf 3691372583) (lf 1008923977362178134) (lf 3691372583) (lf 3691372583)) (node (lf 7822338331541218279556) (lf 1008922871206674462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 140754333794312) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 1153012773467504652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 112159850332227) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 532527) (lf 138551351181376) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 7896071250339426730030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936145) (lf 1130504672546062372) (lf 17248936145) (lf 17248936145))) (node (node (lf 96216999387271) (lf 878297596391964716) (lf 7674728341350577111096) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667591) (lf 9371810780636921724982) (lf 7986667591) (lf 7986667591)) (node (lf 1040507) (lf 1130537660042870852) (lf 1040507) (lf 1040507))) (node (node (lf 12416360585) (lf 1008911876090257472) (lf 12416360585) (lf 12416360585)) (node (lf 4228309039) (lf 900815587817930782) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 9371954907919625748556) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 9002749773083725561864) (lf 3490077) (lf 3490077))) (node (node (lf 319497) (lf 918820095554846748) (lf 319497) (lf 319497)) (node (lf 1035945575395639430) (lf 7084360466799689891884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 1044920335097200652) (lf 7449927751) (lf 7449927751)) (node (lf 3195219) (lf 9076861010750892507148) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1153022669206519822) (lf 1597573)) (node (lf 11745452171) (lf 810742500590780460) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7527172396562072010796) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1130517865209397262) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 819740898585133084) (lf 7674737337554715590692) (lf 2885787659)) (node (lf 93089501971846011145191444) (lf 963886878154211412) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513262256791076936) (lf 8265096203806836424750) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007157) (lf 882796796832153638) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1144008871808360492) (lf 9076861034940148318264) (lf 12013707411)) (node (lf 516147) (lf 1135012669683138588) (lf 516147) (lf 516147)) (node (lf 794711) (lf 1135017070145634368) (lf 794711) (lf 794711)) (node (lf 9445881521099197104318) (lf 1062963871671484496) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286289) (lf 138551888470088) (lf 1286289) (lf 1286289)) (node (lf 1153027620231151800) (lf 100060793061406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 698136016694919176) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375413) (lf 8560181037701221892104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 8560117993903508357140) (lf 2483134469)) (node (lf 130304812884133) (lf 95667175931950) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 7896161321232462676012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676941) (lf 1130517865612050452) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743115) (lf 1144000075715338268) (lf 9076843009546522525732) (lf 95117487743115)) (node (lf 9002857885867424759956) (lf 918820090991067164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 8523800691) (lf 140754334040102) (lf 8523800691) (lf 8523800691))) (node (node (lf 14295670933) (lf 138551552753710) (lf 9076861041537218084932) (lf 14295670933)) (node (lf 2056371) (lf 963856087936253980) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 9371900858127027437632) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 1108013062084804712) (lf 3227907) (lf 3227907))) (node (node (lf 3557138469) (lf 16913031246) (lf 3557138469) (lf 3557138469)) (node (lf 97926090784102505085681668) (lf 1008916274136809502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1044920334828765192) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 6051207673089068548108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 95668451541038) (lf 8560027923010472411158) (lf 1543577607)) (node (lf 96218744414351) (lf 900819990696493110) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 1135006073821233198) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 1044920335768289302) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 13086867486) (lf 8560181054193896308774) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 9371720694350722990108) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 7896161325630509187124) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280234678) (lf 140754334187576) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429642887) (lf 1008906378532012067) (lf 9076897076931306881104) (lf 14429642887)) (node (lf 12685058221) (lf 819749693805658142) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 7896161336625625464904) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 1130538762775740532) (lf 3211535) (lf 3211535))) (node (node (lf 127005338427527) (lf 138553498271811) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 138552827101214) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1130484879725854732) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 8707691942095406694412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 116557896908867) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 3691421747) (lf 954873081829687368) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806791) (lf 7527172397661583638574) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248886993) (lf 1130512369127571492) (lf 17248886993) (lf 17248886993))) (node (node (lf 95667176464518) (lf 864785690750451747) (lf 9002893914660080746552) (lf 95667176464518)) (node (lf 3825655861) (lf 7822230220953321111580) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1135017069474545718) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 140754334285892) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 1144019869408149568) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 963865983540641822) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1144030862041055310) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 7674593206973476683784) (lf 3440927) (lf 3440927))) (node (node (lf 7046750217) (lf 1008892088102420508) (lf 7046750217) (lf 7046750217)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 6051198666989325418510) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 7305649321597894688782) (lf 548869)) (node (lf 7046897701) (lf 98965710602270) (lf 7046897701) (lf 7046897701)) (node (lf 7047028807) (lf 7822239236948668891180) (lf 7047028807) (lf 7047028807)) (node (lf 16040911047) (lf 1130485979371716622) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989884648439812) (lf 16912769168) (lf 7231952429390097743908) (lf 1188989884648439812)) (node (lf 12148170899) (lf 112159850348620) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 9371846805035894243374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140753462165712) (lf 1062939682415673380) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 114908697059465) (lf 918841537910636588) (lf 9002902921859335503928) (lf 114908697059465)) (node (lf 4362543157) (lf 7527091322972686172188) (lf 4362543157) (lf 4362543157)) (node (lf 122609976533143) (lf 8265096208204882935862) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513899808129212) (lf 1062958374113345606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 109956397858851) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 864790088797028382) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1135030265627541588) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 7231952413996934955016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3309933) (lf 9076861011850404134926) (lf 1204363)) (node (lf 3020251173) (lf 94567664304172) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035271) (lf 9371846803936382615596) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1130534357884059662) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 918841536836894748) (lf 9076689887159191650340) (lf 11476787339)) (node (lf 99517816152213) (lf 138552827576406) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 9371909855430677545006) (lf 15101206733) (lf 15101206733)) (node (lf 139104664461525) (lf 1130517866820010022) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465157) (lf 864786796906020910) (lf 8560181070686570725444) (lf 29139004465157)) (node (lf 1564861) (lf 7896107269240841109532) (lf 1564861) (lf 1564861)) (node (lf 794697) (lf 8265060184905422045248) (lf 794697) (lf 794697)) (node (lf 17249067233) (lf 1130537660848177232) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843393) (lf 963882483530252364) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 900825483422728222) (lf 680003) (lf 680003)) (node (lf 843811) (lf 1130493675550572552) (lf 843811) (lf 843811)) (node (lf 3359031) (lf 1153035862943596552) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 8560181044298291658772) (lf 9463472261)) (node (lf 1062944631225090188) (lf 1144009972528431150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1135024765384966188) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1071941933398343700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 95662008287262) (lf 1153056755543883812) (lf 95117487743109)) (node (lf 31339772796951) (lf 138548934328348) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 900818886755680308) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 936849887965347896) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 864790088998453300) (lf 9076734941847163109446) (lf 7822230220957683957892)) (node (lf 1548349) (lf 8265096193911231774748) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9371954901322555981888) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1130534364192292972) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 138552155930654) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1130534357481406472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 8560027917512914272268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 100066498052150) (lf 8560117995003019984918) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1008906381753581622) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1130537656955863062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43432789794827) (lf 123151745310750) (lf 8781695105466144456742) (lf 43432789794827)) (node (lf 135802505322663) (lf 7527055294175667142684) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364884) (lf 7379562420672666271798) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974953) (lf 1044942876092203076) (lf 974953) (lf 974953))) (node (node (lf 10134659209) (lf 900827140743299136) (lf 1153056760107286632) (lf 10134659209)) (node (lf 16980091037) (lf 954857684640038942) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1144052857240010824) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9002641686692668473352) (lf 3211543) (lf 3211543))) (node (node (lf 1035927981061849222) (lf 85771570888732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 6715398563727063498796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 828747552983023628) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 8560172032700990390284) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 9076536752677232869390) (lf 155659)) (node (lf 860169) (lf 9664315422) (lf 860169) (lf 860169)) (node (lf 57729796874309) (lf 7527136367765052981292) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 828747553117241358) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 139651064135806) (lf 8707691955289546227748) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 138552156487756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 1130537657895387172) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026940557) (lf 963877534184423468) (lf 8781587028970692018232) (lf 14026940557)) (node (lf 12416639157) (lf 8264961085922410414108) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 1135030263614275638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884496544902398014) (lf 1130537660177088582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85837127663780156267462668) (lf 954873077803057219) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 954862082686615582) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 9371954913417183887446) (lf 6510321745) (lf 6510321745)) (node (lf 3375405) (lf 1153022668803866632) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 138550009004076) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 1130493676355878932) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957888523) (lf 954870333855924252) (lf 8781587017975575740452) (lf 24740957888523)) (node (lf 134702591025317) (lf 139654889341054) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 819754093462863924) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980628) (lf 1130533259983028262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12147925139) (lf 107214061289518) (lf 8560226106682844512324) (lf 12147925139)) (node (lf 2056381) (lf 918820091125661724) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 963875879145553984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249050817) (lf 1062977065811017832) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 138552156905548) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 963875879145439262) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130504670667014152) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 1153049057083326472) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 85771571191836) (lf 1153049057888632852) (lf 10000375941)) (node (lf 1433647) (lf 98965710815284) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 7084360467899201519662) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 738675561106538518) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 105557613084702) (lf 8560118003799113007142) (lf 112711552868493)) (node (lf 65424633258007) (lf 7379472334386467536924) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433429) (lf 9371846808334429126708) (lf 7852433429) (lf 7852433429)) (node (lf 135805995245751) (lf 1062950677531951160) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 138551552802868) (lf 9076861042636729712710) (lf 47832447049751)) (node (lf 4094074925) (lf 1135024764311224348) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 7896125307828606435400) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1130538762238869612) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682161262724) (lf 138552693776468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 16912072734) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1130538755527983112) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 1153011673955860492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 109960827043907) (lf 8707908120375079010326) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 954868683783176256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 7527136368864564609070) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960209) (lf 1130494776941264932) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961448981879698046982) (lf 139646432993310) (lf 9076861025044543668262) (lf 9961448981879698046982)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 7896071254737473241142) (lf 1761367) (lf 1761367)) (node (lf 958521) (lf 1071964473856475204) (lf 958521) (lf 958521))) (node (node (lf 12416376969) (lf 963875879145463872) (lf 1153056760912593012) (lf 12416376969)) (node (lf 4362592303) (lf 1144008871808172062) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9371900864724097204300) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 7674584199774221926408) (lf 3391773) (lf 3391773))) (node (node (lf 2617548809) (lf 819740903752515612) (lf 2617548809) (lf 2617548809)) (node (lf 963880284776317062) (lf 7895990184446622285868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 891797947766325260) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 9003056020057410568204) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 7231952417295469838350) (lf 1138821)) (node (lf 11745468587) (lf 16912613406) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 891797947900542990) (lf 15638241481) (lf 15638241481))) (node (node (lf 900799099506311300) (lf 878296495806578716) (lf 7305793448880598712356) (lf 900799099506311300)) (node (lf 64325255864357) (lf 123154966773838) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 1008901980485697582) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 140754334023716) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 138550009159724) (lf 9003056044246666379320) (lf 1543675923)) (node (lf 499763) (lf 7822284264148849655836) (lf 499763) (lf 499763)) (node (lf 6510272597) (lf 7822320312737077985344) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099734106334) (lf 140754334302278) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559225) (lf 1144013269854748702) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 130852286586990) (lf 15101305041) (lf 15101305041)) (node (lf 3162419) (lf 9002893888271801679880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8560036929110215540756) (lf 2483101701)) (node (lf 95119232770189) (lf 864786795630952494) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 963864884029276204) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 1130511268542185492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 138549405122588) (lf 8707908128071660404772) (lf 42334217805837)) (node (lf 134702322458773) (lf 819740897712521244) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 7379562419573154644020) (lf 5839167571) (lf 5839167571)) (node (lf 9298262528114529304756) (lf 1130537658029604902) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295474325) (lf 1008901980485607470) (lf 9003056050843736145988) (lf 14295474325)) (node (lf 2056383) (lf 1135019266753003548) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 7896161332227578953792) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1099005862830047336) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 117660831105102) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 918844280247222302) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 1130512367248523272) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 6051171644292049518604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 94568939913260) (lf 7231862349700968775702) (lf 13221666949)) (node (lf 7449468943) (lf 138550545874996) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 7822230230848925761582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438094895) (lf 1130504671606538262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 112155286855710) (lf 1153022670817132582) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 7895981168451274506268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319301) (lf 1008905279020580916) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 1130537659237564472) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159251) (lf 954870335600754742) (lf 1153049061915164752) (lf 12282159251)) (node (lf 12953559213) (lf 1144052854287220764) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 963880277192065096) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1108016360619688046) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 138552827101251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 138552692867102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 698136016963354636) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 7231952416195958210572) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134610055) (lf 112163273441356) (lf 7231871364596804927524) (lf 10134610055)) (node (lf 532525) (lf 1144019868133081152) (lf 532525) (lf 532525)) (node (lf 8707854107422429315212) (lf 8265006131814288850990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248919785) (lf 882795697320525860) (lf 17248919785) (lf 17248919785))) (node (node (lf 783705509597364358) (lf 810742501865848876) (lf 8560172056890246201400) (lf 783705509597364358)) (node (lf 1515577) (lf 7379508363183486566428) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 900819986267308086) (lf 5839052823) (lf 5839052823)) (node (lf 2072827) (lf 1130538759554515012) (lf 2072827) (lf 2072827))) (node (node (lf 1515657) (lf 138551351337024) (lf 1515657) (lf 1515657)) (node (lf 4228309023) (lf 918829986595848222) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 963886874261880910) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 1153011673687425032) (lf 3522845) (lf 3522845))) (node (node (lf 860199) (lf 85771571281948) (lf 860199) (lf 860199)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1130531059214909452) (lf 7449927719) (lf 7449927719)) (node (lf 3277139) (lf 1153051256375050252) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 8560172033800502018062) (lf 1138823)) (node (lf 15772016811) (lf 819749699845537836) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 900814488709169196) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1044920335231418382) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 864776894858919964) (lf 8560181053094384680996) (lf 5033271307)) (node (lf 93091568025198314593337380) (lf 1008922874427998292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791060552) (lf 1135023666007539758) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852433461) (lf 1130511269750145062) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 1144021519279570988) (lf 1153052358839484472) (lf 7748434236364146507923)) (node (lf 1007679) (lf 9371810766343270563868) (lf 1007679) (lf 1007679)) (node (lf 712777) (lf 9371846814931498893376) (lf 712777) (lf 712777)) (node (lf 9408965512754617893054) (lf 1130533262801600592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581213) (lf 1144024264971190339) (lf 1581213) (lf 1581213)) (node (lf 1597507) (lf 963870381587218462) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1130481580922486792) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 1153030365385375752) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 130303739076749) (lf 954858788178526254) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 8265096202707324796972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906676909) (lf 1044920335634071572) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787531) (lf 1144021518205829148) (lf 1153049058962374692) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 85767141703708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 8265006135112823734324) (lf 16309199059) (lf 16309199059)) (node (lf 7986896983) (lf 882806692436803640) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516339626117) (lf 1144009973803499566) (lf 1153055658179723332) (lf 99516339626117)) (node (lf 1400987) (lf 1008892084881047580) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 1130538761970434152) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 139646433083459) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 138551887462430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 8559964867118130970636) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 95667175841838) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 131403384971431) (lf 918834389206007862) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 9371756733043346669614) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 1130531059885998102) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980976582794) (lf 116553870237726) (lf 8560226090190170095654) (lf 7527046286980976582794)) (node (lf 101717107859607) (lf 6641611578635998052380) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 8265105214304626065460) (lf 134705007206549) (lf 134705007206549)) (node (lf 1112522164304265398) (lf 891820488761327684) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 1008906378532118582) (lf 1153055658985029712) (lf 14429905047)) (node (lf 12685058205) (lf 864785690750451742) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1135023667752370248) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 140754334679156) (lf 3244303) (lf 3244303))) (node (node (lf 127005875298439) (lf 1144037459110920259) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834058006599) (lf 138553498271774) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 738675560435449868) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 9002839847275296391180) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 116561319952468) (lf 8707610890496253411364) (lf 13355901063)) (node (lf 3557187603) (lf 963880281084444744) (lf 3557187603) (lf 3557187603)) (node (lf 44535523106831) (lf 900815588220796974) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144976) (lf 936838892849070116) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 95667109314694) (lf 864785697394393132) (lf 9076680890955053170744) (lf 95667109314694)) (node (lf 4362543159) (lf 8264952078723155656732) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 9371846809433940754486) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 936857584546742342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 1144019866924638272) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 1008901980485435422) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 138553498271822) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 8560036922513145774088) (lf 3473695) (lf 3473695))) (node (node (lf 466981) (lf 138548935262236) (lf 466981) (lf 466981)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130534357749841932) (lf 16577798375) (lf 16577798375)) (node (lf 3178841) (lf 6051207674188580175886) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p33273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f401750ad88da0f5a235c46b08c215323e3c4ff0a99028e0c8804f01b5001685580a3252217240da860303ce186416287c72166082c84591f320b600147e2d0990ba63f12002c423000a42723e3c6030f8d3f1685a90ac9cff018493f42e585ca0b9c1a240a3814642aa002c5f90009028e85a80a28fa306d40f340a3a5221f4473f90b3077e426430083ab215a06d40f381e504160b141c3908b23e60b7482d84f9014539fe1df9099007239fc83d805f03f2422c94b92829d031d3c0434e7f8c021f1e0da929503cd0efe30084230327177c30c40a380ba3a0473f83a10072021c3a7874d107620e43e38765243a0efc1e081552162115426384cd022a3f14818804f056200bc0a380a303260d1294ac2e125294a6690e9297a44e021a94ac20b21154a4e3ec8659101e20ba3e8d09d0416422c3e8929183ea41ea002c061074613dc00283e48fa301841d181b50c0647cc0f3905b058a0b84859926709fa00163e887d7107220b43a68769010e00140aa528f84aa1962946c2e103cd4a2e34986ff0d5d42d633b90b4a5070e8401c83c1243a133494190b1056240c2944c17320614a1e3b7877aa50b087c1a25227a44e1f1a941c0390782487426390b10bba1b82940c60323e549fe1d185f909ea0f9293ec05702f149ee8da87d2a4f314f423752778b7e19a293ac5bf0d5d48761d085d709960f02289c3ab084a4872288c5110a76144a8e7c081239d49ce25e850ea4e31a4c2f485c6a4df05c4818526d899a0f02935d26902a91e261d48788a4d349843eb52678bf213f41f242f38c1601d41f942f185e20cc41795251808e040492852658bba1862931c0630136004a3afc8330ebd0fb61d583eca4c320b43b442c380f60fc215fc2c306520afa8d9c0812365497e09b856909cd330666083490696300292ec5370a620e2438d46b9836601440e446b38d7216c4359479190621e4292dc5ed03a1136626c854ca4b31a4c35852558d2617a43585153870e0baa811c5c5005d40668119018a03749548a992589fb7495c7ed86ed1fbd406680c86ed2035496692a910aa0471bc43779022a2a71bbc8a952578de21bbc7f752558de21bb488852538d264912928c0a101b9493e37c86f70e651b8634986b48dbb1b742dc86e083d318340f4524d8706471a925c3a90aba157c1ed524990961ed619287c30f69491e16b88450f5720dc3d552458c0a1c5436d52438db61b64174850c85c70b8c28652418142036a91fc1850302036a91ec4bf0d3548ee05080f8a47306dc10c802ea46f008c2e352358bf60f8e1d183e2a2431bb43789120a4670e8c03683e4a4630a141a2522f836a18242e3522d865a1532915c253147948a652b869f1541489e41d874e8f2720cc3c95225a4321fba911c7d110721d328f7c02123dd488610b8264a43f3b5c14a8e48a43b01341ec521b8b8e1bec34b854c8f0f06ac3c381be906b0d341c847458e8a20d27dcc3a1077d00f601e80451f71486641c87d0a42f14e42a58470a42b0e842e7840f077d484e355870481c7110c2a9845681bf037c00b80e2a42315941e28470a41f1be42c586d50e3548360bf837b01da0662905c6a70d42171a395c81710321efa383c6f9070a1624395871b0c0a0d6c2b087070c3a480a904c5890df21cac903c3850e3948162b58706a4071bdc38287070d26178c2e352018366012c2f582af039d47fe02b83d48e77004c39d8738a3fb188c22543f580fe0fd28fdc5910e2247e68bd881087eb0eac284860b07e947de1c5871ea3eb177c1e951f3836a0b7c0f344db87121c6226bc4d709b615328f8c58d0351029e053825d01ed47be01380f8a3db0a341a251eb8aca11d28f4c3ab084e18041f9471f8df21c7a8f3c3a90366016401751e5897a15328f1c42323b147862f2846907b51d8641d8760a3bf0d540d44e259c4e38942a651dd8bda01641eb47cd901e1f328edc42723b318048eb411d823a0d12055c1850155200e4168802815302a407c43ef87560fba8ebc3ab07e1473e1d591cea3970cac1354779a3961de28eac65104d5474e24491858e8e1dfa3f5d1850fd5474637c81e90c12183438f51cf8c1e0fc28e6c60d03cd472e4208810a39304c409d802ea38f085c13551c58aca13928e1c3ab07e947061d5860f07e946fe0da860f03d146f625e84eaa3771f243abc8330ead1f9e42087e68ec720b43b14825906620923d2c6930d5d1d2e3a587a4a37315841b091b78dee1c1a8dac83b0f8d46ce30781e6a3631dbc40947478e8e1faa3c3c7cd101e1e1a8d7c357233146b63e3883b100146ae3d088370ee11c6637c8718a353061407c51a786e60df4636483f907e21043ce51a5842e099a8d1c5ad0db5468630286daa33f0dfc5cd519d85ea0ce4137519b836e06e41a25199842e09228cbc307199d4656223854ca3271bdc1b2864d0e1146460378097002e03e28c7c36d103946363dd876f907a1dba3cfc83d0f3d462e1d683af0a9946261429187842e0d741a2481d84fa0b5a3c4c5e907b103f641c878881f703ec00f80fc8f831d2c3e047378e6e20742d551859062211a8c1c4bd09cd46063dc917f90821de28bec8490f0320643c0517b908220fa8bcc35d04891dd641f88410f711d263a48774a2ef05f42aa834d031545d60bf857b06e2065a8b9c44508dd45c6312833f0a99) (ReplayFast.packedGroup 6 0x26244c3873b0fe2126a95bc17724e220cc0b58005256e11fc85552b782ee355c95c84f7256d4ae60bb90aaa56f41743789054a147120423f90a2a56b13843c4527180ea0fba419c005106649c494f8401200d4a7e03a882ca4e34ad403a8089106605ac94f8005256649c420090a3214e120427c8a94a56b20cc9508833105a4ab60bb92aca53f17f494f52ada55a0012959c5ff253d4ab620092428dbf159436f84e70a8619ac23a46df8bfa1a4c36f86d90cb60e2440481b905d549c6200905890670014938807510654a8e22380aaa51739ec73e854ca33b0e1c8ce5271800a0fbc41952679f72167c1f15243a0f207cc84450aba156422290ac419081a426a909c44d093548262f883e2a3a308a41498798a31f114490a51718bca0f5a855c20d213d210623f847d201920f610681f320f920ee30481e4907310342009096906f1d8c00948338832100484f48318c1e0fca416c60107e5207e3069242903301bc8eb4817836a4742407c6fd22e120361d4928a90130ea493848078746499a3fdc6f724251c1e383920881c7124c071418b82fa062a0ccc17f033106fe0d581be831b05f40c6418f82fa063a1ddc3a107750ef61d083bc87870e841e147f985f2463a0cdc17f0335065e0bf819683af06b40eb43e587460f92386c6f50e191c4e37a87128e1f1bd438743e187460f82388c6f50e211f0e20990aa8f071f0c3c147778f861dda3f1c819102d1ede40c87e28e871edc3a147958f6e1e523a9c7b70ea51ebe40787ae8e83203c3a047d9901e1f623b5c80f0ed51d6640787588fc320c43f047a1906e1e823fac83d0fe91e6641e87988fbf20f43ef47f790821fda3d3c8410f4d1e6e416879a8e7f20b439f47f390661fca3d8c83b0f610a0e41d82828eab20ec3aa479790721e5a39ac8390e6916ae40f85aa8a5f203429747f7900e14ba3fac8090a5d12ee3fd84ba8f631fd425d47af8ff212ea3cdc7f709750c963d883248f331ebc19242838f320a0a3cbc79705051cfe3cd828280271cfc009473d8e7a004a39ac73500251d063a080128e871d0c00952918bf601b423f83e28e73019c39c42f387560bca73fc4091cfd0b0e1d582c2a4b706cc92d523d8df648f291ac06d246900f6020803ca3fb0eb48fe52058dee4812906c583241947fe1d491fea40f1be490351e1875247828fac3a923e9029e03c80a6823f060c08f469b8df61a6a111c1b704451c5e37c87168e371be438d471d8df21c720f2c1b503c9078e0da81e288970eb42254195830206520e8c1b303a1073e0d981ce839706cc0e541cd836607320f0c1b503c10f561d483d487b70ea41ed46258dfa1892382c6f70e091c0e37b87028e031bdc38043f387560fca147c1b9051d07260d981c88e131bdc38443d787520f5a1e9c3a907a5473603e91cca063182c818528180fa4a02907c389241d46fe04091bea3bb0ea48ee51938ad6464a946c06700da4002945c46507ad093625e850a848f091c195824c901710948eb47b38a5e0c943d9880aa513182c8eb527b80ea475a855c043215549b630391d6a4c749ec1f150ad8bca42b28c4c38723111ece40c87b2a3f701cc1f8508b888e11d216ec2dd068941ee302908a800b41ec0bb8004a39b06d417491cca3671cec3e950b3887e475a857c1b505c218340f143f1836a0fc2855c3a10b9e49b284ec3a32545136626e84d887830e841e0509986c20d12845c7150db107a603e81b505d207a27b7c5e325150b7e0da82de800b00141078f6ea0f70014378908aa0b706d417091b285bf0b7c8d947ad814a15321f8c60d2519079e04091c0800b42ac0f38601075600141fb87ad07e23dba3d6c1f50f591f1e28287c6a0630eac03f850907e51eb685581e70c020eac00283f70f5a41ea411c56509cd003e00780f087e301d41f847ad81020fc23c5c57923f5196630d86588ed320ec41141e7a13a001485587ad08120fec0f38f6f213241ec94f81ad00da17ec2fe85ff02de05d485790b320b640c427a811705a205543b4882d0f1609540eb475b90721d6a415c833105542c611885d308aa4a523d6d09d21164ab40f3c005215610241fd8f6f254242620a9c8410f5a0c92002c00502a601d47b780812521054e00281e702ee054a804c1170fb71334021812c82a7054c00247658d261b620a9c15320f607d47b7415383ce016c03e8079213a416c7b7900909ee4a2401a811702a6021a0f3c1e700e641ec0f9908a8e7317d424283e282a71d3441c87650ea61edc3ed874f10761ce41d183e502a60f842d380e70025079e845820b1edd00160028f6f2156079c7e2c3ab0c0210ac1f844ed836a46ca274c4e90a6613b20f3d0ab000a3dbc0bb81e681df17ec03681ad0746026c12992630e861d0439c87b7101e20ec3ed878d0eba0f940eb814f01dd0f661d483d883cf079c85884311f894ac61f192a581e21d7c3ea50b1a162422a0f3c1e725494abe2a1853d0a15079e84581e7255b07cc83d52ab850a0d5415c52a9a2a60e1c937c33904c9079e84e806b074606d430192a103ce4264162926ea54f171c10f865d04d549be27b929d24dd4a960b5905aa1631bac85986ef0bfe499485852a389ee0f92950c603253f10c40c9529d8086133408b83c102aa1f1494dc8390ec942b61d4805321594a5630d862ca507045c0aa50b58b76)) (q (ReplayFast.packedGroup 6 0x7840f2830f05de16ec0ab923888f3175c8a790b9218a03bc23c83fb080244f48ac84a923b911e6077900101de11e485c90c50bc2175c8a780ef021611fc7fa809b254a45a42fe8618a01b175c8a790b9218a012c07781050222042c81391591fea019c200847f201a4584852c5e1039940362f883e30f221f5489e87f3242647727ffd00d22c1175e0778479229e3ffc077808b217243140258f4f1e9a123c21a90590bc243bc0e785d703e644722ebcfff227a03bc1fb90b9218a4804156916b20a2175c021825d0f8a48649489001820a409a7ffc431214911e6088915884bb13341e040ef82d603bc7fa804704ba453c03a8fff22c210ac04b425d84ba03bc7fa804707ba14448008479107a43ba23cc1f308f140061fb907309ee409c03191b322c217c41f287d3236a498c8ac842f227a1f0c8005263a0e613dc8639026a36741cc27b902708664564863c47f152909760778ff5008e41cc037809707ee09748778069218e453c27b85fb07ca1f4c8da81f3223a05d482881eb1ffe43148b09201086245ac83b913ca18f10ac0fb916084bb01bc0778ff5008e02840da825d229e0eac30784ed005e07941c3828b02ee0bba12ec06f05e645a40778ff5008e025c1fb80a120e63d3c7a6806b09ee17d41f287d3236a3ffc8b0843120b2180c89e90c503ca17640228fb904ba113406e924106c6091284ec4f708020f92077c0ef204e427403780970096431485cc1ff08f14276077902700de42748a7842b0852458434181f705e643ba84ed07307ba13dc288909d214b3ffc8b0509d815a10c4219913d22b211cc2288a8aa01b1bb48b540efa01a41cc0b89051022e00ec23c808d01260fdc7a78f4d03fe43143789161085641648a780ef21dd416630185e120ab1f440f281cf23120732817c5ed039d403e1998248a01b05dc88e81ff218a012c04b807303e643ba805c5ed03993f1603a8fc4a00f045c04d803b074646cc6ac500580960722801c07523b140060b890509fff05dc378911c88f305dc88e447388e614d423c4ffd80864ae241dc6450d050bce131883a85d3400403982e905e6470480342f385d2400417983f7200a40342fa816b1ffe01ac27b8d590fae4984039817102ee3ff48019283058a0b343e8860d201d40161d1807307ee18243e882c502e205ac7fe8fff00d613dc94192610fae35642cf85f1253a402c21890049ab301ac84e42e982d605dc0b882f3012a400417480730c061f440028d5908fe2a5481783090616293c9558a6ca05f13dc82a4d5982d605dc0b882f3012a40041748073086210ac00290891ab240bc82c50978eee06326acc60303ca1f441c381b51ab140be37790a5218d35668179097099a356443d8a9309d2185c34992a6a0a70e041ce4791807e114424e4325846a1e44192449d89361fc43f791b52432499a174d05300ce001423f900100e60bcc1fb849d24c6042c7e3809b254a42e430481e50fa2093c078875f0faa0f8493f84f7217a0ba482e52a580ce1ce412b92a4a4c71274002905308fe2a5427b816b20b91276829800508fe019c17983f70be20f8c3ea87f3012a1272921c285057146ee30681e4a0a705dc82950ab851a48f2829d0532155428e10f85c6a0b347048514d59a0b2356454a50c78dd619c48635053a00201cc8e05001a0a640040f992a8931326248c750a98ba6026c01f8231017246ec7dc505385e6001404a817702d642a423f92ad20a542a617981770e7a10ac921449d893a147454a50a5a14a498c85452b9899a0ef295bc5610e014ab627b8a94a55305dc80152a18fee1db2934c55d09c9498e349907aa43b157c2375215a44a126a099c133023d463e01f918ea14f175c1e0505f864e0bd236fc6df01e140b602685df07ad26362ff861885e749c44c682f3008e05ac8168fff200e13dc0358171021605dc7fe883d2006400416485fb250649a41f2502da4e22634179804702d6042c0bb883d20be40b482950778086487282fd08920b241e4164825314ba4aa451c5053a0aa07cc829502d89ee29fa7dbc7d724c24a0a630c7610ecd26361798047021649c441e92ac930f32540a78c60907b01cc04b48398bfe1d92419c1b50c121f44017828b023d1cf641e908d03ee41d239ac59f1f711b7e3af873c85e71b7c0b5800510720bcc7db90051ffe114439a900709ee353c0b88ffd099a415c6ae473580ea20b4419900a85e7001436f883902d60bcc94f8171130e018c002902d212e3f0c81783a1007e026c2288117099a0ef43e287351306263482bc5651f7b13942a18470930f261c82c42f3800a1b7c41c816b05e63ef40bb902d21553ef67de905d20b2415c2f8847f00ce00fc931918ea05b11fc27b8d569ab313dc27c90a693131fcc3e442f3800a1b7c41c816b00ea0bcc418817102ee0bc46ac8063205a42f483e82d1131140b683b9087205a424c83a83a10b9e0b4482f507783f641dc81590830742173c166905f89f24a726acd05d20aa1ba482f4839907201d441692148dbf1b7c6ac900b02ee400c95081f3200135660bb86f1200520ce17986e7201d1b7e41980050dbe261e23f8d5714f6069428e8d588dbf4adc2ef929f009a0f641eb817102ee1134419816b000a41647e19089205e018c04d81170076261c85192a120f21b7c16482f1214e262627c8cf8930f) (ReplayFast.packedGroup 6 0x95c1298eb0a723152c2a085390a8e382c12a8e24a70f061407f53799bc6375c6ef8253045e23d29b9c183030a4dca9b3d379065a0cfc1248183030a4d9c11782311bbe4dce0e681b30b6600ba9b3c32d067e09249b9937926ce14e42a58477270e46a4482810927194e3e1b88390920b060c0c28905120e00ba9c6d38d08a6113c6f5538d9be21154771538b820a46a29c3c33f03060cd40c2826511ea4e24017890911824e1c48253899216241c461938781da384c22a8dd6a6cf0cb419f824926e6060c0c291e726ce4e169c0843127074e0c0f582011b514e0e73681f51b494e069c0820303ee39b29c0ce8303d63aa29b3c32d067e09240c28183075200bc2da93730a9614e41eb847526ce080c0f586731d514d9e0c2818323ce39b49be818503060ea401791e7066a4d9c704825311e94dfe08391a8a6fb04248d45379865a0cfc1249373030606147569379005e06cc9be5379865a0cfc12493731d5a4de49bec1eb1d0d4de62d981cca6eb041c07b53738a96060c29c8185036a00bc1d485b308ee4dcc6fc9375039a3a1a9bac3a91dd608b448384511e3a080c3398f2ea6e714e42a583a908ee4dcc117890726ea4de49bdc2031be94de629c854b075211dc117890726ea37ac22786731be14dd61d4845508a64dd477153778ce63b9a9bac3a90cea3be29b9c5b307524dcc118890708aa073473b5373839a377a47ac183030a23d4479802ea6e308bc6ef47fb8ace0d843fd41cb855e072a9b7c0b703194c8e318863d0b8d4b3e2498553016e06349679322a6db17942f184e28f7b1eac3de536b8dfa4da6311854ca6cf06dc0da8264a6cb128c1e4843ea6c7128c320856b097a0f149a784e322e6482a9b0c5790dea05f42aa87f4a6bf12f4272535d843a09aa991c55326454d6e31d862f0b8d4d6635186a90b8d4d5e2dc85ad0d694d5621f84370c02470a9a9c64108ed4b4e1bc92d2a6a346c42c8534f8c2a0f9c21a534d81a606529a5c5430a7a143a9a4c5790af62ed29a3c61f08954c9e1b3870484db15bc993426984da0ccc13453458c8211ba9a1c727267f198c99f53338daa4cca9a0c13709c94cfe1c5871ca67b1a7c6af533b8c1a078a99cc4c5023d4cde1ad91b6a66b14cc287533382be0bba998c37f0b0a1c42997c34f037a0c2415142b185621ac2924c6f50d8a09f4924870ea3ab03948ea532d8bce072a995c27d05fa0a7a994c1cb0bd6179c38452d38af24b4a993c367236d4c961908227053d4c8e2218458a64307648a9531f8c7e18ce31985c6a5ff15f497f531d86e61c3a980c36526014c660639318a637085c1c5826aa63302f401753178a7a11d23fec5e507b11d2e150874b0ff94c5635d814905e14c4e2a18474a62304f4273530f83a60b520cdc3770afe053c363819b05ae4c363d5877ca6031584980530b8bd20f5a984c60903c54c1e331838b04ce4c1603c826aa5b706ec96d53038982047a980c72d25e14bfe361870ea5fb090c97dc5e7039d4be609a82bca5ef12f428652f583aa0b52979c079005d4bc632191b6a5df1914976c0cf0491122e8c2848aa5d70dfc38792e9a2fa0662973c60b07d94b968db92e38c4e1162970c6570e211fae38887eb09154b7e19c8244a5bb0ccc12252db815a091a3dbc7b710914b661c1826aa5af1b2438752d586f24b4e362870ea5a304ac0c752cf8fc21dca966c60b24f54b2e2f581caa593112c2a652c789ce138c02b9170a58b01540e452c382921aec17752c18bc2072a16ec38705ba09ba95fc5e1257b012c0e6529f88564a7a84cc6b50d5e0a1484c52bb80f649b2853c4d3214d0bce03c82f2a57301440e652a98bda4aa288ec05522394ad62f6805920a94ab60f291890fa147ce03e91f2a52301542f582b7039d47f602983d4a2db17b402c83daa2c302948fe40ef81de4a448b0867122d94aae2df85af0d694aa602c83d8a3d3040c91d5169884220328acc5df085a20328a7c05725692036029880ca27b055427791c2a23b1784877c2ad039d431603f91d8a0a318049554ff5827a0af27d9c4450c493d3e14282ee8e731804211926481df45a40778fb30e724a448b090c520a23fd40288f4ea18b0fdc0778fb303ea080487790c50c0641ce2f08618a0a34a448b08031002a03bc7d981f504160804877911d218a180c940805900aa1f44839913d20a20b1402e8117010e1d3c3a691b52536055427792a922b247a427b914ea55303bc7d992632552453a955c42705854aa68ed915908a23ff2948c0ef041e3eca933c60f03c9498e2fa8061006611f4813d22307c51ce60778fb30e723d3e10090c48e7303bc7d98f4f223a1ce40fa90ee9e9f03bc1058fb28e7345a40778fb3041e1ce48b0926322b11ce60778fb31e9e3d3410791610bc241640e7805b010201e4156914f204e414420280350e72488e9118086a4c719f48b650b98bd6073a23cc285070e0bba077c479012a03ba806c5310a1d11e623c807521724314025900d039e45ae2d691d6a01b11e4806916b22c1484e2d681cca3670d748cc516b841a07dc88e90ef061e13b2806cfc508f1400606784729fff04f48c145d782b2047a23cc479021603ba23cd00d217243140258479039e0d742eb447988f242e486285eb1ffd175e8069199049211e48b090b9218a012c2eb81f721dd175e199833900e6))) (q (q (ReplayFast.packedGroup 6 0x6fc196833f049223d400d801d0d161ce61078f2e8d17080474385e10a960cfc19a81f504163ab4767860303ca1ce42e3862505e64a9a20ec059009a4e2474341bf91ea0cb419f82490a9614e4345841d0eb208c40df804d08ee1d5c048878526f22fac9c68a2497d710cc1018ee68f0b08c422a8a248eaf151c29c804d009213942a5847700961d64118875708aa30ac3c290a924da38e23c2c18115a20cb419d812b17f205dc15c4757809a08c49bc8757271a4e723abc20326ed06fe196833f049223d4345841d0eb22fac0df845526f219cc6ed41bf883a1a2c47a832d067e09243ac8beb185a49b46da8231006242a49bc8db100ae36840df87850eae47049be8d9ca383026c05c50a98a9614e41d883fb08ee3072616c8f50d161074196833f04921d645f5854b0a7242a41d8845508ee30b2854d3791b6210b46edc2031b7930b61fb88f50d161074196833f04921d645f5823126fa36744138ddb14492fae118832d067e09242a5853908ea36e42298a25022630b46ed83b117d610fa6edcdb1079a30ac0d28523185d30b660e92bb080236d25f5c6711ba106fe2ea81bb046206fc9c18203053618246de92651b911d662a585391b320134025804908ee4dc46ef82031bea19cc9c68ddb1bd614e42a384e5099a30aa20ec41d0d161f341078df50bfa37d447a801b003a0cb419f8249066a07d4100820b1bc6377c3ac81e50bc216fc95347cd830a03fc13181f51bc5107634588f5065a0cfc12487cd083a2fac616820f1c3e4e1c1318eb583ea3aa2616c20f185a3b9c02c8d9384023a0a616c3ff104d2fae5f5820f1e052fae2a585390c0e475c1fb842108ee2fac9be82311c2611542578a2497d7209c9b3441d8f9a30b46c9854b0a7211d43e68231010a1a2c47a832d067e0924512811317d608c4042841d183a3ad421f441d87ee107495d8f029d6b01640c280ff04c64e026c9c54b0a7211d43e68231010a0cb419f824907ba30b45f58405087a3072616c45317d7083c78c47cd84021f32414c40908363bfa407c18115a214e42a3939a8f9b1f34345880f046223d4196833f0492152c0c185390a8e06148f380550bc211dc1058829039613ac0fa8e9d1c623ad422a84d3185520a60fa8e988f9b082c3e6480f8ce23a523e6c68b0bfa08c447a832d067e09240f2880f0cba1f32413c4552151203e17980850ce60cb419f82490a9614e423a8113000a114c51247cd85e617f400e8183030a479c2f0922f0e72383c75f845521521e561fb86188e730cec2a383f127251a2e47a801b003a0cb419f82490a96150419a85390676151c4078beb04ce364c100820f04161d643458e8b1e661ce476947598676151c6ef8df51bce1ce62f0860307e24e5a345c5390a9623d42a08547101e0cfc19a8beb04ce364c100820f04161ce423b826b0062006c00e832d049208c43458c2d0eb211549c690511dbd1d6630185410a8e1d6475f8edf05be0fc428791c08eb308c45b1818115a205ec2e990b1104e20a43ac87cd0f2a0f0c7dc939f07ee475c6ca4c2d9dce115451281090d051a2e3458ee70ba642c422a83ff1207209c3e68fb88d1717d41d182310c36180c6168e711d7e17842e990b108aa171c41089030d161cda616c6030676151c94083f1185a17849cbc5c72727072c34d4c2d8a820f742a385151cee393c748845509fa30b239cc01b003a0cec2a380591bbe3a0c73886030bbe0fc42e3869b24ca1ce41fb842d1cf6498c0024d93867e0cd45f582670a7215042a58547101e23d400d801d065a092419d9393272e36641188d9307624de410181ff1b7a36b430185df25020fc42e38da31b9a1a6c9328739085a36d42868db909fa11f461b4d93a72e36641188d93065a0cfc12488f5066a2fac13593930062152c0bd81810a7211dc6d885d321621154413882915a22d8c3ac87cd0f2a0f0c9cfc55901ca093c05c82791852027c1b8834d0b0606643bd876f0fea13240c55397867e0cd45f5826b020a061419f833517d603e413553939b8a4e4c0ff81771da54e4e6e2804b1d154de69bc8059009a36929bccdb1009639da5f5d37917d64e4c6d29383041e07943018e82a7272fac9bc93830402080c0f286031b792fae9bc8beb1bbe080c0f58df5272a378a9bac18526e92fae29c854b11ea013423b832d067e09249bc939726e201349cf8e7708aa2fac12a93931cd94e7e026820303d64e7422a8ee7272a3a729cec08f14494e5e745820303d64e5a9ccc0ff1c494de647a804b26f24e646e2539b82561394615539983ea083c9cbceb11e664e5630181e4a6f314e42a581850306479c23b88f500960cb419f824926f236640fa8de303ca180c1078df4a6f30614118937908aa2fac9c980ff27214e4e5f58541066a0794306871f1866195c61453799b6207d474e81e50c064d9e1078ee691eb0cb419f824926e64d9c196833f0492060c19a818526f24dc448288f504d6099c0da802f07524e4c9c6810910b54e4e9b883a91bf23a1c775845110b63c7408393898402370247ad3710306061447a93891e8a095475681b5005e16ec0f2538991ea061407f8183030a4e440da802f07524e229b8d39326e237e29bcd367065a0cfc124854b03060cd429c818508ee0ea401781b504ce4e1c9c888f527264de46fc5393845a08c47435391a722) (ReplayFast.packedGroup 6 0x6140d991e7009611c401780b9017609940bd82b1272219ac1de8ea91c163a74201847f00ce1e421dec25303ee387a158c92d125e114423f8e1282f7378c6eb815188fe094c49740bba71600da05cc3ab006e37bc76f845110ee04141d58ea1067e0cd41328e1704a624b204ec1b3009600ba02fcea5006e060c29c8547030a017c04e81f703d607cc78c80051d8e06cc8f3804b223a48040178ee31c763c9427584d31266094c0828e1a813f19b4795409d867e0cd4082826480bf46a47528df1006e0cfc0c1832d066a06141328e1b04a6218442e802f0096090c002822d143500de6ed82b1013e02ec01b81bf0cee3caa01bc17b006e017c1588ddb013e02ec0df80b902a20ef42288def013a04921decedf08fa19ac777415182f600dc05c8ddb0562027c05d81bf0a96060c2a085390a8e06148f3866b02a211f41008e8a824b04946f740378306061401b91e7216902e60bd809f017237bc2028ddb037e0ac405d83bd0bea4dc21dec061204d02e61588ddb013e02ec02f8451017205ec76f8405037e19ac26440b982f6376c158809f017606fc19f8183065a06148f38243030a060c8f3854b0a8214e42a38677077a4a2c116882901710ef633b81850306479c20280b9045a3a5205cc18503060ea42a085391212307c01783cd0b3a30d42918c3880130fe401f849b0f221fc400487550171017e02f817b813e0ac46ed8ffd0175017e04f854b0306150429c8547030a017c20284111dbe479c0a8c2012515017e6ed81bf0562027c05d8183030a017c6f780610402377c8f390b51bd619ac24e812588fa37f204ec47f0f9a375a02fc2010066376c158809f0176152c2a085390a8e017c94580610416488c0a8405f80be376c158809f017604940c2818323ce3b7c6ca803302f607d41058ea11d86180c0f287d12502447412782c51cb2027471c412580660184911812483973bbc0e58e12824b376c02f82b1013e02ec0df820b0249072e1798e9c824b01840c2818323ce00cc0e583bd024a168491a83e30e6a3a722d0c47d08fe19ac2a5833f0a820cd429c8547030a099c9cc44d18a820cd433b866b0e3a3d4c41c8f56824b01840c2818323ce00cc0bd860303ca1f44940824f058a19ac264879108fa04947318d97013913269318eee877b018494b41cb80c206140c191e700663afc0fa8e9903963a0213cc47d0935072e8da87551f7247042cf8e0f07c60bcc23e8ed280bf00cc6ed81bf0562027c05d85db044a08b402f874f0e9a1d448da92190fe6082c0a8866b030a060c8f3937300aa09e424d847d1d863b7c71c81cb214e3c3213cceef024a3b4c85381cb1ea505462a585410a72151c9458e7100c24e0c94083f11c9e201c748405f9bb60ac404f80bb02a2018402f805d1d423964940818984163b0a0a8c033010d04967458ed3223a391a05dc54b0306060429c81851bea36f478c8f03006610141d18061017605441168e830366479c23884391dce2c844c18985015e00bc02a8e3f1d0246d439d8125077905466fa8dbd1e323c0c05d8061080a00cc2a58183030214e40c282011d0606cc8f3847108723b9c5908c1d130a00bc02a81c11c7e33140958087244e0ef205dc183030a114405d8ee6813f0ac44168dbd013e06140c180bba3ce364a04fc2b11bb620b478c8dbd030a060c1d587cf036a00bc018860f1dce10441008e8300aa38fc04f8e5d01760b1427640bb80ba045c043874d253644f204fc2df26cd027602e8117010e1d3c3a68751236a1d5494d87931f720ef405c80bb02aa054413c85a10b461344264812b013e02740c4857f06e21e5c3d9482d8f9e376c2a0854723c63b6c16f83f10a1e4d544164edb837e3ff433b820b1db53ff66e881be9d6b057c0bc4dd18cee37423e7c7cf1b52376c6dc8d991d6a06fc2a5833f03060cd429c8547030a07cc9c18dad23ce44742388db11b42139422884cd0cd6099c6e2825519151f3e75a8ddb030606140fa820b2706378c7528e9923ce00cc88e92a71d3a38c42288ffd0f9e05b43a98e5100ba021a9b8c66b1bf94a9e75284111d3942a67528e9d1cda11441168c1c9d6b0ac475a8dbc9bb742a415892a51b7a15042a381f50416376c7548ecb0c1e0b7c47a50a985624a94811833f066a3c0c85492a6a6cf082c76552a785624a946de90231e6637d40c28409185a03fc70f52a58cf206fa85ac033007237aa854d37d04d5408e33781be806f00dc0198dde9bb707d41058ea907e23b2a6e6c0b7143536962df864e985b026c24292a48563060c0c282b1041e36c48f386ff84063692158c1bf07621bc437686e7041e14e42a38dad1b9237446e685e31ede1a4c37f82b109c930ae30e922e97d713dc4cb48f58a1e470a40cc1c10485203e0c181850b86408a3acc46307ad1d5e0c1818521691a2e3018618883b0ec41fb880f0f0e3ee20dfc8f5065a0cfc124854b0a7206fc6fc841d08ee3bac3458dc100964dc474387570eb202443c28f1d0866080c797478588a228923accf070eb2388c9bf8f1d08a20fe460e47599e0e1d641fd811114451d667838f1d07f211fc60f4757837e0cb419f824911ea1074775868b1b82012c9b885390a9611dc6fc875724da02442148a2508a23c723abc1bf11ea1a2c6e0804b1d0e0cfc19a81eb04063ab4797860303ca10ac40c826a8d17)) (q (ReplayFast.packedGroup 6 0x7d475d4759a41a103e8c083908397072c01b8015067e103c19a826b0cf2060429c85470f0a06a425584a702ee1d623c2c1cb006e005419f840f066a09ac33c85390a8e044425484af0eb3017c0b9917109ca083c70f8f331dce38fc12b84cd082a32023abc08124cd1d3e4fb8a27016e2a1a0e5c40f0a820cfc19a803704d6072c03990af02261c7c3a78757146e09dc50d864314891d5e2a585410a72151c13a8a0914ee03b432b8e248e9f28f43a6c27514d9072e19f840f066a09ac0bb805f0226072a2d1c1810351072e0fa93911c163ac40e58ea4881f103c336866f0302150429c859d035200dc0448112881f00dc335806f00f2017c1dec1f5041e3aa2158c20b1d31017e01b8015067e0cb402f8d9d00f20ac41de8dd1056300dc02f8d9d00f2103c6d4405f806e017c6da80811b520ac4207c1f71b790ac601b805f1b6a020403f833501ca0cfc1328da904a61d340d68da31b32026c02d8015065a103c2ed82b10486168c0e7474d9b5207cc6d645a3852214e42a3911d055e36842738dc9099e045c01d8931083b20dc096440f806e017c6da8081067e005419683bd84920ac685293828397120451e40bb88c60922048c47f1479017e1ee80e5006e15042a3805f1b5201f46d1850d09ee02446dc8113218d024601b805f1b5201f46d184f70a82151c1ee850d1b320cfc196809104ae371433782491b8208c45b480ed186d024601b805f1b5201f46d185410a8e0f7428680e5067e0cd4048826b017613dc6cc833f065a09246e08231145619cc2578dbd080e308a05dc33f01ca0cd4337826a812300dc03e8da309ee15042a383dd0a1a02446e284851929024601b807d1b4613dc2a0854707ba143452086731b7a101c2578c8280bf0f74072803703a6020c0f9816d1b5900de0df803700be027c04840b98b6616d4017409f8bca013421787588123024405c80370176012c04f820d040605dc73840bb813e00dc0c18185005e08341d585410a72151c0b8816b02ee1394719850d1caa3afc76184cd09ee271a04fc03701761cd404f40bb812202e60d981b52701027e04f902300bd027e048805f006e06fc04f937f01223ccc19f833504d6387c12b80911e6637d402f8037067e0cb49ba926703ca387c7818757090a012c1218e83045a2fb204fcf331dce0cfc0c183350a72151c0c28ea904ce09549c081f30bce012c0e78ecb005e48041568f3709d638fc269893281234a9402fc05f0172027c0df405f806e017c0da873501220ac405d817b8806103c76f40bb8562024402f80b90c12079412780bb0ca200dc0da873503a605ec76f81cb0be2019c04d847f256105ee0c2818300be06d40bd802f0176152c29c80370e6a11c42288877012a26120bdc2b1012206fc02f8037036a1cd405c866b05e602ec025817b08a2463c3e487f30936080c704847f1cf50ac602f8037036a02e43048183030a0eac017809323ad05ee025817a812306fc02f854b0a7200dc0da873508e202e433582f301760cfc0c1832d030a3b9c228803f01220eac017804b0092090c7418e3f045a176420e840d1839024670f87351dce060c0c28f0307f211fc4d28d4b150e024401740bb817206fc05d866b1be902ee02f80b905e6375c01b81b50e6a37ac0c18185081e02ec025802f075637bc23f898b04f3025443d40bb8406377a05cc5a3006e017c0da8183030a02e478c80bb075600bc02581258406001205dc5a301723c64790803700be06d439a8ee31be2061477f83fd185a0ac470d40b9806e017c19f8335030a02e40258757077902e601b805f0b4602e42a58539036a1cd423881bf067e0cb412180bb024a183c3a6817b0f0a02448eb41258a9614e42388125185205ec228874c82f73b9c1018e76824b04940bd84510f0a024460e83f9081e3c0a0bdcedf08fa3bba05dc183030a00bc48285b30b82193c485868709261cb448a40b9844a02ec05c817a8177012c9b940b9836a1cd405d80b9081e37d41168e82817306d42a0854704f202e4307874d045a3a0c1068e7105be0fc447a42798e6a02ec13c874da6f6377a13cc22d08a23a0c745898904f1168e01b805f067e0cd40c28603077b079413582b1820a03e20bdcdf1045a001205dc2b11bd50026228800880bf017c8d4805f020a00da05cc54b0a8214e42a38def045a4a2a02fc0b9037e0ef405d8335067e099402f832d0172090c01b818102f616f44798899045a02dc73d892b1016485a0bdc05f017200dc39a85a307ee4e042a585410a72151c8ec817a8e6b060c0c283a9009a00ba2d1c0bb067e017c19680b9048600dc2a585410a72151c23893810b4610ac0bdc17b1d41168e9c0854b0a8214e42a391d9215205ee0f5928a817702e405d405f8172017c05dcde303d6377a02fc335067e02ec132854b02f60cb405c824300be00dc0df853908021cd423885a308a21d343a7822d183a02443c2474f9cda4a3470485fb08fe026c12992b08e9b060c0c2802f120a1d344d14735866a0cfc132840103060614026802f077a1cd23a6c22d08fe382239ad3851251168e73b8e131d3a08b423f825317d916861fc8ee6899329e44f980b7144505ee05d817a856308b473b417b867e02e40df854b0a720ea4238805f066a09940bd82b1077b4e4433593808173017c01b81bf0a960cfc0c183350a72) (q (ReplayFast.packedGroup 6 0x1f3c24287928f2b17fc2ed87948f9f082c70747938bea027c26881bf00be18cc3c98033006e016c81347938416379a319c1e30c66176c26881bf006e00540e78541066a151c335898d0cee072c38e830d0dba1e161f4850c83c7078c319c09f09a206fc02f803700fa05b415841e38cee134404f81bf00be078c3018784856307d415841e389a206fc01b8015214a176c0e78025013e017c19a833b0c660bbc3c9833f066a01e40f1866b04d518ce0d985db0676151c157869b0c6506fe02881be89a3027c6e882010cee3a52233c33f066a42bc98283f0801f003c0aa4427884e3c620dfc5e7047e073204fc16b02e2119c3e78177013e1344218842b100e01cc44c80730302061401b81bf247d201e2a085470a1a20b40f985470a7213940c181851c623a844038e9c89a305dc3e7809f0a820cd419d8547106e20f404b82eb00de01d4286882d03e63a8427b8e0b0bb60cfc1968335067609940ff8e6d039e0af434e8a6514820b3412b84d0905b07cc728409f905a027c41e80731133042c01b409f9d32027c41bc10b011200da416ce331caa060c2a085390a8e0614218842b09ca3afc2868ec3100f133427b89c713860234017409f9caa01a40d68e330a82151c04b806f00ea383c2868ec309ee17ec403809f215a3b1c6f38401200d201e71985390a8e139475f84cd07f63572233c4670f9f005402380368e6b018c94144678e6a05dc765846703e63aa239ac17708ce08340fb8e9888cf060c0c281b500e61cd401780370756042c233874f886a025a233c467247d1ce612d8485130e2de22d0c4d31925109e2d08f028173060c0c280b8837f191406c409d89fa3252045c09d01163c742138dc108523c1c2198f2f0be20fdc0df87c52432356473086f102de3b3a0dfc09d01163c742138dc108663cbc39c8eeb037e3a1c2ec804507ee097472181750e9d109e40381bf884e005402881be884f109c94887cf1e5e022c78e84270e72151c29c84e50bc20cb40e782af1d9e1bac7a686930d5e19f48db442781163c7404e87cf1e5e10cc6e084271e0e018439c8eeb00720fdc94c8f488f9f1f3c1078dc124021d3a39cc08b1e3a02742178dc1085a1ce23e7c6ed1e911d3e3788ece813b1d3c04e87cf1cc201c403f882c8f9f022c78e87cf1b82044404e8075106e3c1c0a48ead0a820cd419d854702ee143476782eb09ee0b2453248378e9e02740408073105b3c1c2048dc08e9f1d3c775809d00b6022c78e87cf1b8201bc039807500e204447118ead1e0e398444c8171035a17ec6fc90071c851f3e1078f2f0e9e3bac04e801501163c748ac833f065a092410090a51d0d1d3e04e805b002a1d3c3e780731b82083c100820b1e5e3a1c76785e1106e073a3e7cead105a3ab43a7809d067e150419a854700de01d40388e2304ca3c1c730850d04a613dc641474f8e9e10546e0474f813a01d41fd8f06813b06fc0458f1d021e1d3c797809d008e01446e082091d0d02763a78f2f013a3c1c1d58183030a1f3c0178ead036607c4743489980a6119491f409d8e9e3cbc0458f1d10c2119477583fd07ba1d3c797833f065a06042a08547030a083c6e0804701b205ac1228e610a1a2fac04e4861867e0cb40c0818501b6037c02882448e9f06fc0458f1d0e9e476c783810f2352388c24286731e8920a61ff83e28e9f022c78e874f1b82476c783803722b23bac1ff810f14f51d3e0df8151821a011c04b408b891e20a43a78df901160cfc196824502160542414cdc10116201e1008e868f9f060c0c281b5010200ba0a8c54b030214e40c280df01b2014c237408b8e9e37e4247854b030614e40c28051100e3ab404591e708de48fc0a88101105905463a78df9030a01440c1808b036600bc1d58f07100e3ab419f83351c4609940a8408b81162264730408b90c23c1c41488071d5a0cfc19a81490f9e388c23f8265011648aa3e7c06f0f9d22664038ead00e220b2045c33f066a039423f8253010609940458c7e90c301d43e7cdc1100e1f3a414c82908363702414c82900ea100478348298e9e37e402881b3030606148f38861005d201e0c18185100e20a46e08073013a479c430c3ab1dd60fe47834829900e060c0c2840508223c1c775808123cd201e3a78df900a2201c03c8073010201f47118dc11e0e11fc41485e1039e21841058ece90c3398478385410a72151c88e82af1c863d24273850d09ee133c6bb4837807244741578e431e924a5c85348298e723702403c74f1bf201440d98183030a00bc1d58f07100e388c23f898b030a060c0d9874f1bf20144017854b0756123c7838e2308fe14e48f3846f247e042c6e0820b1d9e0fc40778829250210e2414c3ab1e0e15042a385151cc213f44db48078e9e37e40c28051091e14e42a5818323ce11bc081923e8e9f02b43a78e231052201c416c1f51b8120a67568079006d201e3a78e23015a01bc0df409d8306061404e474f815a1d3c6e0880708fe3c1c03a81be900f201c75680e5091e152c29c80ad08ea0cfc1968181066a0924132825315d2322405b8bec900f1d3c6e080ad00e606fa3a7c0e5091e152c29c80ad08ea0cfc1968181010a1f3c01b8249022602043a78f068f9f07d475647cd855a139a3d9c3f7010d1d3e23f874e8f2f16140cc41cb839600dc03c806f00be0ef43c9c6770f0b) (ReplayFast.packedGroup 6 0xdfc3cb52e987a205148e252e1a4c6012c15c52dd87ce10f296bc5e10bba0afa967c3730b020e443ba92d4a587074c95cc65101ca09a295ac4bd25630f148e241c7838e0afa953cd9d0e214a960db81b504cd4a6610e80f8a51b0d7c6d4814324094a16998837f0b0a4ba2933c26b04ce01e491d5263857247e40e6525b8dfa4a1291bc4bd0aca0f14271522da45601f413242cf86f2161441682cf032d377e37d8ddea45709ac13286090fa147962b291e4827f15b41af813ea44f483469852238d26468c3575217898a1532902d1f925720ae2745c58506fe45fc8bd8e8aa3f30ae42f582bca3c70aec2f38e1aa3ab212438951c18ad61904384519fa2f620b212cc37522f61e9c12c8152a27b159423751218c161b6a863c60d0db542d61428bea9ddf0e1477746318cb618c2857c53109c942b62a2853709c930d63218c34a15346341c847eb8b021faa853c06f00e60992851c15b2641427619c82a9048940b696e839ca04f0e0c397839c9e670d740e08f32a0471c941ce500b86ba1aa43248702a00f082c10781f5219d3dee0f98f7a9b5b3ebc1018f769a1b1b0c68641e383c636f41068dac9ffb151c2a0850c9dd70dfc7754f579f0a07dc7d74f53850a0baa158c2b1048536be6d7820d1b7d3d3636289c29da73b4c7c24f498bfe1b6a07bc06f012e005c07b4e918afe0dfc414814f1d213d161be92fe9e7b0a9c1a24f37a1ae3e1410290849e67011c1214eeb842e09948d280e50ca23bac3cb4f2f87063bba792cde71e43180c1334f1d83861d42786d30926761c62783c07323753c0e13582650c123bfe03987d09ddf1ca41ce4eeba2fa4cc275fc38b1d7d3b7e2659100991318fc6444da98ad236a276dd33b237e078403e85109da73ddc0f88fae9d9f1b5438f4ecb842e0d843218709055e0912763c6bb10591c361a6834b15b1096612c870c8c6318c47d94ec38a624cfa75fc6670cca384a75dc645048d3ac63dc917f241a3602756d18b24053aa632092048de718443794ea58e422d52750c58125c13a7602984e49b3b36744254e9989da144274ac15d07d21442748d17d032d3a2e41692c3032d3a1e0dc8e169d07085c1c58663063a379c30691a49d034cc48ea87969cf7115487a4e778a624c5a738c331057139b63e78d9c9cc701bc04b4e0b81ae382a190c4bd24bd0966190825905a939860c18287230d39760e08139057d04fe09f934c9cb30c045874e55894620ea728c3c526bd393e35782bc9c8f15946e44e43878a11ca71fc2bf126213a271dd181033138e61ae8339054e090a719c33906560cfc6fe4e3186720cac15d4e25825e00ba711c2890d35387e1448e1b85760af402a81cc9c2f0a1c0174e1386ba461c8cd82890b8d383e2b283c51926138a705c56d032938260df82c09b431b4c6d04de784ce379c1354dfda336428c1a24df986e20db45d04de386de378a6f8c07b087537ae03c83f09bcf01e43e84de386da319a6efc2890689376e1d483ab0869092e12582c09b6b0d746da4dd78386091a6e8c05307b51a5e34b85c69b930f142374dc58382091a6e0c3c509d136d612282a5854a0d126d4c1430329368e33385c69b431b342e34d9d8f820e426ccc69d09d1365e1b881989b2b19947d94d938436189264ac14f0afe065a649c54308dd092e19c824a99130d740e18c35842e0912616c65d0cc2171a3c8c3f90f211e2e37a878a922b15ac48a4c2386a64b3a213c34f264905ee0bd842697d70e249994a23897a4d024e3c56b26a5270e2c292ea93470d7c97c4989880a498a4c3c06b21390976021825c8f5f0e9c3d7479b874e1e6a3d8c3a70f6112ee1d384ba8e7f06c439f428383620a0a482c353120920b62c2882c90530de4414463380ea18ca4c1c5e1039d196624285f504ae1962499c6e7224124c602c900a925f15bc993492b886240b2418c081106124a602c925a922b1bdc231845d245a46da484c37f22fe45ec2c2882d032e1aec0a4850e920b156c9b748998ab60e448c6936e828305040ca483784ae4cc2416c37f0e1d20a62be92d6900f157c253859c8f9f16148bf917b032e0b3438747958e52481a20ec09b007610723c9c379233d1d7e8fc870e8ebb110c2ab852e8eab099c13580a125e51d461ae92df05751bfe322824888d31934902431d8716198c38c42db88be11a42a642d985b60c7416c46338852054211ec5e7047a07322d3c0730c1a4ad204fc183030a027a268c01523ad119e03b80fe8843108477f840d1dbd10861fd84011dc50ef60b5850e82f705ec77f83fd1dc50ac632280da8313009491b409f83660144017409d8daa1452045c421010f118c8ee405f811600ce0c4805f077a021c0df80370102062402f8087037e00dc0f183bd00f201f419f8541066a151c1078f031cba387c04f803308ce09ac79985151e7a095c04e409f9e06121423f8f330cde3c62043c20f1b25017e0c4809f00be36f40df86fe806718740c4833b0a8e0ef430481e323e6083c1008f031c3e397474183a300c2179c0df80371bea009400a8033013648bc0e781cd055a0abc1128e3f0d36045c857824f01e21d743af87550e761f543a891c10b4e20a4043844d1dce0fdc8ee41e3841e4d9a0c4c66b09a206fc04f805f0c6606241058ed28313027c26881bf00be18cc01b82b1010206240f1879500f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c02a2cc35b0e5e3aa27d9c38b0e3121362aa855113f22134428945f28b2149c28e89f326c627ea31ac6351f65523632386a70e11522e1bf92fea9130d249d0548781da122aa42c35103154d062b49340a8fb0d34a3e4d95843e3652750c37d1d414a9619f805f0c4e0cb41244755a54a1d52924c379249112761fc849ca53b0e8494e4133879a04cc0174f87869a3e1a86fc20303d6437a78ec5dd1e39520e15d914f057152061a9818ca8ff0c9c177547d86a63062a3dc01f002a0382854c52315813e1e854818c8baf04bc2eb4f7b9ef643240fa8f869ef7082c7bd54798bd20f6aa3bc5790af6286241ac371106950aea158a04a8eb204c2c85473803e005406c47798ef21642a38c60f0b8d51be27384e50d5a51b602983d69ba30dfc3c5446d88da3742a35d1cd0a150886110862487e716b41f95469a7fa21223afc75f0b21519e2bc931ca8cb0cc419382baa8a706cca2954638ade1c2242ec85704e22172a30c3730f15517e2aa89fea8bb0ce41428de69b530d7c6d452df81b6070496f935282671304099545b8982058aa2cc5550aa627d291ec289247922661a98898a8af190c9794daf9b5e082c1078ecc9cbb0d740e08e5d213a0ae2a2ac34d0319514e0db8244a8a3154c2a88c8aa89f179c327544da55211ca2ebc4c50bad228e29388a29643149c5904ae58a4e2b92a25c5530aa22a22a24c7491209511e3018682a88b057c7a94feb845e08b47f55443a82e1a0a93ac5e324ea193aa20c5dd0bc20aeaa1fc5df07b12c363628b0ca87b14742918bd2a13b0d7484e500786c24d643844f8ba00e3e2c0fb820d1ef13e2e8038f7f03e63e2aa1dc56b08dd36962d88da4a87315b42375437a8264e3aa1aca0313ce241450654338a4e3462a18c5271ac550be5d48b5f120a2ae2064c0c9005d04ce1438132a85b179c95e45d7850e175aa15ca35192a2902a14c5550aa62cdaa13ca0304ee282291ec6a524795096198923ca847154c547542184ea28e2a0fc4c30d96143aa0ec5550aa22d2273dce7b2219506e293851d164d50663b78904a82f17941e94dd18bca3742a0ac331064e0b02712c0491c492e661858b9890c3218401b5413869a0d2c56d541180ea503e02580968ef31de40cb4e3b86e238eaa06ca0d016e279a155c04b1cc50a9615582a4a81717a4357540986720cac160475186ba070c2ee82450ea20ce40b982c0a80f14742918d36a8070a1ca0154058bce0afaa01c12f023d500603b80791ea5497e2b4835f1b52050c92f84e50d5a20329f2c52714714f8e9f293e2a7ff154c6944e17a336385c1a253fd8fc616429fdc5230a4e29f29f1d3e3146d4fe62dc85ad0d5d4fde03b806f02f14fd62918bd6a7e7280c1398a04a7e315ec1b893ef8b221de40cc53ed86da0b529f5c40f03312e661818b98a5eb149c2918d1686eb0dd497a4bc38a462f0a9f4c27504ee2d629f3c2bd0d26393e8fc8e4ea7cb09d413b8a1aa7c709c45104e81a2f645fc10b83871d01051e0108015028d4f862e185b30d694f7e1b9837117c14f7603e850ca7b724c499693d98d7211ca9cdc5392736017a9ebc56724161c129dec69f2779085613e8214a7ab48ec0ca53d38bd61ac29dcd3b919c1288e2b48a22814f029c1725025a04a1bc480e53a7a74e33829e8c017002a03e29e7c1cf004216c414753cd8b161c7234bd18b0d2e1532370c6e10e354f2e188839ca7931a6414742d786ee0b5a9e3c567236d4b461a8855925a14f160be817f15894dfe9bf88428d93053c3644e0b86c6382a0a0c56906c603440a053c386a24c3a9c3c387270d4b56965932d0e0514ae13e93bc85430d241504259a2f6096429592d4a783130c2a6521b8c16486a961c7130f2e4b0c16a4215842a0d3c3cc446986ca11a23dec27d06da4c343de82d4a77f17a435a53bd86a24ef284cc5e921314ef69ba937aa777495427353b98d3e361a34ac6950d614ede36a9272a76b32cc9d9c34d261a4ec63629332a75f0a34176429f84fa0a7a953c373254d34363628d0c804f009c00c80daa75b45fc8bd8e80a7570d249d1425984fa09629d4c76f26f54e9e17c8d0ea6eb04ac9ba53a5808e036a12cc6f50d8a09629d1c37327430c1c1c8539f8f7245ec97f530f8d8a4c3a3fcc1490d761fe24e3c3a9075a4c144e3530f86f20bf413e817f0b0a20b44e19249108a039410987ab261e09929cec6930db54e6e3139336a7330d6c3824ecf87123b3a9cbc6010b8d4e1634e9384a727483461c52478d764c3a364c3790d92491c41447438246049c3a1539183b209929c6c28b06894e2e0288982a713499c8cc5387a2fe45ec74583391d014e160dd829ea70717841234e438946390a9c0d2b10a8648429bfc79f053d4df635d9272a6f70d442ac812b03154c361b683909d030dfc7404c9586ee3252817c5ad0d611e86104911a8ee30164817429d8ee21e8414e42d7829e15fc16b930d032d4de62ee86b0860b4de4659830519e14de617d82ff197d4dde1c1839ca6eb46ac1505373849209149b8c05121714d9e39e936726df080c1008f8aa6cf07fc39e535380a2013c15c534d8d8a1b1c6c75333a33e1ee26d1c6651b454c9e15e805505754c960c89204a62f007c00a80dca60b00ac00e80d88f9f0de43e7876ca5f316141bf8196a5e70d8435585670e114bae1bf87ce8f2f) (ReplayFast.packedGroup 6 0x31ae30a85c6807f00fc6354d598cee3cb227bc1bf0cee3812165c44f08a239140df8ddc855b0b2c6ac8ee907ba13dc21d808b0a6e1bdc2a287cd09c63cec99e86ef09961b946648ecd1e7e0ab407e8e409ab313dc1ee86fb0a7e1be42a286ed0dce1f346e58f5d03fa207c75b45cd841e370a27bc7cd059614dc2a284e30b9a3ba479d84f70dde3b3227bc4cb07ba14fc37b854502de143472f84f71b09173604585f10b9a1bb477a8e491ab2399c0b794d09c93022c3e991b504ba39240ba820d1dad1f362f587cc81fb3ba48568eab00da17ec29b86f70df2151409084d320ee13ac3e280fd24323b6491992350c0a13bc79a86dd058a075c32b8d8aa15b1bec37c8f5f8c1a0b8436d4ed98df61be436c86db09de0b849198eaa9cb7015487747399e861b8c7af42cb8e7212bc72d86e50596396c35d85e10f9a1bac73f87d3236a022c77a8ed71db24474839c4cd1c913b66a4e86791cad396e1658e5b07ba1bec29f86f90a8a3bdc40f81f51d3d396e2a285370bc21f3427182cb07ba1bf437d853f0df206cc72d85ff103e171c76c81f51d6d3b66265887e9cb719f47b04e579e961b9407747cd8df61bdc94890ad0d5d1ce6165867d20e6180c37fc1f51d790b2e33c94b50bc20f7437e83410df614fc19b8545009610cc95f8673021a0aac04b8071281e09bc0c485ff0e7104361a0832f0219022e1fb87cd1cae0b2c8ee808b08ee19f4a58447788ee10141ff8ee488ef36ec1fc8db281171f341fb82cb23ba022c72b8db729723b82165ce570f9a022c1fb82cb25521bfc176c5490a6e11c40df846e85970b2c72b8055027a260a165ce570a6e151423b938b1cb645642738e5707ee178430c85fd0bfe180c3e6808b0a7e0cdc19e8545055e0bb42858ed91e220b2c7624ed9881210046dd4e5b9cae11dc0df87cd0116152429b846f0dff19f4a5944778a9214dc37f893108e219e423b46ff86820cbc37f4e579cae1f3404594bb1b7d395e3e6808b083e101c6db47cd8116012c3e689830ee2395c76c8f04821b043412447cd866e49c4037807100e6009404586fd06821bec19e81b30112395c70c8ea31cb61f3478285e10b8e09942ff825305ea3c441688a348f9b49c404580731d4607ec3e64e57880e395a3e6c08b07ee14dc2a28ed929564aa490087cc9caf49c419b806f0a7e01c4039808b0682151413294e129c617fc2fe87398a2a05dc19b833d05ea1ce472981f31cad1ce639c8e0d03e6384239cc7391d363ae475984fd059a095c63247398e7207cc76a54e382ee3aac0f98ecca9c349c401286fd0df606cc2e885c70bc20fec774527180960fdc04b811107ee012c04b808b06820cbca718115822a10341fd8f00822b3b842008ee481170fdca70808b009601d4a0883ab068215240d981150c66041c055802f2952175c93854a986820cbc0e481cf0bce092208ac3f7022a538404594e529520fdca70808b28220d0419794e2a9cb5044a6a8341065e3ba4a71c93125de4772a70c11529aa107c77494dfa9aa06cc2f6947129bb07d475554db8dd21b8c76094bd1de953667ac86e31ea9022e08a8db307ee53546df84191b7624c42f68341065e022ca6bc80d049138960fb8daa822b104c08a441d87560d042a4832f036618cc0558249005e175c0e44115a9aa0fdc20a8dbf00ea45aca6a84151b7e0fdc03a804b28220eac0d99471039e3aac032840d1e3501960d6829107420d042a48107021a38846fb80ab00ca00bc71281151c82133420e54d5836617849cb54d38cea3c5aa68c6f10dda3b5aa67d22f0d0542ce247860f010242caa38c6fd0df60eaca3854cd8cea3752131c6090dfa1be423f866904c6367aa65c60d0dd63cfaa64c3ab0dfa15241a1853f0a6e06cc3738eb9243617aca63c6ed1d6d448637d86f9224153163768dcaa9871bb478754c18dc63ca2a5fcf0f0dc63c42a5ec6fb0dee0abc9e954bb88123c12a5cc4111e0252de33e8f16a96b19f46ea53978dfa1bec1d5939698d711547dc42cb86820cdc13386f91d463c2c165825518ca1b0c63554b39e2e52c677e83ff1ba9256e4b286c312b552bea578db308123b82a57c3fb082a36da7a4c6fb0df23d22a56c50d0db952ae2038ec4a953104c20c8ee49db3101c2098ee08ba31bf437d81b3075217b42e343bb8ba2132c22783ba8b9f1bc43738ed88b9b173c2e68ef4a94f4aa4250916ca947129c25886750ce6037c7f994a30962129c06f94a70cea3da2a53d4a70cea12c425380df03ee3f52a53c4ab0962129c06f8675281e080c7e7540f80e6503aa52c5e92305528e25384b10cea19cc06f820f1fe500061fc844f0ba60f8c0008fb8a3ab16141be920d0cae1e048ea54a1895219143424ebf8df23afaa4fc3012619527601c85d307810f0e2ec83c2a9330abc9b85497a92e52647cf549b86760cd41754f379e6e07e40f68f76a927524c8a4840d2259526620a912ca92f0fec2048f98a9270f742009492a46717ec919490388aa00fc48190b0a92b1034200912ca92744d41fd91489dbf3b7c8914d9d9b3a4c72a34c57928d24c72a48c5430a6a138a868c58725ed41fe29d859c9f0341fc7b98f8d03da3e0283fd0d1040a07e483f50d1a11e07bc868475f8af21d7a3c3c56509c50f0e3c383c2a05b0d5c81651838aba460aa47c285061e3fd2a2fc6410e42)) (q (ReplayFast.packedGroup 6 0x3be00080619e0a01841068ec480c30004a5e94c280b707dc751400380b601841d58009091e0bb437d81b30f9a1bb43738f4b1eba000c305931e80c3016c1d58009091e0bb404586fd06821bec19b81b31e623ba46df81bf0bce37dca3885c708a23aac3038f3504ce095463e80951475016e1d5800901161bf437d81b300b601840778ee91e6a181c2e385eb1e760eec3e5876302d605c40bb8e5f1c823b3414c900881df03bc0bb86f11d8103be0d980ef28e217ac004844f091e0bb404585370a8a138c3768f5505e638a44138e01021605c48398a8881df002431383ab091e1bf437d81b30d06181c2e385eb03ee531a030c05b07561bf437d81b31b7e371c30385c70bd6531202dc6270ca2002401fc48f0d050026000800900b6189c03080ef01fa3c1401f8dbe81fb53546db8433257e19cc086806780ce3c2a077c0610012000407780fd1e0904062f785fd0bfe180c7858f111d46186c34681ad0e6d03f600094b681e33b1430181f91d4503be03094d5010a36bc0fa80ef1d5501860308009041e0004078803f299a371a078d4d31e15019e025865101160d0419b940f1cc63a8c70c826f04b628e2030c00900b6189c0308067009601d42149411020e043420e83f30399019e033820f1b6503be29f85450c1e13b404082df05c223d2033c00900c2016c2e5808b120601941078d9b2932372c3718dcf03ee416c6d540658c2236ba030c001041a07dc1078ec51d4636dc8fd9201297d016e000805b1e1219ec78b405b83660eaca6a805b1dd23cc42f394711d5607d46df804b00ea10a4a088065039d016e0d9805b28e2179c8e784290b99016e0fb820f1b5600fe2148111282100260008f0129aa3c6c01f80011e02535478d83ab0dfa15241a1853f0a6e06cc2f5921b297a3ca43748ec880071bf437b944e8003000415680031e36002401fcf27041e08340fb8dbb1d923a9c8fd94c08013083c1068dbb24023b22001c2ad000235642f0800100b60ab404586fd06821bec19b85370a8a06cc78f80031e4617d430d80090b8e17fc3018f291d4e00fc6f9826704aa07d40f98dbb1d920f84900911d1c3a3c9c71e84eb090a168201fc1ad0ba60e8c01f87c524321cdc35f9232801300748528001055a000c02d8341065e14dc37b854504920024764911d293238f42758f2709a6273a004c02506820cdc10581f31b763a9c1f0826b2729000e00082ad0ce23cb2000c05b01160024001866b0ce2018422780011c5a0bcc37f8ebd1baa07cc0bb8edc80c319c47a8400380b6000c227845100c23cc40df8df680c3002402d800308a201840df866d1c09018602d8003089e173410681f71da23abc8fd920101de1b8c7a5400380120ab4176808b00c2000c0df8df701fa098c6ec400380c2002402d82ad07ba022c1f18f311bee000471082f31d5607d46df8101086a0aaa000c5d300ce11fc24d849d0fe21fbc0018769236a48643ad800101e21694138862c87c70024030808b04c60f8c23f92151bb90f8e165820f041a367c70891fb240238ac3718e2884c70ab41ee82f304c601440fb820f1b5601bc080874e84c707dc6f240fd87ba13da030c06100b60f8c0568009055a0bb4045868901fa083c8c7820d03ee1f243f9849b093e1634927873905e618241318e111dfe012c18694a88e730e6c74d40fd815a0d0419782490df61be47988e210ba600fc11882f30f8a30cc7559219246613bc361907b1e7d0186004866d055a0bb42f3800900c23af40fa8ebd03ee36fc04581f703e63b349008e5b1e761ce472080fd1e7d0f8e033847f0f210b2e71081f71c19018637d82f31856269423f8e2c8013016c15682ed0dfa1bdc0d982cb00c23d1c0df85e70c9e37fc1128451001211fc71383e31b8e1f5479a820d03ee3b54759920123f653623eac6771eb50f8e1ee86fb0a7e1514107820b03ea3cd476a8eb32502180c6f585151cca4c7c7ac84fd134d0186165805b0116174c22783e31b8e018401c92971f710f8e02d844f0c4e0b2c15682ed07c61a0a27bc47f0fa90f8e04586fd06821bec19781b30bc24afc32c847f1c4e09241f0c06f020248ea165c2ad05da016c1ee83e108fa022c37e86fb0a6e1bdc2a281b307c606fc2f3864f044a13dc3ec931f1316269421c8451041a37a472d920109d60b2c70084d313691f6602d847d037e0ab417686fd0dee179c327822509ee1f64228820d041e07dc6f48d9b1bca48043068e010dc6380a3ecc47d055a0bb41ee808b0fab10d46a544f7801237da1f1c2ad05da016c34183e188fa1bf437d81b30bc21f5423e86030bc2022c37e83410df60cdc0d986150cb2113c22884f71d5e099c12a8c7e80b7370c774805b1dda19dc77e405b855a3b946358ef308fa31ac77985f5055a0f846e18ee90bc23b94176808b0dfa1bec0d986591056114c4178ded0fb202841f1805b00c236cc08080f898d70f841798e9f03ea07cc722482b9b863ba42f081b3105617bc2fe86031de63a7c30d928e90571bf437d87d58dee26f42e346599a96269463543e19b863ba41568ee50116385423f83e10cb21f521f0c0670df61be41f183e10bde17e427786d91ded196641586591de619c477e4dc3841a083c0fb8ec11b663a7c03983f11b85391676081771b653776033847f2411370ea6d8ef690731be4798883901dd) (ReplayFast.packedGroup 6 0xdcc1d583af263a4bfc35d83e1116500f61b983ab075e0d3401e89bd0b020c2c1c887b922f64c7497f86bb07c2276201ec34d010a12ac1b983ab075210dc17685bb0b66009400e802b26021cb40e6859d0ae6161c26980e1077619ac20e84f705d209a43e882c5070e09ac109833906561c149f0817125c20bdc1c887b9007a45ec97f88e4807b0a440d5834d02fa0dcc37a839f07524b8401e82f707221ee48bf917b02a6065c0cc931d02321a44031873f04ee004c073890a89ef0414131441d810a0eac1d484ab083a10da1ddc72d010a0eac1d484ab086e16cc2e191b70e0205c41b083bb0d69134e1d683a92689127e4f2930104ee247a231c08507560ea42558437004a00ac21085610e5a167407f85730b0e10b41a68463138223c44a080ed061605dc80e446386e6118c42587c1093b0c2c1c84463a5fe1c4449a8657136d10b613a889a884309d449e441d82e20eea1f9c3f3090a11f480843f3a1c611fc80943e38ac21624391859c85db0bb4042c06501090f862c3850a85db0eac1d484ab086901c62c3850c80cb01c429380650a3e2752032c4ef00ca05ac0b882ec87870e0c91042ed8a4e149417643bb87520ebc93442ed87560ea44e5805b13a90b7e2b082cb8b0e1672131c025005603e2032c3a90756098c15680650cfa525a156c409083e1054893426380ca0ab433e8262855b0ea41d5949684c70eac1d4826305570fec2038f94808b01141e14279939e1a7c4a742639f22096e2098f9c812315ec1bb877880e301c41d583a904b60244210859b07f63c4a12dc07107560ea408a859b07f63c5a048c3ab075a0ea41d780912926165c2c9854c80e30eac1d683a9075e01c424794930b32165408a84210a99019603283ab075207e47c884011f2507e620683fb1f35019620a8064821b0c3ca224087895e021a083c4a308e504062bd857711b903f6291887e80e303f42cd859700e103f61d491351dca3b8c04840ef86e60e4205dc30b1f0d02462ca85992315022e24783ab075210dc13c8493012a21da043c3a90756025421b4085834a21c2038c3a91df23bf42c9918a80cb0eac1d4841b08124492030c4a31bb5016e25e90af25ed00fe355948e8073139498584e6801307fc88540038c162022000c003001200042e88771007e3b241578f270dda1b9401c403f8dd61bc401ccf290bfe3c6a004c0010bda24c41a0832f00720004216842f0ee200241578dae8073021ca6b4009800224c401c85ed1cb614dc2a284e722da11942318008807300044988341065e00e48b68465017500e60008771065e0cf47fa4003800600042e880390c1a182c030803e8073000c2e7805a800700e401f80010bda14dc2a29201000500e600085ed22da016c01c89310df61bdc357806480cf07dc1068e9a80cb1bb43228f4a80b700fc01c80010bda24c429b854500b610c479880652402396c273864522d9019601f800100b610c403385d080b700fc02d8039000217443b8893123ba4aa4032813d065e14fc19e8545057a019c2ff850b0c8a20e43758ed080cf3b340f994cb1d55019600092a923ba00fc2f685452402396c411405b80020ec421294e4807f000401f805b00ca537c00085d11e0a180c0424065841e016e000877100b60abc01f8db71b9653543768dbe80b700fc00085ed0366016c6db94d528e238946df405b807e000403294df04163b1201fc3dd091e00042e885ed07521bf437d803f0c0648bc21e80011262123c41d91dc807f022c00085d1007e016c03385fd29b9019e01c81f51d5e3acc0df89891bc9016e1a083371b5636fc2fe82671b8e11f412a861518fd00fe1078e248073000431383a90bda00e4033803f1b7e123c37e86fb03ee533c6d5403f80ce0004498862706820cbc12485d100e200fc304809100b63c12048c03f000224c43138341065e09241f085d10c12019c048847f0595024600085d1007e181430489310c4e0d04197824900e20f84085816b066e0d04132853f067a151428a82f514c203bc0488253141e2a540a78e5281df383470382d11c5500fe3138067007d01c60008931084a504406791dc80cf0004498862706820cbc12480390ba217bc02c808b0a7e0cdc37c833d29aa17f42ff860301de10c449592a9019e025c155807124e60bd407e806708fe11f471340fd9aae356c67b8e91177103be6db8dc71b56186c23e8255252648d2030c53f066e1be419e854502d60baca5640398c4e123c00085d1007253543038682807300044988341065e09242e8808b007217f4301861523ba033c53d806108fa02160fa8ea280c307d47594039800224c41a0832f0492021424785d1011610f434191dd0c0a033c107853f0a8a142c042848f087a3c1479f84f514fd00261a0832f0491000e72d84e68003000401c94d50006021485980088073000c00094d529ba07f4a6440018002018400180011dc200e4004808b01de3c242e9844f1f721f2441280fd044a4a540838f0a81fb0004770800901de3c2422780030072022c2e98fb90f8a17841d086fd0df606cc96090a5003a171c30181011d463c3c0fc82af1d89000e004848f05da000404586fd06821bec19781b300061784a6a8ee11b6e4afc0778f090492113c0838f0b0cb20f8407e41078ce23c5a077c00129aa19dc78b4003800603ba07ec4811c31))) (q (q (ReplayFast.packedGroup 6 0x941d4910d1fb2443c87a85d51205088e1d583a9086d074601285c10b661a1c341872f0c9d022e0d3808b0cb104960008e7909963a3a066c20103d6080c7bf4061a0ea07d47b64025804a00f432c40258ca20184012812503a2088c43b80cd10d9088e092802500c219442e641d1824a009403086510346067439f8824824b018409281d1134a125c4c541d1892612544c24125810e018443b849310f5009601682231302009439789e4804b00b403089b3093a00b403089b303a216ec2d98025003a0ea47968f2b0d220eec8ad866b02491a460e88f2b1e5a00b4111898100c217042dd801d0056067c07089e50c861f543344223805a16840e882230ce2376a2d0c0651341088e01680611366088c24ec4931381088e0e885bb0b66009400e8f2b1e5a088c092d15703ee439482a8124844700b403089b30446154c2c881d110261dbc1d491350cd6456c3e483bb08aa223c0659455117d088e016877883a300b42d08779005a01842d081d1130219d43378223091e1944348881b0f8212741b888f0893b260424e826d0f95127645f834d09391f264d9891f13ca241413688be8d23123c2c845a180c219d43378223091e19446e881d100c219d43378223091e1944a3088d083a3074403086750cde088c247802d0ca2134c2d0878b06fe0de446545a189a616ec2e188f10db6134c4b283ab075e02444f28149029e4cdc4ed85310a29134e1aa85a083a3018433a866f005a134c0e889e489a71944030848f09a617360d1819f0b99134e03086750cde088c247802d0ca2134c4c086910f15134e328802d00c2123c33a866f044651843e581d1936616cc00e802b04da1f2407088bf03a2247c05b8ff708e308bc7e74223844609b439f40dda17e07dc84240cd8aa65182030c061075a0ea426980dd0ada0334a1c84710cda455c10181bf0009033626980cd0cea19bc136888a904b1e2c1b9869186fe2342269c82509a619d43484825805a0184328882511751fce7cc87f31f3d20964f285550f160dfc4764061875a0ea424784d300c211bc89e943908e6222c80088250a4622ba413c0e525092096056854f005a194441240618cd619b424784d307560ea4a4a80611339209647689e52662210c48c876f2901205608180368fe70ff47d747f1815a044a3ecc95b0d8a1b1c4ed47d5842e16cc00e838306ae0e741228db5039d1f369a889048f9725eca3089e48f2315e43bcc57b11e11d3e0008341065e091235fc35b2045173639f878b06fe215206ec3ad075219cc3359438813b1f8440a402d805a0274390819d04da190c1b38ea90ade007401580dd032a04d435f442d87161732080c0e5091e4fc204ec02d013a1be40c0918b0b1614744ec409d805a15a43b4402d885a040404e87210d2200b4298933f125a269490688d8805b1c84348802d0e9e46da016c36500591d3e321802d920e09dc016409d8f2200b41a68101135e027440d87c10e9e4e3c476474f861600b204ec02d069a15541d683a90a3a02741b68301293e3e1c3dd80ad0ede45dc090874f091e11c42b287698a46273a3a7c3a9075e16442bd8523238a2382080c02d0f220d342aa851d02020274a4f87bf0fc61da44de41018a3a11340168791069a155400e802b0e420404a4f87cd0f921f2c0708905016e1dbc409874f0ef205cc4a183071fc51f3608087210a3a11340168791069a155421687cd0faa483c3bc890f2832204a3eac02d0f220d3408087210ff6527c29189568f9b0d843908643236e14c499f87d50f990406390802d0f2215543dd87bf0ede1f8c8bb812102011f56390933f241e26dc49a920d11c91f36a4f892506de12723e5c7210f9223e4183938f11851f261b286e90c864f1c9f047918f22147445946918d2211a44e34791885a00b42c583ab075e14340a49175112510b601687910a3a22cc2168721117510b62c5933f08591e468bf88110f721dec3b7802d0aaa0d348bb851d293e048404e872102011de690789b7134e1da62bb87638926164204ec3ab075e27644b1858b02be02723a7c51d020227649078962820300b41c7858d07560ea40d481010b2252542918421010e2642131c35506263bba042c06512cd00b601681a3010900261018008810b021401642238aa626ba016c86d111616ec012874f005a1f44331826304d100b61c2835b1dde1ca49cd819f00560074a2c80db0df20c4c2e085b3005a00742e1802b039e0a3c1a282230c86091a3a7c35b06223bba39fc5550aa6229a39cce7107391bfe00090548dd30d9432187028dc70d9497846bf925e4f8409b84208cb3196444246918952134e2b584d28cb301940438998819b0eb41d4856d09520334238462d826e382a308c5b30b861ac435a85ef8ace17463978643266d1736331826a8b971cbc3fd459386e6164a2d2c3670329168618690528b2b073415f459386924e7c9d144f784fa0bf436382d6893f42040fa8f7488c713a4358842187520ebc20ec56709c90f868c6818a877744d422a8fec873f0e0417542ed82920ba635d8510810b01940438966807b06940d0803d034e21b201ec085095600f4393858907c64cfc210403d810a0eac1d484ab086e16cc2e18463093e00f42b0855d0b321abc4e7830b02ee3b7a01ec373007a22ac185858105d2212c3e08391069622ec980889685d3) (ReplayFast.packedGroup 6 0xd0419782450df614fc37c8545295e097440f85450a6e138c0008e57053239d41058da685331bdc1178bf7267a07fc76b40f1803a1bf437d80f0852f007437e86fb065e0cf4a2080f1852e4e5c2e386030bfe0eac0788db6852f16f430c411588ee049400086fb065e0cdc37b833d02d605c415c8115008e042c41e82eb1e920a649bc82968533151429f850f00020cf419782b90532000427a8e7485330cdc19e82eb05321bac734429980020a6427a8e9285330b3427c8cb0822b000419e8125065e0ae40b783410a9214dc2a282430cee118c2d085bb1256139408a85dd052e2fdc5fe83b31dea133c71b429780020a5a08ac5450a6e139437b8001067a0cbc15c86fb0d6e19f408a8297852e39d474782991c5d04565fb88f7272e045214bd21f052e0a6c71a45bb8a6e15241a0832f0002090c0b786f708c630c42d0c67d08e913f63018efe89eb07fc0f58e9a88ef04940008e8503fe3b32210c20308ed04960bb81250842000427a8e8488c7000427e84631d1113f6117822d1bf513d61008dbe88ef07ac7554421841e00041018da682eb00040fb82031cdd049600e816f00021bf41a085490df60cbc29b8175036a180c85685c70cee49942ef86710cfa09142378125084211dc72b800109ea3a3c3728e9289eb08bc60e8201089e11546dd92511be511de77b86e51de9108629b854908de13d47728eed08ee494421084531bd911de23b91cf1dc113d600e85370a9211bc37d86fd036a171c2e490ad081a3c7c7938f290d1a3c8c000800503560e8430d85f30e6e20848588df3040249446dd442180024944210822f08c708c46f044218dee30c2092c01d02ea180c0b783410ce20cdc135939500e619f48e786fb0dfa06d42e385df24ca42b409282011b961b946e74125822a151429b84e30002152429f928b000a04944208d5482eb05bc0ba86710cfa180493283bf200609761a0833704ce1084231825d082a10346dd425d84ba151429b84e3000239bc09282551901118e00084631d19108674f81f51b6509760f582011b5505d60b7817504ba0eae2a2853f0a1600041a0832f066e19c433b867d04ce09141d58ea71d723acc200847d09ea355a1d5c3ab000207ac13880051d2613d42008c82875700040f58e8d1d2613d412a8bee84bb000473e81eb1d4505d629f85450cb105be0008e970b423c5c2dd8f4302ea39340b78efd0bb20fec12e87c524320eac75e806d246649fc27786111ec10eae21085a11e2e16ec7a181751c9a000474b816f1dfa17641fd825d0f8a48641d58dd5099a151429b84e5250217348fd8e6b09fa35721d5c0011d2e07bc73f8ebd215a3d820b7c01d0b423c5c2dd8f430842177c4c68f610bf205d472680011d2e1bf437d853f0a8a142c27a83ab0baa264c3eb85c724c2180c75e81ef00da37540b78e6b05a24a0a1d5c5a11e2e000474b83ab03d63af232ccf4905c6184637d86f90bfe1b622e6c53f0a8a17322ead23307ca3af403592811cd5173694090ad0a2916ee2dd842100023a5c0f882091d7a47ec6ea45bb8dce3d822d0c5a11ec214fc19b833d0a8a16ec77e85cd1cd6143c27c88311d7a0bd41688cf9082610547a1929f1ba917362d08f610dce43147a145bb8b4216ec30085cd1ec116ee2d08f610b7617363738f428b771bf437d85df0312475a2d0c4210df61be430590311cd616847a190ad1e921b6475e84ef00d216ec1df82c50842000474b8efd0bb24a740b98e4c8b7716847a1860b25121bf437d8075031237542ef84151df9168630585a124f637522d0c00104123a5a210cedd000207fc74b43ab803a06d437e86fb080e0fec7a18efd0c06177c2e3417580023a5c0ba81ff1db905d60008e97040205d46ea43a9897a138a064c19509ca139c02985e908c20f5a043c01d070e085c14291891cc206149529353005e50049c8408586720cac15c4065803a02fc064403d803a179c615402d803a027c01b4025862e0e4200ec03d0cb200b401e8659010a0eac1d487910b420074043806511aa148c17689910eda288c21088a3004a04848bb4421803a04f4032842113390ebe750917d241903f61878478810f021c01e85ba810f00f432c801d0a4e265a00ec03d003a0ea41d7808703524d0401e80fd0cb1168644780870b41170e3e085c1869a527a2d9c3df228d021604280870b6516ee28e8658810b007404245b3803a21b2176d17f22f645d4176931c89fb13f47b044cb8b121c5a24ec34d01dd118e1008dc687770e2438e4279870209e21d6c3850d7d00ae1c191a4803b068c445801d0056067c32194590e5e1ba4308835703460c4c96f83ac8197032c12143ada01e0e72186c725240d09e61868f4e84473b4c0f7820921d900760d38659033e00742aa873f28b222ea00ec1a3033e007424781a70cb221542bd888b10a2216c4e387cd10ed074610882071eed022e39e81ff040607ac86740258b66170c1d48462803b068c0d38659003a067c98283ad004a4844a2c8768804b019400e94591339007600e85bb0b6618640e8401d83460094397819f003a022c2d981cd000a007401580e11fda08b442d4025803a00ac0cf80e1034e1964016808b07ee088c0e892bf000a09e42e085b30c9e07fc01242798b7616cc1d585c3075205bc188831302ea1b6c35884e90a2209e43ec915c804b)) (q (ReplayFast.packedGroup 6 0x222c4f040cb86c6032a44ac1b50366209c42a832705ee07cc0ff9453011619dc8424857836a006c47f827510ae23cc1cb88c1123622544138855070e0bfc47d485590aa4e3a44ac19d1129209e0da81b704ce09943288826906f20dc3cb489586960d3444a48978ab63e1a41ec1b5107a224e0f5820321d9223e0da81b300c301840f582011ef100ce019801a85430be413e82a0872f06d40db839691170d9461a488586ca190ca29487f8e42190c136487b82e6139243bc55902560c1c1f048718b121c72436c66f04d1219e1a6855b03150e5e1c5839690c74cd42ce485d84ea24e241cc5891071216e2c4934290ab1ee48bf917b08e121463e0949e90731c9c403483382920dc4185840e8b4b0d341cc44718f2e4ae499844218eda24121cfc56b28bd0e662bd855507223e1c3dc87bf015a45fc3f181990b2203942478112872f198c1334393803621a21acc56f0b4905d6999849c8037006c1c1838506b205d4189801b0b8a0e141c085bd0db60e4c0da81b30d8a0c0c86a81eb21250e4e00d838111f60e041c18271124505d600d81750706231413888c082eb006c1c1838502ea0d6648d8271127d05d600d81a30b0a05fc1c083850b7a17140d986db0726218c433817510ad089e12b8255202905d6362834f05fa49241139092806f128c6e4401b8036068c37b8886804706d40d9817508423a1200dc1b70372006c1ad88328037245c1cb8359036e008c0dc83450302006c01b435987320d641cb839f003606cc1188470805308c441c401b803600a408580d8907308bc7e64397873e20e41cb891706b2006c014823110a2068c06c4851836a06cc117806103e63f02420cf7703ea421241cc1b7037220ce1a281a310710e7e02f839f2335127e419849e907b06d40d980dc873f0d541cb8399107a21040d181b310ae05ac0de839f10ce0bec84a4841872e06cc0da808b036e3e0433582670346217241ec1a310c520e600d80230052060406c8036806706dc0dc835728a600cc1a24833840207ac7c142b186ae006c0db81b300520ac4a29439f836a06e41cf473f8f824e3a398c4a10b391c7e13b88568d7f15ec2c285831b01184619382ea8a5718bc295871d0a6214f48db832b0c4914ae1938333236e14d431244db8cb2136a19dc6d10fa90a9e17c852a83c7198c38f409f8d563ffa027caad0d8a299a015c02b254a20cc1c18e61042e0d5419d93530c360e7402782b90ce2027c85381e2805720cc1c18e61042e0d548cd8ddf00560a9c8bc81c300a217cc30d42a787060d541ce804f005608fc15f82171bbe178c0fc866d054e47a20fcc26b0c220992015c83323120e0c10b83551bbe466c8d982430bce20e439881f90382179c1c19059005618742fe86be8e630a0c276802a83f30e0c1aa821704860704419918710721cfc8c4922b01e607e40d3816b012e466c07282a92366179c6ef839d1dde17cc72a867b0bf200ac306851120361cc441e8841141e124c50648419e9a1474554483d94c2124c52f4731942a2ab4533934d138507e6419838306aa085c12181c1231220e491591870e7e03cc15491b30bce013c1ce883d09da19ec21e87310c8a0f5c0fc84e927f62a0241ec38306aa46cc1ce866d005520e61aa838323660e7433682a7a49a01e4015404f842e20cc1aa8383009e38e49528344809f20cc1c18e61042e0d541ce804f0c3619c41c18217107245e41aa8833054e0d1404f8841009e398430d839d0cea20f2420c07b0102099241ec217107245e41aa838310660a9c1a2809f0a7220f42a5846f214e070c027843d027a0f6241ec383042e20e48bc835510660a9c1a281850322068c96f41f9855a07e441dc2ab1f21083641d883d041a082c7b8483d907642341078f6c907707fc9b74839870620cc10b8355009e398430d866d073920ce1aa833d00020ae415d86fb0dee05c409e86af288236ba418c01f002a036a40ec14f05fa1b1c1bb881c881f103c0cb482f850a4c82415c13d23052096142830f05791f263e4876c8c6b087c31a4821a302483240fc5dd0f49202e3b4871a8fb31b4436582cc807b085c8e38265233200f412143e1869a0f8424e47d58b161c5a3e5c3610e091f268bf920c8f8b16242b0871b0ed21c723c8d48724191266049808d005d100e2018499244a48223bcc931285a11ca3b4c605236e18741d542c780f60fba141c61d0c0e0b3208cc119058e0a0c3b381548d6f0cf437b832f00020ae435b415b8b0e0932099c15702b6019200ec01d02651d5600e90068e7f0074743473d803a385a39cc01d27ad1cde00e8da28e0f007475f46bf803a384a348c01d1bf91a3600e8e328cb300746d0461b803a1d5204fc01d013d184600e8c2a8bf3007498f45f3803a30b22eac01d2391173e00e935a8b9b00749b145c7803a4c8a2ddc01d26b1168600e93188a930074419453f803a48e227ac01d245d11de00e920a88c7007438343ab803a480a166c01d0b8d00be00e802e85370d5439c4299a3ae16dc225429780ea202a0f0c04b039d049602683d481e346ec17781e080cf019c0788125052e1bec29f86f90a8a207c2e74297a39e019e078812500cd097617c930c82df14fc37c8545224252b208ac6b324aa1392078c477022a05bc09286f70df60a5c9bc80f10bbe176c338867d0532473c12e42998002) (q (ReplayFast.packedGroup 6 0x256401f894892831b540f1493f833a220a49ec19d10a5121e1d183a50aee121a447c49313750c6618d83190fed17e604e845685b3159c2fc41d583aa0b62244c489111d24e68c2848692574cc4240879690bf111401944898912217c0d2886e91d31cb43fd485f90be149428f84a7034a21f444082cb0e5a2222466c58724e5217e42f88cc918f0e5401783d109c92316029878887df0fb41f785ad002a0f5a446c3d70751217e44685890e4e4cfc24481a510de231c429887910be1244474488d911a06840d286f5109e05f44298585118a2222463c36f06e2231a493c5af089524962c287f6924731840aa48e981da23a248dc7b92755171619a832d0b8923360d288748913069424448858e5a1672244c48910a521c61e6935e90b30a141878bea8fd31fd442192fe895b1f8422d4489910a0e8c1d288cd07c61c8c24784a1095a21d443c85830912217c1c588710b8a19441b38365090e213c42c94190fd123a61d183a50b06474c0cc48cd919a22360d2888c91cb45cc0da48cd910a1cb446688e5094212b443a48e5834a22142b0859d0a7a23342c286f502fe0e9c1d288751d5219041b383611c8e213c432887d26f6156495048cd910a161437a817f118b0e9c1d281a526022164462855b25422412462c1a1034a213a45bd17f0f021ee4424938f0dd64c72398c55f0e6122ce36a8510915f111c1ca488f834e06944354885834a22223f6c19d111912262c180ed07460e9424784890fda1e0c90642978c160a5a152c237054921a63528032908336a40a1835f251a08dc15c4837951e124c54c4827a5e61aac7044417842e0ca4145824523320144017440b881644ec1ff914c8817105c205912c901745fc8bd883690130e941d387f48fb30f142b28137268220f47de84c1097e089406184990f8b185421f4769a8ca3d4a3aac5910af215ec2918bd88e73195c3c547378c8a46ba38fc05513051a5e1c591a4807b178c30f80328037006c01e4659803623922fcc01b101517ce00d88ae8bab006c45945cf803622da26dc01b09b5126600d84988267006c099428380360a0a2e6c01b0fb1171e00d87688b8b006c3e240878036021a032c01b00c9000e00d8002803b006c00e45bd80361d522ddc01b0d2d16d600d87388b43006c39b447780361962231c01b11890eae00d85f8872f006c2f94395803617521c9c01b0b9d0b3600d85cc844b006c2e34203803616ea0dcc01b0b4106de00d8808836b006c23b41b38036118a065c01b075500ce00d82cc805f006c017402380b223a200dc9250046068c00d80cb1289006e01981b300361c7c2da85c503720ae415d813d0d5e1cbc396896b0a4625ca019c327065e00cc0da81b30036022c38f81b70ce2099c49540cb804606d40d9801b011616f42da8619012a0c244474023844a0e4a00dc0230036249443440238046032c0d2871f0cee006c38f8925125625cc1cb85230e664bcc4b540cb924a006c011830f01960e5c49140cb92a616f42e2897d0db61b1406581b503d6080c87540cb836a06cc85e81f72105008e00d8925019609c4493839712fa2334413831480371c7c00d8357072a514c33b8022872b1c7c1ca8032907b00dc2a192b08e3f246c442871f0b7a16d441e8619012a06d442081eb126b08047c24841836a06cc420491f83ea3dda38fc01b0e3e21a248dc91b123d24b60f981ff1ed524ae491892584ee032a491c92704e2032a48fc0cb04ee25da413c387104d066e072819a9237006c112c225019524661b086b48123154c0484541866a150438e49179e6e435c84a81ef1f1d088e1118ed3210a07f485f490f8aba12ac2ce4903a2f645fc2c28903032d21c61c588709217075480a4907a5a61dd42e04903a62a20b247fc17106b123ee498805509d123e6276946a91ef4c2499d87168c3b1a1c30e86888dff01cc02585eb0dfd1b7e031809b0dbd23d6145933891e706042c584bd08d6288a478c36728c523b62ee85db0e0123a615790b891cb060c2d092a491c3091c46ec77108e50026004800489eb0e1c37d91c70dfa085c13284f50c7e1d3a01ec387042e09940ec86f706ca00f42d08183271900f61b286f7070e085c95291ed007923662c588d88f7b0d243de40378aca00da35bc6fb0d6d0aae20482aa91b3057c9db45a78002169a165c55d059514ae390852a91ab0d5c9bb41e38716078a1d4c55d075100fe1b0803e91a315aca4648cb8bba4962346c3330d1907862f081e0918b1bdc75647bd85f21ef2461c35f2649230609c8e5c917f0cc4a2e47518bb61d4245dc5db1e390a9600082a48d1b0d0434648b78b1647dc31a87d89167162c3ec871a915f162c405c35b070a202a455c28d0d35202e392880b0619229e09b835891474a44123489ba70e1ee244ac36710bb1c8475447c58e461f1242bc3650c9a4bb2158c0cf1d75032e42b82b101950906113902904a643c2065c0cb10ae0904a29836510ba25da443c3071f0d090606588570482190c42e424190ae190c4bb40cb90ae032c44388cd036a06dc0d98241112a090a120c1b31136090461a8976913723340da9453112b0c9c775839712f9221e42b82b18346067c15840cb8196215a1a3c1030485032e0d980cb1116221a065c1b70366032c44a8347069a514c32188b6912b06cc44a888b11d122561cb88950366) (ReplayFast.packedGroup 6 0x39444d88011266e46dc4bf8365060e135448e401190ea1222006c01d10ea1fec4a883510ace092c2aa817d07420e9c1d2818b0eda1dbc3fb87bb063e3bec72593a109c24e644bf40078e420a4c25681190452092c2bd8875003a15542938007133e0b342c889b1092626fa003c3710232131c25684ef003a092c2aa8011001a001c4088813103645fc3b787c122ea062c9d0949f124604b2149c72110ea1cbc4bf42298ace21d400e834d06a208a4392809f12a108a62b3809f128d046608c87210fcd0466125857b003a15540be8323074a0e9c29787770f821e0c25684ef0fca21e4149834d06e20e448ba945522ee0bdc0a480ad024205e404a81190f6a08a444083a2823316a4006811891030d941098643049121e60d187e48527258c125411985260462290c5e907a50e8e125890d0a422402191c4ad04961f940d189630fce483c1d18f1507423bec191831f049600742938523131e255404a84230b820c046e98f410f721b9c3d381fd05a91f9e43a87e7049512b6125896504960074256887912de0d341b889430a4e2654440887d812a0e6243cc51d049512b6125851d095921d61d383a5049600749b0884310fa1dec99885790aaa204c2c88797090221d40d1887890fb21d4429c1a310a521d643a824b0af200742aa83a7074a4d8440985910ef6210c46793310f2e12044b44875849600741d383a526c21eec421834d06e6519c375839089130074125855507420e94313864309111f9e29189d08fcb21f412547158ace06d438044ad83462202244c91d016e241425687728497122412589df12b6122443a89750496277c00e834d06e61c5417b87e5081e127495381490f7219448bf917b0fce1e5c98e92ff0ab2156c07286bb0d8a274c4e489dd1356257c28889b9241a24dc40ed19d059a473a38ac7150fcb12244734715891221d44ba830b0496277c00e834d06e6103c24e92a702921ee4328917b0fce4c7497f85590ab61aec36289d3139227744d5895f120614448e787570c1e48dc31a81b48497122438a89c9049614644e9474b86b61c943824715891227742b3871512ea0d6c39287050ff61a844a5848913ba239c392835b0e0a4cdc2f186270496274c00e83a1074a51642e8862f072626ac489865f0ab602dc26d845b12be1f743d3881c8e2b12244ee85670912277439086e304ee244a295c34d029e15fc20744d58ab602dc1b88f86849712244ee87210496162c244871b0faa0e141c58975126e14ac32d84d48a5712244ee82730dd2244a26ac48909aa272400e824b0b161c6c1c28975241e257c3ea89dd0d3a0a9c4a5865f04051356244824b0b161c6c19a83270faa277437c84bd0ace1c148db854d0d4e1a8414192ae85fb1be438e8541064e118c2a682d98c3e46da125c4890daa257c36586d113ba00741d083a505b227242ac824b248a196c2e682fd12960d8480582030e2a244c381856b06a6189c4d580b708b6425c3f242fd803a15641a8827d0d3e0bf4095874b09a90c3613e82fd2779092e00e848905b227242ac86d512be162c4ee830d12ea0d344ac836d0a5614d42b589ab0b823e1c44c87bb015a244c3b7937b0316252c090824b043618dc312424b86ca1b442e682030c92070c125452b8912162c4ee830d12ea256416c89c90daa257c368852b0b9a0db400e84890b821eec3b7937b129616f43238649110514ae244852b13b9220e48988991355173e32d852a85b3122436a895f13ba162c16c897506da25642b384bd0d961b4400e88e70b9e1c54922832d06ca4dac48981b50b9a226438086471355173e244858b0d761b544af89dd05b225d44ac801d069a4e3c3dc917f06da159c4dc8583241a066449b80e50716027c98d894b12261ef444c81d3135609bc2e7832b11a1135600e83a1074e04ac26a48758912220a427c0a5005d0076244801d127e22d23f3c17f074e0e9437a8924890f12949c0431984360864964401d803a0c642a888ad0a4e228445c8553114a147416688b086330074454801d0632123c2498495109e229445080950a3a22c429188ad097a0f149588437027604c41f4802f00ca111c9084319803a15dc1d383a50b22204440d87e70f82121c32885230a3a22b44588875117a23642c5889d0f2a227c18c949e90eb15dc2c88811003a0e9c1d286f50fee05fc448401d803a148c4ab486f82ba034c0b2835890d7023406988fe90cb178c35a40d38186034c01747158e2a171a3f6c523139900764a487ed02860074293819f033a288c429817f10ca21d41e2886e90cb15e437a83a7074a154c3fb886b12362192453c553111f21243f18762803b00743f6c19d0a3a220204ec09d0b21024628e89d6803b229c51183cd0ad204dc728893d003a05240ae815902be00bc3f684bd026e15a40c086f90b1615340528359135a25844478090914f149c51183210bd204dc4cd899f06b2229ca36401d8fda288c19085e903021be42c584d724e64bdc36585cd07d2112400e89530d61238e28e88e292cb147429189c48fb3128c3ec49638a4625b246fc52311bd21f6291887c9107068c441495b8b0226e24acc48905ee0c04183895f216a252a4abc19d10f9254e390826d125e18bc0da894f8cbe0cea453c6f711e6229a4a4c19d1111050e2b784bd0d56050c27349458e42483a4a1c301060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc6c9488f8af2212c45387c111f51ad62bc8a4d150e28349d58349060e1efc45b92a70fc61e5c2408590811b034406b944b11524fec046819111d6223c35a89018a462a4c1d78a3e911f223c47fc52314c5223e2bc852325a6223c54948eb8a462a22046c56f0d4604d4457801502ba3a541f4808d02f223ac18786da91f74eac52745f981a2239c06b8a6b0aa615e4511813714da0ec41ac87630926110c05685f890a70dcc4088e6d10351ce652283af15311a56249873886d72a242498a9281a3035c068836b0d290a961528a228d2b4fec068c0d106c6238c2b48141144604dc19085e9032a030444e88fb24aa1a5474a933910a523ee0a083630ad204dc0ca80c1113a0c842eb88af0d4a12641f48e9501063d7c0bc48f18a462a8a457c363026a175c45748ef8a664032068c36301a201ec4718569026e4f52469c6250065202624993f081a3035c06893fb06d7288c0a082a5a6160c82068c36301a2238c5118569026e0504190819524aa030444e85108323148c50840d181ca163439980d706c6202406080d10322175c44e8499005e14440bc8079061e0a94511832100464e742ff8222854b51dc35d80d106c60604a25922311d61b6c2d8828907b60b0421b82a5091e0dac2c888d3102123ae2d685ff07b610ea404cda9026a065429985310a1a142c0af816b02da488c9f382bf051245b440448e78a4629ba325c28505e9035e47391931c164a4406b46398c9618e401948bd917a00ba473c62d11c7148c55048df8cd21a020c4c6d70d9e062246dc98311af1dc421d48d3a2fe45ec0cc870f1431234603d8510919f000479e47f38ee242e4271440b88161fca464c3cf0f0d22f629f92a28d37130c34d48b9a5a633aa45ac15f01f9027604e80e284bb0d2412e48b190361f04a44489d82ba2272457c19510a7030442946b586c6060410b83870a82190c44588f10bd61ad2456c643233116fe22585bf0b6e1b6a454c64311e1229610b82429143148c5d6437586060dd244fc0750a211b7e10b858b0716198c0f186cb0da21b7a44ec159005d22461f484369013202436d48898a4634ea443c9352109220e1c093ca91030e5c0ed826890f311dc18e483d83b2467201bce43006e20f4a3988ae90eb148c61e485381a200ba404c5ff08751fb60aa87e7a4c2004a31bc6490c6e00ca3f2d3330b811f3e6a186c519dd1ed625986828e870d440c64741906248ea1d9c3b308ad1cee0568e768dbf0eac9c443c9879211ca2e3c729267d16ae2bd85aa8913122424545c3961a2d422d5c577179512862508e0e8b53160495345418df647b226acb511d422cf2003c0070dbd12b600387428027001c009448b800e16aa244c0070e81105e003873a874f0ebc69743a58c8a390a06bc0d71d750e8e32892a6874345ec76343238756105a17dc56f0ba10a76482812b04fa06f417d829c863f15e42498443241a03b432b848a814f029c50941b38f76170205dc4930cae5182053c1b301762a9c43f81b3154e4c040d481b3154e02ec392831f014e290218fc1b301762a9c392831e814f198c2a0838b234a4c6c18e86f906ae029c741431f849e0d5c1c2839d152a03ec18880ed14ca3c3448541b394560c8c0cf81b314e228ac05d82731482216c0d441b3954e27ec51580bb03662a942bd884d03662a94a2c8a8b152a24148d8876281772aa405d8a41075e2a52167c37f0dea05fc8bf917b059e054a05dcaa9154e0c7c1d080bb06ce190c44588f126e246621d0c3a1145602ec1b3829306450e86980945707450c7e18f8a2a8393072496588fa863f02ec0cf832281770c7c53880bb04ee28aa05dc0bb14a62a9c18f8a7113f60dfc1b293010c86466455280ad0aaa221a05dcaa713f60c7c5388361017628ac1d08a8b1d52190439692f307472a942918a9c87430dfc44c8905016e09e417b876d270e299205dcaa706c20c7c53889fb06fe4c043219199154a02b42aa80ba864709dc538431f954e0c7c39789fb14a60d441c1930f14ca0d6c9e5431f954e0bf61ad82938e5e0c4c9bb402b862600aa13cc55b06fe225c3e7945484970ccc74542298ef6210c41692f90d76052413c41198e421b8a00ec56500ca0f447de400d815a3e1a003c0070496238c003800d119e21d4477824b003a08a408c88de8453001c00e824b0aaa1efc3f188db0aee1d8c2c888d7092a23ac46982cd11bd04662e088d9119102462e1881a801b214c003c00d000e1fb4125400d801a001c125857b003a08a418f831b0122275c293899b11b2258408c819913764834444893b0526206c3e085c1034625e2149c00d000e092c2bd801d0aaa0e842c88763090226b41e286631de10466003824b0af600742aa877b22fe1dbc408818d031616440568121091e4e0408c4091800e02441254229800e092c114809189de0242114c007003a05f412585550af608a44eb84bd1012204c293899b25620462114c01d02fa092c2bd8555074a0e9c2978777000e0484a42813d129904664d6876313750036003887513c5001e2568119097a159c003800d0b1600449b6812d0e0a1a8411487d506760bf2114c5c70506142a096c58b064e0cb438e936b0ba900462c584bd0ace1bdc38091b70d4e0c9c19685d526d21c72006c119000e1fec2b384ad049615ec43a801d12a2149c4cf800d0242) (ReplayFast.packedGroup 6 0x19d4330873701aa0d5c10b8645048a1d3c015872f07060f0c77f877100b613b41a2843902f62a0a025c08d00921cbc3948383042e508ca3b8aaf0096269a02dd3cf2455012e40893ad142d01260468357009617bc0cf80fb02820c4c09e8eef0092220c14d8aaf1db625ac0b5805b12a220dc42682271489016e0f0941123ba016a024c08d009617bc0a0813d01b601244a8883701090e064f583af13ed0216046804b028204f406d80491db60d5c1898eef11d6067c42684bd0b2217e4408917f010a23543af86bb02d623bc288842509c9036e189838102be043414280db02f10126046835702820c4c777894d0092249449183af27c9012604681411db6067c426835706263bbc4a688d50bf21d7c024816b012e1aec44f4141811a0d5c480888301f6012c0cf884d0bde235c30288f7091e20dc3229237078a22bc4c98141217240b2302c08d06ae220c07d804b097a162c1c287951dde181440b863302e605b4041863f0c2e0f2c4c884e92932088a46bc901011a012c0cf884d0bde12f41ab88d70b161e54777865f0c6605b431f92f723ae25fc2478689132e17742ef8787106125fe475884d0b2220448bf8a17148a48344914901811a23ac025819f109a17bc1ab872911ae24041c0831102be25fc2c8848f1356191495a9237078a05c49b9934f087e185c4bd49ab811a23ac025819f109a17bc4bf89a7906e16424bfc81122fe285c522920d15312406046804b0bde067c394884d11ae23dc24788370c8a48dc1e28e47115e264c9a78447113a4e7493948f791d61644408917f010a285c52288d50ebe0ebc3628a6091af253449193e50cae0ebc1be89250f1628640718a47143203b454d45f9828617e246ac37911a9036e03980f0810b25fc523404b81b62402024c04b0092021479940db811a162c39487950c66181447b80db0dd217ac2ee822281b7023439483571dde23dc1c280fb02da05cc189819f0c0a162c3ca86330e361be431f808d06ae16349fd861701061a2411188d70946071427f80db132125ae4b590d703ea3e3a4b5c20b12d526962eb849891ef162c90788f69343437c00248d791ae088a4bfca9b241a286246ac37d14691d0610781f521d918e61078201217d1826304807b27a247a44b9460991aa05b41ab888300560e0c10b851102de47bc3a0402191aa0e0c10b8357249a0f0c30491f30c7200ac441922b09da14440108741a7923ff41a2465ba7a21d0401589728c67196c4cd439d8cb600ca0f0c6050c8a0d5c44181e102d61a243429003073918161ab81771ddd11962b283cf09c90e76302851083c319143198357110611a40bb816b02e20e74777902d0a220cc4199860504921a0423281e100b64f9a22ac97f0a21011622a8044933f07447d7499192d2091c0e28990933b1d3c1ab8db50739266e1c285d48c0b46843029276930346dc381856726ad0a3e10b9245051e143c2a3834482d307640b4802d06891e1644e81788647076c4c04169851a076c1914141897a4ad409d813102d21e140a048b382be22ca4ccc37701c5107625e841c932f176c9c1499587ce17fc28849938a6249e24c8c339023e14fa451c64d1146464a4c7c58b1d9d262e2ff92ae9313130c16d49858b62468a319c6332822091a4c0c6d705e125fe26186da92fb182c9ce497b8672086c17789798d9e00ca455c4c3115507a60f4850c81070fa4041496da39e4b3417848f58a6614c447792cd0a1905860b088f491571b3c45547ad822a139a06dc57101b648fc3d648178b16205c8df93dc8bf317e4105896c8c731bec31c874e92ef0134a3c4975a18a142a4b9c21706ae4bf48d7411d83060472113c37d044d25be343861d0cd1089e113878a92db07cc7be496b83e63e124b4c2490bce090a4b3d0e503ea3e9a4b2c55319211f562e785cd0066197c3ea496386a22c724b0c41f08263e4a4afc3dd086d256e07680e292b319ec9a783aa92af148c69e409f8ace027a4aac58b267d254e2998c9292a304f495a494d8a4e2a12480c191120223c2318c21b0c61252e30585ff0879252625e850b00fe49ca4a3c37306da2e924a1c523169125062b585bc927f148c59d493d8a4e148c592493b8a4e2caa49bc52313f124d61b2885c88c70c047c342d985b2118a492ca0b092a283a491c52714f5247629389f29237162c4a049138a4e2ee2486c5550aa22c5a485d37b1975240e69e8cc326f62c7a47dd2a9048d23862aa8553164122f62938a68915f035447046df879a10ea046c58d011a06a2316c327201d0a960c192168147028c0bc4141917a0314017408d86c602342c586df097a15a40a0862d144604dc46c82a5032a030444e92730a1a0a5c1f48179115e0c5236fc08d06c61b7c2918a6f04ea28fa475c57b0aee283a453ca37241a29b2447d33b01051ad61b894888bf33e240fa90cc828719f47c540e38af64fba06bc52318e5034632d8624811b023453b80d10bf2050c52c834901ae2a441838a23026e0ec450c8359271e02b43dd87df01c62a6a2fcc8f1011b035c06885f9011a22a435086a7028605042bc86b50aa6293450693ab06920c1c5118137054a1ee4953835905da19448b4842307ce18dc34146b581ae03442fc808d11521a840a1814106e615e409b82a506b2030444e86b5111e519c38886bb0ca24d2c28883e7036a)) (q (ReplayFast.packedGroup 6 0x2b6447b8c4b16d60d249e1802504c2215247bc90116d613dc622431d8b9e0c7499f85310195049e110819d0e1a21e49ef88f7129e049c4888bff16d625ce187830b1135244643c93df0616226224ec0fd1ea64c8435d81db0e261944135935d043e04bc1018824824f1bd447b855b033a4f14386887927be093c4b9891116d616142c993ab060e0f0c3dc849d07c2225c8bf917b0886049c091812b01621e5c41687f700c61af4009497391ee0c1c43c93df1131253e43c82771895226e44d839091ef067413b8ad88443253c1108cab17e20674577830b11ed08864a78273189608841d78c38929f1c844b9894f17e2286462d895d8ff60a6c4ae4a19833a2bbc6338b7f016e24143b6917f192a328c32d88151939253e4b982731812067456c8b6b0e4228645ff87fb0536253a50cc4f7188a196c61f937b0eda45fc9c9465b8b9e1c8432d480b8e420d842e791b70e0614c4101880b0e2d196e4d8865b0baa1734350942493c70f7421e49738b9e1c8490784db0c76253c139895d9946146464e494f988a1b4e28c8c3e8c77173c3908715036a18ec4f1839285371c844a7829a844309cc5b5408d8b9e1c84110925d0da60232383ccd126f635aa30dd20d1ad114e60ce890516350e861d08972893b16141a6855b06e612747c383c307c21ee405a811722fe001c0cc41b3869a06bc0d8895d0f3206ca125c3390495070e1b28217048a46641c586f91cc2070c30d86670cca1c1c29c85bc94270d44968869f26e9271628c8d3e92d303cc0174815854246ac968463786ca2712150c12b054104be0978139005d0a8634f82a084f709ec16b401b842e0e2c1b2801b020603d440a919912d2150431b85a103b61a5a4d8c4bd1361283e18393ea93f702240bc47f9849a1fe497b49f9860222624f3cc17016e2c6a295c3010a5527969c7839106de2dfa4f1c477215527860d781b102a5277e6c1937b19bd16ce36185b28f6f1edc1d949ab888626721d9c557088612441d9499d8aae12da3d4c8430f521c4c12a82d489771eac9f644ad895a12ea405c5ff0d011fa62c2817f0dea26ac48446558aba139a012c58506e21b1418089c3263a0394422884b04d21eac3e081d3004a0b52329c80b0ed90fb62ad8373112e02d4058849d07c21ee48bf917b01d33d1407442c7858e0fb22e8d41723ea1a2225cc393236d12de37a84b70fd10d5e10b838306ae1cbc2e886430dd214e44ce937282f7194c32a8481097205ec22b49dda7624eaa43cc72110f1276e3e489048fdb156ca2a40e9a5f21e5c416811701d21b143f649d98b36442a3f2c6c50fc9275e1b2870925e64dca4ead09d26e5274e0728f4c93a344bc20a8fa0858f0b1c4e7483b855a20ea4e7c607139b473c13446cda2023f8c228911284431c842e7822109b716b426d408d8d9a11dc1c9808c89b7197c26d49cb95ce09cc56849c9843a00ba113c227162921e62e78663267e21e4298863b11da1a020e3d25d038e11da4e3c5cf0e4221e431d91b68e5715dc395839a938b09149c28708838f17ac2ee81c6938314c40f149bf93f22414514473d8df20e2c730821706ba10b498380f30cb206e440c873c8f2b1ba42e885cf040614c432f87948283124c0a049bd843a258a4ddc33906560af24dcc6f72312021c29c8eca936f288448289f0936b124c57444d59e8a13524d9c37306e22f221a2c345293d26c62b3936d002126be19591b6935b2b4c2e08c04935712d43fb49a786960d2450e49938cda16f24c8c1b9091125fe8fb924704d125ce8bd917f25f211c40a48e9892c70e1c918495b93ce02dc501479b895e19843cd494781e603d4017408580020212492c25d156d2406390895491ef0dcc44c41e183c22c7a08ec6f7070e085c1b284890036031c05e80f5005e04740b048f38036040c24445c78b16171a475d20d19b5235e4a5939c91ab24c496284e4842b0df437a8214919f0ebc54348af8cae12543c548ad8e52483a44fc57723620e6a438c5770af22f42437c63f1bad071e123810f0d1105163568145038d07160dc86370492091c10d853f038a00ca0f4c1e90a1521065a1920d15911e6e30a868680271e6c009482793ee241451348179b9a27aa3eaca01016e28c23bac56710e11d8e2bb839a8177154c05d452b86ee14aa3a7c361104d1cde37c88f28737154c3b1420d87360832064c543019118ce39486328cb71c843ea42b38566233a304c15910dd181619c88408bf30dc44a3448986ca22b221cc021014d103e03b91e887870dc420740c98a6a0322176c57905d9021e1ae808687730d943218708876f0dbc1b9837117050d163ba92d285371c842e783610442080c29987030c760e4c2e68e22851f0a3c69084951a250a3e24b84931a29089e4828c1084430d84101870483c3241460d417b87720edc24441698aee15ec5d5414186f6256a06dc6c50ebd0356570825d15bd02361b086a90e05016e535849314d9012e22482208093504c4b18cc0805751f40c64021811a0d5c024804b0056067c441805b0c12008202dc383042e196c9158015106225ca025c08d00920e0c10b835700961cdc32280c50e9e0914933867100b60c4404283c32476429c7c54085842e05a202dc737042e0e0c933867501aa031444e83570c8a09143a7802b00b647bc0e787710b62264c147405b8ce2) (ReplayFast.packedGroup 6 0x45fc8bd81970f2e052407288c918ee0e1c24e40af833a049c59a8bc5015e1b4c18093b3024e0c041b881330456191c3fd829b0de502be099819d024e2cd401f830f011a35ac3238559061616141b889a906960e447c383e102ea0f0c3dc80b3015e1aec0a4917f22f603a423c8c8e84571c846ba889916a90856655872112b904ce0d18133042a067456c84a917fe305c183834916d608ac625858513ba4eac31b8175254e30243dc87bb02be1aec328917f0ede1e5c9bd80e5187e30e428883af103a2fc2115c721073e09c434e8c3f054e1464604920f1889085660b8127185d04ce0d18133172604cc65f83ed042a12a41388ce3033a2bfc1158305276908ae09983ed197e08542548271033a2bfc1308c5b19c616141a9830b078621540a481d90516063a10accbf024e3342099c1a30265066e04a808f22e104ce099830507da09dc5d88cf106ee09f40cd8641095209c46a385850d8a1c3c36488451a7e1eac25e82cd05aa092c0e983150502022c0de898d2125066e099827719e209f45d883ed033a2c6c9e28305069e159c69380b7042a0c540de827f0336191c2c286c5064a1b7425e88d5211e08ac9244325a1261ae47f0419b8ace1c844d7819a84ff0c541f6819d1636349c05b8cf106ee0c14313932d1ce60c94109827f0337196c216819b1a7d09fe32386c50b0a0ddc482876d22fe45ec3d392c2842b0fb40ce827702662ec49e2830518ee33c413e837709ee34fc32d86470b0a1b1410a87a884e3190439085cf10ba1c54193865f0e3217fc33f418f8ace18ea099c27107da159c13b8c77070e063c32084a9037a09fc1408421084e04cc14582a101ea076413482650cba198419581b52381109e002864108e6390c6988d1b0c263f1c33883bf1f9611f47e14421800a1904056823108e6390c6988d1b0c2642dc33883bf218211f4850428192524f6213fc5670e021a1435386a1072d063e47b8277176216141388c770dea23040be83ed0ace349c2ad8d310886063c49492cb258a13ac8de84b51a7e1fd4421948a831f2ec4184818e841f51ec4a7418f9a4e34c422180b70ab60e1c0be8567033a063c107895f0eda14e211ac9cf23ad083e22181bd016e156c4b8817d069e131c7e4862b0c5208ac210837f0b0a1bd48bd87f702a64bfc416828104fe1ebc360848a831f349c22181bd069e189c107895f0eda1e3c3ce87dd031e08d422d8121084e0ec46cc495fa8f6161437a917b0fee4cc425a86511222253e07083951d392446079935c841f3f3c33b8fc70c26083c68d80951ec523de1f684db04ee351a308c3290c210a2e1458131260523268bf92269183067413b8b1a87db068c1f6482184fa284a3e4c7c9275627743dd93a91a0d1f26688830d1b111e7e9ab83270e890fb61f68277197d0fb60ce82771a720fb458d451582be39dc2398475036e150c17a87570a291d1673b8473036e1c6a386c9c51a711bce6b585191ae11b4e67881271a05191e6a381271ae918ee32084a90541136e39085cf09b618ea150c0650541063e58d89e70ab6063a31bcbff0b26311225dc3af1a6111de2528e0e87db1a7c095937b23564cba1e8c149060e0f0a1c4c4a5078a4d52150c47308ea0f44223802e84971a9c46442218c8e25020d9c127036206cc110827518ce316ca2b8c9d0a32328c14d87e5195508860d98221069a0d9432182751956316c187830b0495098667183af19ad088632187210b9e0e24907808d0dc61ba466f8c5b19ae14c492e857f08861c7423b865107d906ce0ce8aff15de2b140ce9457168e0dbc32182210dd2402c34e8b3f0886160c07681b3161e396428c8b4d05362d5432b86c51d421fac422848f0e8a1bcc34441b388860674a2b836f0c8602341878b551182195c1ed8ea10fd6211c24784910e8e2ca4246809512bd06c6148812703620c140d986e30ace098425d85d505422f822eac6e30ace0a4437492ab06ca190c5d08bd5102a02b412382490a3217ac19985d517b512ee374869d0dc6159c32184bb193a0c3463344bb869212ec6838d79241a1dec3b7879f0fda4b6c14f44bb861a4dec3e48d0487db1774344848f0f21096641089e483670a440d88305024e06740d98258838f1e7c0e3879884b30a4418283ed06922e845bf82590f722792150c291060a0d245d08b7f17aa09643ce82a087db1c845f041c7842618da0d9c7211bc60d241b2864302fe071c44b89e5015a1ee43dd824704921dbc3cf81bb04264dec25d86f5059e06cc1f68c66897734446c4829f0ace1a741dc41c782fe0d245878aef16aa09f43628585263a49244228251097506c6093826103620e8c37185310ace14cc0e386d327561c3448487b88e1b0a442c98ca30ca6277a369c2751955071e371856705221ba49558643038d06c6093826103620e8e13a8b7e8363156c0be82c506920d94321837107461bd42c28307112e27941f083c3015a02c405a87b9024609248bf82130f2e054c03181b1082e1d9c2c9815484970dc444b89e5015a1ee4125824887471c841a48cab060e3ac44f24261833a09d45774221833a1c845aa83af167d07e61988339051207e2093c1270442098413b8c0917fe06743868b6b06021b4c625858507460092369c9010e4231143fd86d2909709e4659473f905a1cfc425426185220c1413b8c09033a))) (q (q (ReplayFast.packedGroup 6 0x3a54187894b0db5184e291809f0a4e320451f819d012a2bac3f28c63061e057c0bc812122ee0f84307c76d0dd6467a2eacb810a3a148c5be809f16f516e62aa855115d514e602580328a2b147463a44eb861e057c36b82f10c1e1442003c03b000d08e61b08ea8846f08e411b8472897716e4817449da80e0f3423e44918e421fea245c523162d11f628e943288f31b0c3e74469819e1914a2682b0860b0d84182445b84e62b4a213c51d0a462d12210c27315b50fb6344821b0bfa19a21e4c5790aee2d0a1d9c06507910e8e24b8b2287230864951437986ba0e3c2c6864509524bbc10d83790cd217f4399868886f31ccca5043258a4628fa182c6ab23810bbe1398bfa85d7147429180a7013e09cc51442a38a4e148c6b0429f8a3a029a140c51d087109fe25480cf0c8a237415842618aca231a125c4a927b507be0f78f75217607f484042098652417a00cc019002a058a0f7c1ef03e208247c141efa1d207bc7d542118422092c10282071f51092e7c682092229084684790b704223dca0efc1df12c227420efc40d0832106c7ca41c79f42101c7cd417580ae0f5a0a6c173277621ea08ed3b9224503c60638dc4815f03c4175408d811a0d9432180af23260ac497784a90436400408e945704064aa430a8e550c0e025421e411d811a02bc15886430952400402c90b9232502be0d1808d023a02bca2b814d111612244dc916d015a05d46938d3919e22ec469886c50a3234fc2eb89910366346c1d9919f0fb905d6046819d029a4f1424480ad111602bca2b916d137204741b98175179a2e845628bc517aa160422186c50ab612dc98e8bdb1086175c3ef8991076606cc5de4175811a02bc0a689b906161224056888b28ae45b40ce811d02ea175c4c881b306e6098436287e5105a2cd45a38b3f0f6e2ca20d9c089095e22420bac11d011a02bc0a689b9061606749e294571a1a16141b98175166a2d1c5a689ab167d05360a6811d18ee12ec12541b186660c3c0af85d7021a25ec0ef853e829b06cc1d140af811a0674321811d0dea02bc4458489037602b44798305278a05342b381b1197e2c6c6788bb10d8a0d441bc827d038e20b20d8c08d07721a7408e81b117422f345c98581042906c608e8373033a09840d8811d0b0a02341dc869d0429098658788971a0508561a486c5053e20fc98e414d811a02bc4798305091202b444581bb033a08540a68ac517262e8440a8bd4829b067408e814d03632bfc4258cd0829b04741a485850e161f245878b470d8a09f434f937f263902be12580af011a190c099821b0ace0ee40da811d0b0a0dfc0d98c771a4e34c422180ed0cae3a843f58847091e12443a38d1b091a025430a89e2815f06740d881b3197e2c6c69c814d015a4b443b6917f015d0536046819d03662c6c65f8d3902561a7c18483510c86091c0dd82a30f461d240a641b3836609d464741c7838e210a0d8cbb103622f12057c11d0f2e02bc0d9861b191d05360ce814d03661c1c59a41b183622e4a12cc5670d420ee2125c3a31761053669c8cbf26f62c6a099c56713ad0476099811d029a068c6a3414d811a190c0ce83650e421ba437185310ace068c69c85191a7e0a6c0a680ad042b2c6c6788d39060a208465f414d848e09242f583330dc104ce08e81a31a8e136c3908d39241e271208ec11d011a0d9409980cf0c9a466442e8be11a223604655819d06022d541a68258826704746fc838f011a04cc0a68be11aea34442ad81b306020034244414d871e023439086e90dc61a742988567267e05340d98d031ad614641538d71053633420a6c08d0e421ba42e786430baa2e4c101865f101504ce046819d071e2b145aa8b350e4206cc76186e2823b04cc1a6808d06ca053410a80cf0c9a464c2b592ef0952217408e83390666086c5f08cab1b0214540af82590dae0bdc1774215811a047410a89451ae90536099834d011a0d940a680cf0c9a21748cc8be119563604185825882f70f14800414d829a05ec10ac38f03660e8a0bdc8f3011905366ba84db0de504ce099808d08d206747524133871e067459a8b55158a21e40d940af9a6203b463b408d82660d84046885d28b202bc60b8c4b033a2b640a68c090fca2daa0a6c0af011a04cc1b0864110ba312c9798c3f0a32311461c830f02be2dac0a683af17e102be057813306c202348e086a30d52190497984a928b209dc5d88d390a3234fc69883af18ee0e5c31a8683128217fc30188b504d2274c678414d86c2470435186a90c820e5c19186351281049e1cb8024815f04cc1b0808d10ba19049798d89033a2d542ac94591a8e15ac8e086a30d5212a45f093df015e344418085c11f0e1ee4056917f08ea1afc22282730332250410a80e5072e511c13440af82660d84046885d0c824bcc6c494591a8e12a4142830f0a32363c2eb815f024e019499080ae824f51641b0885d1a8e19042b58475088a09cc4a08323195502be1398caa811b023461781a3024e305a046c1a3015e02346788bb10496351c3628d270b0a1bd41bb817f12e204cc0ce8b1b13ce156c482876d0ee61ddc8bf917b0fc232540cb87970e2634fc0a6814b013e34e4698844301ce05ec3ae424b82661c8414d87fb0e1908ae18e860d04d102360578bb11a4e067458d8133061e02346a3837f0b0a0a141b089050eda) (ReplayFast.packedGroup 6 0x4ba0b1c58d0cca0eb41c581a9026a0d642b788c306720a242d0407d8032058c93193f700fa49ba332c58d0e1a3cbc2c681a9026a1c1a2d0d2670cce19942d08203280a16f215ed2630e6e0af23aec57b10e11d26a2086188e8306144de4737a7f200543e845959bce09ac2d693f927a2165238ad2670cc219744c94713805a1a42386c35f23bd1c1e331838b06be1c1c38688c323f24a340ca87a513811c3619c88bf24ce36a49fc47078cc60e2c41282bf137610b46f393d12425146e32787b48a2f146c28b8a7c8de714c427346e185d609dc47346d3812605e2368cd2b105233a2365c9bf151107860f08d2a8d9309dc17546c1936e29aa33dc7050cf61c2235fc52318251ae633185650b1647dc36586d1044a36542e686ad079e46f2325c1db0c9515d62bb857512362e722d5c00504023e9a05fc21d01e6111c05f80aa8aeb15d42d5469f89da3bfc15dc60d0a2108862d685af0441037644980dc855b0a144b1800105750aae2b28787292211bc25f822484b720ec15682ab04b519fe29993128c7318e46d646578e823d5a323c339065618dea208e1a8c63272491545d586aa19c496c82690672087c30194410065172e1a9855503150516993814510d1115622a850c88cf12a41b0864123821aa435183970c6a09a4341860304050e9610b835d1031098e25e92e88453033c1d240238042008c0d180a68043008c13181a301ae119c010855302822a62010c02108ce0c4c0cf872f0b960a6c22680df11e224dc17580b7120a3f8c3b6876f25d608a447f44678346285c0d185cb0321098e01181a301ae119c01182630baa233c54845d58baa25444a683af1245175629188f1075e2a4a2c7c523166114562938c2088cf008c0d18a0d0a4e148c50889511415008e06b827502f6035c0118baf0aa60504697402382f6008c06b82751a49110656480bb157d10e659783af16710fb668487e51b150abe1a682a1812a0c2c1cc417b854205ea0f4d1bf03d10a8613a80d6846f148c2938d4c82f7008c11b809f27fe05ec15082af01ad0e9e2938b10855f050404f8d328543027c694423781ae05ec444829b0c8d05ee06b827502f507061398b6282f72ecc04f88a081a709cc61b402381a6008c06b8237014e070415084a904e6311ca18864502f50a862918d848383029c254830506c2470442e864105424bbc06782470382086445182af012a044c2338178854319fc150423781a6008c06b8d4106c221741d38d42836309cc51340f1875e3452069c5d50046035c2c681b101a61ccc0788237033a03ec1f684bd12a2497c21c84410b1e4082220c0ed153110e631b892287db19fc28a40f186ba10e4254864525de0fb4a5040d381ae008c2ea81b10b16175c069823706ba10e432292ef019e18c4078886f0a7e12a42e6815d1d2a49cc0e04237846e11044a886370c9b09cc2938c1e8c6f03b49f884950c2709cc61245158a4635ea220c2730843148c62042eb8a4628a211bc5550841034e42c85d706be15b409f8613033a04d407d81950186034c44e93fb0bae14520d8c3610c820c148e086a90bae1934175843925de033c12380f10a7e12a410c82370362228c76d92a9055e227404493f701050bae14d86570ad6190417584a90cfe24fc31b834d0ca6063405684751cee110422287e912821ee42758273135919fe1d782730cd3148c62146578aaa15445a583af167519360ce802105d518de2918d7c8bab008c06b85d50c9a18dc323464d860a191e291863b9a5a0ebc69e45d58536175431bc9510c5118ae2938d148c53149c68e46138e6e36a22eac29b1111145624c83e9111e3a5210dc333064e4bbc21c40238046035a0e0c4690871008e0118275175d008e0e0851512a2086c011843886f31554563421b84e6149c5b041c18bae070428a85d50952184c1ae864525de0ac4067886f08d2400410c821b23ce3a542e683788c37148c5b345fd8cd217f4344451583822eca15bc527174d070628a83612382190497985d50952184c97782b108d2086415b81c1055e02543c246138a4609cc5b345d580424fca2dcc5550aa22b0228ac64125e62282251cb15075e2c7a150c5231aed035e15081a301ae317428e80d7189e128c150819d15be0d342aa8b7106e215ec0bf89210a46145462f86f504fe314c62a839b0886124c40888130fee4fc43af917f0ede1a3c07580e722ea063408d80b50025145606b852318ae196c62c44a381ae317428e80d709462b7c5f28b710af631642918c570a2a314c482876f10260e6c62a451581ae0b342938c5089470674150c0d71465008e25e85d7027a0d7425492ef056219142b291c5104608640e082a1004622744fd432586020e620a5c4bd0e6e052ca3740d781ae0c940d18a44864b068c2e5832481af17542bd80d718f214742938523194a321464f8951192225942518cad19320e6c2498a45103651a40ce87c10dd620d457844a386e22164634830102962bc41a6887d1489052e2c586f9097a25442eb8181033a15a46d4934100424c5c2a683cd109d035e06b85150a3a148c0538c9b033a124401f8aed194e1f9463240d7813e128c06b40078af645fc8bd92eb22ea06649988f8707c2052c240800689470a6c04f85d706c2149c2918c811942184c2dc9451026a0d648e0860901a6128c43581790d46)) (q (ReplayFast.packedGroup 6 0x3e031849b0fde1d6c94d800e8767147466e43ad860e22621cdc763157d0d56291827716cd0d0e04a83258fe25202191c523171d0c860958c1326f62fd2095c9050b96348c0958cb886274b4c5824205885a0cac10242cf8c821c843318684857b1ee4a4442bb8fe25152159c2271a410ab62b2854d088e0982077c34f0dea0dcc8e880ee8553310c6858d6f06da0be444c429389261d7a143cb1915da09cc56b426d936a2b9a135d2bd057d098e3468624846f204c3b78273285d06be9068b3a8337289c1398a6c80cb13bc21340198522006428e8022804b03b45304019804a01940cd8019033a06bc558834b158e067401f8ab7068a124456441af835e09dc0cd422b8a3a2f720d7c1af004a2db20d7c0250336019401f809f04420d342488305035e14741a28b9e844314745b4419b804a019400c81a31766068c04f81958a3a2eba012c22104ee0092055c51d169d00960558221003201940ce8adb0ff64bcc01f84910cda2b340128adc815702ac13b8220815702ac0e88221069a0dc400c8065027a1aac97983051c7e13a417b819b073102ae110801900ca02ac13b801900ca08842bd819d013e065409e8c0b18761f941cd8c4d0d7230c2110c0650032088405581a3007e0642110c01900ca06740d18221020a027c58e42218032068c2bd8065044201f40c88555034604f42b383610d561fec9798305092219ec33686770dba48f41c9822b0b220a3c04a843d087e139c27683eb093a13044b4826884572044409917b0ede24143688d24844300640d18065013e306404f81a30af604f41108629256a34cc1cd8d288443204440983a10ede352448286b91a51074628e8c46832b206c3e0830b286d042e28e8d24820b147458c40ab8bae04f4142830f070e428c0af88b5064638fc0bc86cf0d5a042c04781050d1a00cc017826b0c4602aa0c8c51d1a81052e56d85c11815050e8bd92d3143d0196032819d0031040645c8d3480cb019430d8065032a050c48080650202050c0ca82fd03a21afc0a587e50cd1050e28e887480fb147460a406580fa42a403e8195028650f42eb890103a217e40c88065178606bc48288990eda45ec375946680cb0d8432082210ad6470425484670d4603d41cb80650c6a1a0c23a82030c02262a0e8c361061e1bdc1d688250d460a148fc924321460e1c0af83230e2506be2fc8ba513f22f220a1c2fd114101f603e81af069615ec0ca83610dee109c4808523169622dc1a291751616052418783ad028506be0ca82fd091501f629181af032a08ac1a983610aaa01f4106857b0dee22dc8ba87970292039400c846704be08dc0e88d0084bf0dc4482860f113108ae1a981af0a4606541b0855500fa1f94106c37105460a84551407d8cc61c847d9831d0c1a17fc03e4143828605e2102c6630e4208ac7d941af832a148c17e8a6f05fa4bd428e8d370bae15ec0d78d23120a1dbc409839b1a5906be257864108ce02fc07a83b3005d001e2bd855510a616441b88007035e0b3a0e8c095061e0eb40bc419588424fd40ca8942839b473c1764195832a0d4c47181a311120dc42918d8b12e60fb20cac353027e238c44483710a4614742938d851abe216404a83251a1104fe1aa83131e5d04062918ad48033006408086f706c2050c0ca813506b205dc9028331067204fa0cac10106c20a4c8f84143850a0c3c0a14101820206540cf8a74832b2134471813d145e14740538a170af627fc2938a83256a2a3c41b87cc82c7148c28a414b8a46301a0a1c3ad25c1040600c81010d9236a40bb88c30c0a0a14198813f9e06429c8f44101871e47c200cc0190626040414f809f11ce040414f809f0d91040600c83130b1a06a40b6830f027e1ccc0808da90a3a029c51183211262050c293863922b20efc28888d714d1050e13b8a2e827f0064189858d035205cc14f81011b5215a40a5410180320c4c37040fd8a4633b207cc14f078501f613481010d0d00b627687d10c0610f200cc0190b1a1c3481381a9026a16343868019204e06a41ac88c3051200b4497826d05520e4c09f8916805b16343868019204e06a41ac88c306720cc42b78714803301f41c1802d0b1a1c340b19377003204f40b2829f03a23e2c0a18671032a09a491188d1070604bc8d4821d056608343388f2480331c349bb838302f200640ae85d701fa38fc35686a5072e03e4916863104d2175410f826309da1b7c28d40f987064f4407c9263039a087445f8f21041903f607e8f8b0ce2165494c826883a313b42889223218e16c470f419584ce0ce432391e30d05051627682bb0fa101f62c681a9026a05e4016807d1b524a34302840f066248b209fc603027e267c7c7413f827e1e8484a413f840a074485f407d805a058c2c68733035204d40bc807d02ba1c344b582bd066203f615e87d1067219842ca407d8b1a06a409a8179005a1c3400cc01924c60cc4143807c805b04fc2c6870d26ee00b409e8165075a03f41a18341055a207c6d7402d850a428c1c38825248605e48fc9263126200b40af93d124b6065435288810289065605393f92386065421d8516832b19f421b8618827f0a141c3858d0e1a058c2d181a9026a268c461928d23f2498c35b86af032a4f9c09f8963275e369412f854f0b1a1ccc342848f0eaa20440c89387155d0eb614290a30e82) (q (ReplayFast.packedGroup 6 0xbbe5588abd04bf2acc11b839a8297001c055825f012a0edc0a5840f069a10e419285550032035c0a082ee887310e41a683b7064910e600c80d704e62fe2207c01908ce03bc070840f08b62ba20a5c3b70032052c21c81c1074622c405b876316c907060e08b7688732af42208ab285572d645b780bb16c9097e00383b70156097c2aa82ab0af610e423888b10b221d8c24b849b18fd11c6293844798fa354c1d78d4a8873006406b8447075e149c663425f803211c40e640ef88722b9a070c0d7075e2bea047c5530281001e055800f000e198c134838b26ba023c04a84af022651ec070805326aa2364016408f840a50a4077825f094a0dc42bd866307164d741f68591091e023c3b787bb291112962bd8019066212942c88763092e331a252c01910261dbc4828c008663149c662425f84be2f3c3b188130ede24145b6425f8a4e2eda077c2051275001e07784af012a044c056800f07ee02ac00c825f00920e8c0038371064a0fb459b87631681097e2578095022602b41fb80190ace0e8c1b8800706920c941a48019015a0e8c2bd83ed04be1d8c1988b43167a277418384bd16124a9c10783870ca2244212fc34916720d142c98307160e2ccc9538387097a19449ae820e800f00641d1857b049e12942aa94550eda1dbc4098591000e1d8c5fd825f19b5001e66a851d000d129600c827715950e8e10681cd28aa1dbc3dd881306f20e8c3b193ab17a10e8e4d9948886f32e2c3b18b8c839b2ad455e8ac9081e2afa077c0ab01de0de41d181cd0a4e30746138c1f081f1cac9d541cd869a0dc429383ad1aa6147418393ab039a353a1d1c0190746149c5fb43a38a4e333c12f8cc486f302ac07788e106f215ec59083ed0b221d8c1d1437980320a1a077c20d084e21c400c80ef0b22244c2498495176d03be409881b0ede1f040e880ef04274eac5b740ef8ede51548bb817d120a03bc5e441d196b624145c540ab801e12a4055827104260de41cc827703a10de6254827106f2149c30943798a4e3212109c019001e12a40558271017e198c134821306e2079c49d808f0ede1eeca4485271999079e04a83c50732079c21b42878a4e2bda109c4a9017e09c41bc8ac7011e1dbc3dd88130a3a084c2c8828707322f72143c913092a2efa109c5770aea09745c640ab8156103c14383b7055e084a24ec30b0b49111e1398c028427084c22383af0c99126e1398c1e888f149c22342138aaa15ec22680d70936147429382132755126e2938c86888f09cc6134287881e02ac007847108ce111c06b859315e20b34143447195ca111e223846795ba09cc5794447875e116a207c0ab27d10aae2938b7504e62d820a5c019081e2d6a08fc273156502ae254800f017e047c055834d011e1db43b7917f0f7645d49c7814905ee111c04a83c5057a10dc3e281e7055609a43b2865d05e206d413b814a888f15542bd84a9017e023c3b788130b220d343dd938f0eda093c22680190a3a149c00391968157003c05f84a9088e02541e282bd086e1f140f382ab04d219740da80aa888f003c00c811f0a3a149c5678b2d15ee2c9c1a593ab060e0732198c593168507363dc81cd10a9047e05f84a9003221c40958555011e1dbc3dd88130b22047c04a83c5057a10dc3e281e7055609a432e81b50455047e489849517824eac5c4408f8aaa45dca2a8121015a044c044808f02d600bc14584c1023e0cc419c922a82572b2400c8ab5017e109c15e812a884f149c55d43eb913e24121ccc095094a0f1421b86f9097a162c95a82bd07d204c41aac18505590c96183839885f3149c59642bd812a0f1425292b5086e0fa41ca42bb8ede0aea154c005200a044a106c5550aa62af2095c5931585003e00c800f121a22842918b1718260834691812b0ede204c3b18d2c841b304c00c84a9041a31cc1548d17012a34b4906877b0ede0c92154cd2d05430dec076849501c508362548cbd0af634b41068d17012a044c05687430eda1dbc8bf917b102616444958d3d040a34ea106c3f725e906be906876318dd058e3b1892b1a55003e1aa81af001e08341a68371060e0e6404a8162841b00640a9c52317f9003e0d78371001e148c0a9820d04e60aa412f8371054108361b8820d04e60aa61d68c8a841b0d341b882a9041a198c10283ea85530b1417c82a9113208146b641538aaa0dc42bd844d02a609cc2c994890a4e084e10987b885430af4127855506e215ec8bf917b22ea1c3c27c94890a4e084e3df800727f9054e25485230032054c139855506e232841838c9f1f0e1904390885d073e173c056879e82a70064150842d0cc6081410982690d66054c1f5cd09131e14746c2415383a60d341b8817f058a09f417c825d0f7a0e643dc86e70dca13f479c815285430d34106400f835e0064291834d06e2149c1508cc8800f0d341b8857b22fe45ec00381990e22120400741af835e0fac2918b3107da1d8c59d442196721d8c5a1440f84e6035a0d7c37107d6103c2a8941d057a45fc0d7917f22ea05248bd864109520dc42bd82051696164c388870f08e22d1432886bb05da4d2c34191cf084650ea207c40f07d60dc42bd85910a460af41b8857b22fe45ec0cc8421035f06bc5754421967612049988b4b040a2d22007c3710af645d40078198881f0fac1f6c37111610fae00c852315f9) (ReplayFast.packedGroup 6 0x5a405580bf00ee01242aa80e50282052c0cc877b0ede00ac0c580ad024203520a0c019000e007408f80ab017e01dc2aa80e501e603d41ca8d490f2e1dec3b7802b015a0356243862880ef12a42aa80e50c8203541388141031e03d403b807b056e11f417489c282831554095826d06a205043cb89c30ef61aec23c876f02b2063439d9272828306544cc8cf4817f02ac00e8169023e001c05f801d111102fe072801902a602fc0a581990ef61dbc4818141075e242c31d41538952054c167895682a715ac32085550f2e270c3bd87810d764bd4a0386bf0ede2124a409331015a194423a84730d06108c95740d38a4632f2055c01d000e006450488a1176612a45d580bf01aa2ed40698ba701ea12540c780ab058e04ac5d786dd0b65052e1bf837b18f5050606b937b18e5047e8f8801d1572001c072811f1626052c58e8b150aa6124c0a080e315c60ddc43c8b048297007458f801d15720dfc08f8b130aa6001c0728b150926038a059d2b5016502fe2548271017d047e00e83a7163a0354245401d8b1a06a408f8007003a052c2bd80e506e206648bf87b90aaa4fc400c827729122fe42498bfa829715ec072837103321dec3b79177024215548bf87b928aa02b49f88277291200645fd849517ee121c0a9401d823e00740a5815716c60aac2918b6716da196c1104157823e00740a581c104e60e6a0a5c15704ee2d8c5b2876310361f0412e814b16ba246c11041d182561dd40174157803207448d88378817f12a432087210b9e21741cf832726ae040c3a2401da7d2047c00380f301ea055c2548663017e1554102801d0f761dbc8bb945526f604840568bd7090e084e2938bbe803b12a433180bf040a09749fa8395003a08ac29392b51735081600c8b9482af155400c887104ee2d6c5b2814b0f761efc3b787e322ee51549bd8591024202b45b38495090e2d820a5c01904262d6a00ec12b003a00ba095c1570515047e08f8007025615ec0728371033245fc40887b90032052c3b1948915f5052e00c948915f104ae08f8ab1157a04ac12f8abd00322ad455f8763158e206c43c87c1124904ae08f80190399047e8f88007023e15ec0728371033245fc3dc801904ee5224565411f956204ac08f84a90cc602fc563412b9562047c09590a8817f19043908684816702541c440078b1a001c0d44013816e287a007c76d0ede0aa4a3a40078166004c003800f017e15540a5820500fa042e1138d3280fb006432d84db00fa042c65d8d2f09ee33aa085c2bb0ec6042a15dc811102645fc3b7920d120a31ba150ccb90282035a113cd29028231e2102c14b017e004c00382051a66089c409823783ce3062113c7631a51079e3b789051a51052e05f80b30026001c00784a904e2052c0c8c1e7073206420f3c5551a6631e41508d1c8297003c00984a9000e198c13481e70576003c00984a90cc609a40f38271017e02cc2bd80071a66052c68e40bf8166004c003800f162a02fc589855302822b8c1028b1c817f12a41388b1c8167001c009800f017e02cc2548271176502fe1028bb28027001c05f8013041f078405982bd041e08dc6388d210ca6089a11bc3af07d631ba107cae316260c7c58a40b396be2dcc5d48bab046e1d8a009c2ef0aaa0b340bf80bf000e4d2400784c70032078437a837f0166004c47e8c0f17ea1d8c249844306a21474408881301c61d7c3fb917f0ede03ac07386bd25f2062c08d84ac81670b3400380bf03c20bbc2aa9349001e3484113876d0ede14748bd88131a5e4cc40808591097a24243288387091e0a3c9ae8095022614c4107401386a60dfc37a855502fe0c942c880e30ebe1e2c408881301d6039c241917f13c21dbc9b092f929021a3c27d811b0166004a192c555091e0aa4147876d068507860f08d2b113e34d2177c2cd017e001c9a4800f16262c7c58a837f0dea154c0bf84c70ec6124c221881101c61d7c3fb917f22f603ac34792f909f6046c3d8876725a60552166c0bf000e2ae4082cb5f175224143b788130ec62eaa05fc007001e02fc0698105059a03546998c79075e3522166c555056e149c078c0f118d90af65f483af1821052e24a814a856f31ec68f82a11a6904160078007017e034c2518ae281a72ae45da8b730aaa14745d78bab01a62e9c1668bb281a70df445740bf800e003c05f80d3020a0adc03e82bd0577149c60642b7817e12a49a4814b056e0aec15e8190857734cc24a8d1c856f12a432080d5032a18ac1a985550aca125428e8d19097a0aa43b69481031602b40909057022611d473b882302d611149a580030a190aa68bf917b125509b62938cb6832b347c24a8d348297155400c859110261dbca4080ad045a0aa2082c00f017e001c1d382bd020903562548095078a1f142b2864111ca11da069c00f000e2ecc0ca80ab859a0ada003c00f0156001c0a582ef01aa09b415d82730aaa050461d851d0cb6034a15dc0d705760c943b18bec864b206c3e08bf304ba136c5f342bb81ae0dc41d6426d84da15541928c290542483460e877b012a12bc15d432584e609b6648851d0cb6323206ac2ef0296001c055800f1396154c2bd80d50282116a06ac553003209b42c8881b15e21f0426d80d485df001c05582ef064a00641cd836f04e62d6c5b288b10ec50e6e5ac83eb16f10c9605580070381))))) (q (q (q (ReplayFast.packedGroup 6 0x3f206dc3650c86173c39081190e061a1434485310bba197c101803326e61a4c199871a813f09d455940658042506c29185271656196c59240218346001c0108b15163e2ae41d78ae300ca2044041c5230ec62c5c5898229074d01968bd8e8106250086003814101de01942a980830042050c10b80e28107055c106406581de050425780950792001c04f817f0042085c0418b4316060d749778b390616124c3b1844327e22044409881b01ca45fc3ef87c1022645d49c780ad02922d5c18d845728ae1fdc1d88065096a2d44a0181b30371020e003814101de027c010821706e212bc04a851d01b60d74644803725de04cc07085d7128e044c05e81b9113a020c0ee808103663a540ec86db08aa0f6c9ce84bf0a624c42070cb3d169e124c47985c30ebd036e1b88afb1602050c479849301b62bd2010c37101de04ec082802101c1027e55a851d00462b0c563809d1116027c2eb916d029706cc4c840ef828212bc04a83c9000e0a441a4830702a6154c0b4837127d6039408980cf167203bc2c9814a82d307340abc2290b71054e18383490522050425780950792001c0a9837127d64e3c291851d01ca1ee43df811322f61f8c067859108420aa44ee870f167a2d0459d8b090d760bb41b2825902563a541f381c482a7073411490a88287085c42b81328283506c00384270286050449e8287013e24ea0a0c2170a3a05042a9814b1672215c5ab414b86e252243dc821713ba4eb4740821b160d05061b894890f7e1f8c0a087b88287001c213837102760414277802301c252243df87e30282154c13f80ee82830f24293859105f20aa4591413b86e21ee4a44813701c104168bf917b020a135442041378a3a008a099c217166e047c2c74131861e021a08fc6430265041657992ff15d903f6a148b1d166e2b1c4048b40813b1914158809d019e46ca071cb01166e0d7497740e1956a038458140dd8df20e2c01b8e610386251c313864903f2017c8c340d586aa0982064c33913a9030e2c18790803314f400c40bf895211a2059c7210639027613f824a80f31c843ca405b86e2052a01bc0c707490086277802080470a44011402b818a0e4200cc53505b1001e01b8007005628ba003c00706b601e42b3809d0e4a46dc3a586a1070a006402d83930cbe185438c860d25aa037202dc02b000e0d6c03c8567013a1c948db874b0d420e1402d858d09660e4c32f87190bfe1a1a04ec09d000e0d6c01b805b005628c43978a27144a0ebc3b18a1b1022050c1889376813b001c02d819f006e2d8c5b2876310261dbc0d1943480b7016c0158037145d016ea2c8006806f001c03c805b016600ac01b80bf013a006428e80a7097a030c1c287290b8e22b42c593cd03d218cc30b81c901b9030e2aa8a8f0186241205fc07900b602cc0158037000e067c2b3872f266e189c28e809d06b61c1435083930c2a037c00c80a70be602fc0648a87104e02dc3b68ff322f61b9c41640c998460ebc5268a3b07064f0c4418a5e817f2a446118a9a806f016c05983530aaa006403c809d000e5164015819f006e18f405f8121031604c409d851d014e12f491b92590d623a5437d880f055a162c061c57b1532003c55740bf9b824ac425f86b0816700ac003819f13fe00ac003807906b61cbc2b38705266e1a9c31780b313360a7a059c0070056016c0cf80190e5e0d6c50089ed07020d3c1c1930f110627ba04ec079000e00ac04e852715061cbca2c8567266e29e43138c2314f502760158007033e247203ecfeb0009016e0158a170056001c03c819f28b2503406f872f00b6159c1ad8019265206f47e74079800e067c003802b0a46284403c9459154101e6426857b0d961dbc409836b0b21016e00c8a068057068c003401d80f200b2003c007005601f400e80bf018602cc09b851d014e288c1d88a750aa615ec1ac80ad00b6027453640c3803a01f450440bf803a1b82059c02b00fa007453540ab8bc61ac203ec0bf003a01f413b80ab07da02ca055c01d04ee02aa05fc01d04ee00ac51240b38ec6289a055c019143901f613b801d140501de1b78b8080932f1c2498bce805700ac00e80070a4629bc3ec88bc805709dc00e8007005628c444a8a2e805709dc00e8a030af6006450e89a7000e00ac09b856d030228bc37b836706b2030c2c9834527560c1c0538a1f0f724a9c95a84bd0c120bb4095917f0ca2289c064826100f61f1c40e920d143500ae13b82eb003b0674003c11f0aaa00740b4802b000e016c2c888130ede1b02003c02b003a05a408f800701ca041403b80491a6608dc3bd8813035e1dec40981990ec60ddc674851d12363492024c077003a047c01581050092001c2b385cf0e42196c03e80f301ea4cfc1ca853b08fa139c3cd81b480ef007408f802b020a01240b4855502fa001c07281e1041e1bd407980f5072a0dfc3cb89c301c61dec8bf87810f060a3c3b7881110920acc3b19331181e11ec29784f11a4a4b4c0f381d119d10126015801d02d2047c2aa800701ca006445083210eda1dbc8bf88130f2e06642c881e106ee0dec03b80491a66124c6944077835e31c2024c87901f900ae2c681a90156007408f8007003202fc03b802b032200ac00c8007003a047c05580bf00ee03cc07a8395016611f42c584bd03c6119492c882280570064003801d023e) (ReplayFast.packedGroup 6 0x146402440858342001c52a819f0109021e13b8a2c810b02142c98020810b001c50a8aab155a021427b8a66810b0d9c2b789c7010706840324077800e2aaa032c0071486067c13a802080b72854533857f060203e2024c007026a28545558a67153e0d6418086c704f61d3a01bc00714a9008e3ac8a968043001c539401d842e0e1c2a08397042e0e1c2a091a503b602141d58244801b03946cb4007801a0a04003401b869e0a72007c32928fd00360d1801b010602540038023001a198c257801d0d2d003600d800f000e008c10b8037001a0d7497780211a924b4c679402190921f8c69487631a650036007801b006e001c006802104fe15546a4837f19e634a469986c5052500de010800d01060254024401b801e008400680070046020c04a801b009222242578387042e0254095805b013d003e003808300ee023c01b80070046085c42b8021001a020c04a8489111623cc056916d001e0124a0385d7029501261b8849c801f034c2bd855506e21694a2a8301196a003c65740378042003404180950a4601940478021001a255c2bd80230aaa001c24480ad1a5a003c3a1400d834600345d98007009200345c394571141003601b800d27e9006e1ae8217061e021c000834709e900360108049000e008c10b8857001a006c06e837901222e12006c021000e008c2aa88f30bf212245cc800c806f01240038023011e00dc39e8b94806f00840038b95006e02742e08ba2813b1ee48bd8be325a62e8a01bc03702560c3c4a384f5010d01260248bb300922284047c0070046085c08f40498046001c04780490a460a4410b8083012a198c257842d0d2e027400ec217003a10b204ec4af1236016c28e8bd2811f0124010852305222f5c04e808e813f044c13281d90371027601080070046020c04a8187095e09fc1d1805b0fe1023e1a88be3068a2e8a02dc0f501e602541ca812b128e0f349aa84e9087e057c9af88cb11dd0126003808300ee0a440038023042e215c0108187091202b41d1402383460084024805b000e020c2aa851d0046023c65d82a10452034a047c08300b6035c024837b055e0082024c1a300b602cc041804900b6023c28e80230645023e010834d000e08a428e802317220de446c881b10a22e1203bc4af01b5016e041804900b6008429180950aaa001c0d184af01b6019469d8229021501961b8809e80b7068c0038049010612bc06d852300b608a45eb405b976601dc5e78763178d01260d18049013a016c06b80070a3a008c13f806480b70274024805b0042020c00380950522027c13f80b118f634ac0478d34816331e41d78d32813b02d401080490aaa001c058851d004609fc04e40b1826e020c02480b50162035c003864306ca008425780950aaa09fc05d80ad0492091c089821922da03fc0d98523076502c606b80210aaa001c11494570ace0ee405880ad013a02eea2a876d0ca645fc47540b58042020c04a804900b6027c291851d016a18ec63940b5800e020c148827f0af600842aa8567077202c405680c7017a1d0c3b6876f22fe45ec4098591016a058c69a40b58eda45ec2bd800f1a5e0404416812b0d763a5401740b18c860d9425780950492091c089821901fe005485c409f860e1692024c1a3013e012409b8b948093001c04f829104fe00845d9875d0aaa01dc0248590813f068c04f80b1016704dc5c340b1800e027c09b80d7171a2e5c13f80bb1715027e01082910aaa001c13f809f176a2dcc5d48bab06fa1a5204fc291000e190c1b28083095e001c04a8021030e0e8c0568249048e044c10c80ff002a01ec46d40838a4e001c0588083042e00840d1873d085a027c0728bbf199a001c04f83511a3a15ec1b88a0e8163068c29380b301620384277817b199902c60418527016202cc05a8c850106008429381a306a202fc2c585230af6347467e8d5f07a21ad413e92730f721aec3d3837481c314740118cca817f14746b140b58a4614746af88d91ac502ce04180070162149c1b2872102323aa42b385231aaa32040478d4c8163084c2938083000e04642b385231775027e1b286430e422604059409d854232ea03bc81b0f8201dca4440838346149c04180b11ace02740108bbf19fa1f9468e409d804215540038bbf06fe15e403383871d023bac04e881103b6076404f85910cb24ab41988493198d02c629380070106085c0108555091223cc42b80ad0eba02c468f8bc119fe0dc423140b18f26155405880b50fca1b14147875e816b15546738cf7001e5152058cba7120e2e6a041c1a30a4e02d40418d66813f34740588d508107163405a87330a4e0084003809f0c8a033c25480bf010611148f540b58a4e008405a8d1f1782321c1a683b71ab615ec076808f27d6354c1518307060a333a05ac527000e190c010809f056212a405f9001060a1dc204fd1a7013e03c4223851d004602c406b831f198d02c63f285550a3a0d342bc86f502fa0c1c9d58f8707c20f0c9f587b9016202d40918063250627843f3409f974e2ee45ba80bb176d020e25486450bfa5282010c19d0041019666c8cd3063e3392010c007034600840328ab9162a020c408917f241a2b8c10b842d0206122458e40658042068c0038065095e036c04f8217085a039404e80fc813f027c0038065004212bc06d81a315e204dc13f8b4101da)) (q (ReplayFast.packedGroup 6 0x5fc08e83af0aae12dc07f8a39014e20cc046414f827e29ea080c0f1260205240d0813f0992292c080813f06e60c1c44b8a78829303c43968239094e01e409f80a70b26292a0a1c101034203c208ec0f10fca047209fc1a501e3027c00380f0827704ec8b286e722dd04ee37686e522cd04de2c2837f22fe45ec97c870f2916052435d88cd014d04ce0d381a514d104ae299907e824f161c43141239bce4f8a08fc95b141904760d08101820206944f9410ba552520a061c443018503fe09d81a514b903e61eb94a507a903b63c485e9036e135c22283d681c719cc32b40dba49e3b7205ac1a3033e021e01081a9010e02d403b40378352021c053803700ee0d6c08f80e311063a440b14037814e06a408f80db006e03e40b18c950d8e053c3be87ab060603b207cc1a9010e134a06dc0a701b601da076c1d5027e055a06dc11f09ee058c0d48087016b0d6c441408783521cbc03b40798e5a0b7a027c15f0d9e0a3493980da8047067c05a4021803601dc010811d00461ccc03c81910e7a013a03cc01b004204dc011873300ee03b405d827d023a0c041b68187001a162c03c80f302a620d433187b922fe1e9c4bf80e5040a0662011c01b004201dc09b8023010603f40798583010e03b60ce814a810f047417f834d04261cf40c84083823a013e13a81528047006c010811d00ee04dc05d80830046048c0ce814b009e054c03cc14b04fa04741b680f30fca4ef4077812b0b1603f490680790efa1eac16982d502924df203cc17d04fa0d241b6920d01da160c3bd877f0efa1d1c3d5825104aa1e64296848d07ba1fe2027c95501de1f940794049842e0424087886d0c5a0992011c01b0042047403b84ef0405008600d81a300ed006e003802100360bec2f78357023e03fc0998157004600dc024937a8047001c1ab80790045006e003810b00360bf40cf80ff023e001c0ab945902862414024c76d22fe483407c401b800e042ca2c814306b61cbc0b18037033e0d3c07f81bd003604cc2b387050d3a079c9954021800e058c01081b300921c84027808701fe0d3410a4087800e038c0d9802106da02d408f8585105a270c0e18845062e0d2c3d582d50216094c45481570d521a8c0934049800e06cc0108087016a01242b780a70dc6047c14d810b01c6013c1a5873e810f001c0438219000e1b8c2b381330dd21a7407f802102c6083c15380368433008407f834d03660852043c007010d085601080e3009e070c2c080f8842703bc08e86c50385008e0278022841f124414d8133041b146405342058b0603f2101c19d001907e62b0800683d7195c960888703d6247a0f4c4bb24c9079ea2487a283c747d4a2141e1911a07761d480572305062e266818a813b1ccc04e40a3a74a028a0edc04d24f9071e8ff83d5009a05e20c4c1c7083610642008f9c80ff01fc17a818925cd071e0e3841f081245020ecd0d303e203720a8d16d058217940a841d1a1f244342288fdc839b0c3c75a41c9867e0c620e2c6c303870dcc6ce41c18ac21f2a0ddc5030b7e15320dcd41711f5041608280070215040e08181a513d106d619e80010571007600e81a883670c2c010418f8bbe1794344415180ae0f6a067c18f019e06bc0ce800702960544433876d0ede45fc3dd81b302a6483407e41b3800e052c41a82f7036600340419387123603ba0d9c83505ee001c13b81050e7a03bc17f9387026d022604481e4835f068c05940cf8762033c0cac007020a068c00382770239064613b8104831f001c07940cf819e19142548472831b10c402683d8808b08cc022418b88261f0c8d68140811b0e1c36b864a802312f42b086f70b0e171400889b10a9a187c09685cd0b6a132c303824c800f001c046417b800e100a027c007009d05a600393b882c7001c5334157800e290a0a9c007195105460038d728297001c5a94143800e2a320a0c0070a5104ee0038cfa826f001c6874133800e2a7a095c0071b0d048e0038d8c823f001c50a411d800e351208cc0071a35042e0038a2c820b001c6244103800e2b62080c007165103fe00389fc81fb001c6bf40f9800e2a5a07ac007192d03ce0038bde81e3001c6b240ef800e3642071c0071559038610381fb2101037687490bb03da445a037c06f1be1036e359869a81af20c40a840d38e4e483a063c50d2512143a060c007034a351205fc6fb0dfa00ca05ec00d0167001c0468d44801b09dc059800d000e02fa006c007018202f405981a516a631246c88bdf060e0d24003857f1afe001c1b888350eb21ee4654917f042e003421640c1800e02cc0d28ce0817f06946c640bd8166069405d80070b26363205dc00719c102ce00381a5011902c605880b2816b068400e40b39266445c375916281631a7437289330dde4462056d1cf0445027e0038a80803b0074043c021000e021a04ec0070d660472048c8f926cd023e16189cc810b001c1858309197d00760cf801c8107001c9d34023800e290c5568a1523aa2a5a00ec1a1000e2aac003802100460d8c0c08a55142a0c1c54b858310fe22a4556869d111612240dd85eb0182085400e8a668047001c5398a55060e0d2450a8a43000e0dbc011405b833e01260d08077010a068409a86f706b20084024805b050a0c3c461405b800e068437b8049145a0d2c02d4049810a068404181812312) (q (ReplayFast.packedGroup 6 0x1bd40bf828f091e156c3f6876d0ee645fc8bd87f713c21f8497c811b08ae08cc20b876704f2522c0aa41338e5a4adc34085dd0d15043e5368277144d004e00989ee82132a3c4ff80b7145d03d602480f510b6006a07ac0f50342030a069c5610971030e088804901ea162425387270186194438e83bb064e034c0849301040a09d407a85890e4e030c32883bb0e3a0c9c02484a70222034c08493011489042608880f5094e1c9c024848f021e04244f58a3d102e156c22194550ee629143f0856125c9043e45392870d81042609f810904e6040a084c0490362276c0a58a1e81a729ac13a8a3a8187012407a80c301a6029c147822e8187123c02480f5094e04240888195033a043ca5185970266030c0cd413381ea1c9c2c4871d064e1c5c247828f0092129c0ca8a3d0b06110c0998a450676173c065419d809203d4980819d148904ce053942b026624e20cec0f5091e0124253819501861d320caca8714d628ec52f920d069a45fc3dc949e8223069c07a410f902e02dc0618a26821327d44f580c313ed03d6024801a81c70e843dc4049896201240ca40bda23644041109108809312c414f8048811b02348e78656809312c400384a9021e042408880e3017a012407a80b5033903d605a886f051e473c399868b0119012608780e302220424254828f0092473c07a40bd81c612c408480b5000e02f4024819d84b2054a07ac28f03ce09ec33c91dd004502f614791cf01c606740888109021e12c405a8007010a1ccc07a816d062a0b8428880bc81eb12a414784b1223e088c80e910923ba095c242827b01e9038e08784a9051e19bc12391dd01c6473c15140e3822219d4071409d810a0272111d10904464402151c6730222008a14fc01b035e00841c7829e8543006c14fc19d010507660ec9090853b157c8454203840606d41139128845308a48994281853a44d2116c281045a027c8964237846e3e4c1169124846f027c10d8f9a8453027c7d1417582ea13642d6829b003e475a10cc723241d07460e8821904523e620e8cf9f046e44b20a4c58709da23e4038403783a2052401b429b8b5e0f3c225413f869a0d2c0814135826a15742b481a8826b47d4090c121226a08c47cc4121836a027c7d340cf8a66057c298850d239e033c2ae815f0b2e157c18781c70242053c2758285021a0c9c3a44121819e057c12640cf803621640af830f034604d409f82850e660a7c8e7896d021a0c9c14d8179024204f406785711f3212a41189134853f057c29885330a1902ce298853301650a6ea41810b0aca477209ac5630269088e1118f8e81670b8c28540838166006c00380828167006c48d80b3001a1cf4082c277020902ce059801a826338ec41a40db861e04c418580da82970dc41808758810f021c003814a84e301dc2cd8271045a0a6a14ecfa70446452214dcf9f042e4532149c4b3051f12bc255801a8517135ca054287a39a0512140cf9904363e7a13fcfaf048a3e6213dc8a5064e471a138cfaf04563e7a136c22b048a3f92132d18328b61952130c58723c9097e095807084bb050c3d2425b826e1ee212cc733048109562558078841b069c00d4203a286086c8984197840a080c537801b0b0e029c0cb84a70a7a1904723822e8407006c2c3820c83cf18b48e3419794d6006c2c380a70b1229dc536844314120dfc0bf819703ce29ba0cbc205003609544f8855b14da110c1019301144202dc00d8a490b0e029c2c48a7714120dfc37a817f0ae61d0c3b6917f0fee13cc0cb42558036161c02d4253830a060c24c4251809a03e2126c53311de4b3403840ff81fe089c10d913281ff44ac0da91448073157401c407d80fa089c07f41bd8b0e06f497b41c58afa07120a0c3f70281092e1fb83c084930fdc1f2409f882a027a122c413013d08e6292809e846f104404f4233876a027a118c41b013d08be28f809e845b102404f422b880e027a114c405013d089e200809e84470ffc04f422187fa027a10dc3fb013d08661fc809e842f107c04f42158832027a109c301259d07261a081c8837347f40dc40118e460042064c329019100662a58018841f04fc2de4205818229d2101c8e9028506362ef818c838307040a141f986fe226a0f3c57d1339077e05f85ba83ab177c0ba41bd8aba161c46684bd2306182c27291d7002a03b20dac40d013d06ce93984bd12e9067e8db89190e01035625e894924e6056406a4199a68e15320c8c19d0313068400d41818cfe39dc23a850f088a25e20bec5010a0e0b6a0b1c7c70161055e25e92af0a99053e0ef843f013d05262298e7a8287001c00d413f83f2158400d4135833a006a099c3df013d047633b8806823318f411280bf278103fe07f8fc3045e3fa207fc22d04624282078c9890449023604f840b23ba18e203bc43d0312027a032c18f07b100de0e88fd7089e3f62011c25b013d006e043818100460d7c00d8285006e0c3c09a89a302be06d48fc80770d4601941c3808d0d21019603280868037006c03b4037806e016e02d80a68047008c043409f813e03c407f41018b0e12f41658915083903fe0998118813f069c0d1809e81e304fca1080ff01e204040d28a848203216c07840ff827e2a0c07f834d028503fe078872d0292158409f837302020d843fd81c1236e1a8c1c9814f0b0229e45058a7d0886) (ReplayFast.packedGroup 6 0x44fa00cc019000e003c0af809d04e2475c36b813a813b476c288822d0bbe263200cc0070322003c0af8015003205cc0a3882f013a019413894a7239e1da204ec0fb038250fc11691cf0ce602361208a44803300540c88007039a00640468983094e19e44188247045a473c0f5408d802a0064032408987264ada032c27f042e027c89d4019a94e50fc0568270800f057c00c80b5000e161c0d082cb024e097c2ce86d7259a06942af80cf23ae04d400a814701f2053a003c0b50032483c00781910352001c044806502ee05c404e8177104a0afc1ae92bf285a1a22032c089003202d4007815f011a04840ed8064811b06440d48007061e05a48af82311f69022600c800f097a02240bb81730242139c41180b3077e0232044c4bd001e057c044896d02e21bcc97b40898032019c00788ab02be04840bc84dd03b6063c1eb8089239e526c17887c70dae217a044c51100ee1b5c30c407b8036001c14f87328033057c00c85110dae01ec03b8089032608da05ac1a7016902260af80190a2201ec03b898d0bbe08c411381b51f210216377914a810744140c690f280f701ec05a807b003222cc0a1873280f705dc0af8019001e43440d2810d00f601cc04b81db010501ee03d808381fe1cb4914407b831a1dc4045401982be00640bb896c8033473c0af801905e20c440c8807b0106021203dc15f239e0064178830f00f6053c00781a5119a1dc48e7872d245207ba03dc19102be473c00c82f106224d2c10488ef001e19c48ec86010c320efc33b898f00f620f4384846f0e660694418899727c500668e78019011102f68ff83d705361362044c14f1f160c3c3b889a1019a08c410a8f70803313fc36b82c30a0a1b548e78019032202d4042c733000e06a200cc5990ce2019c007872d0cee09a400c8619034e06942f093e30ea248a424f401d846206d47cb401982be139c1d4817303aa177ca4d846b0301003e0af800f00ce00642c3859b003a233408192f70d9e1b5c96691d7002a02143969378810b053c076807f80fe3c6410b8db880ff08c410a8dbc803b003c00c872d003a08e4550401d834a0066007801b000e007435988590031007600388d90033068c399400f8196003c1878311003a003c0bb830f0196483c00381e90976012434380d312de187403b926d0b620a341c391cf00fd003e00c80cb0036001c359828527f2057c0248085116a0bc40078089239e042c0e88280810b097440f85e30d1100660658019239e006c0af92f70a62144436b86cf097a068c042813d0d5a073427280332566012430e4085800e49549bc808501790066065815f0c220bc436786d700324bdc29884b9241e006c02480d3050a454c3a4896e81a74de405586888033057c17886d70d9e526c308896d02f204f426f80d30dee00643e340d3a6f24f4c9b340cb82be161c07380cb0aba0b2c93992f70d9e1b5c8e791d7003e00540758179027a184406986b10b5e526c03387c7094e112a075c4bd0b0e057c939855d061e05340b981010071032e073815f01d60c3c955935724ca032c28881b70045032e359856126ae4aac2c391cf0196143c10484c310ca46da065d1d7003e158437b858701960cb408487c681d7039c2c3815f02f206848a780eb0046053c8e7859705e21b5c8eb801f028e0ad47a98335066e1f1c00c87a50b5e0426403844a81d703ac084867904bd04268e791d90c020bc40a386cf0236207a075c58701d6473c8ec82f1028e46e440f40eb8bba144428686cf103e14cc0cf40e78b0e057c126859d02ee25b428890d10d9e039c07588ed0cf2067a075c587100e039c0af817712da144436b86cf21a206840d28587049a167490781c702360e4c98092ab01be237c8c88109023e4094075803e81cf057c2c3817712da144436b86cf21a206840d2824d0b3a05c490787a5103e1acc2d785e3050a393c253835d11be4644073410984da3fca073d025142e0424073411b86c2034a086c30f034a05c441282bf064e503c08641038b0e0c3c0af813d25ee25b40e640d38e5a034a074c0e9041a29aa074c30b020606244fa8a0d023629343f28a5f0b0a0d341b888730036070c0e2938f02621aec05387b922fe45ec09b8a890ab20f847c38129013622d40748a3a8237006c08d81a113e9046e1068a6b00362a3c08d8a8910ee14641868a91014e086452f411b941a0834535801b0236040e5488a0d01ea006c1f18a8e800711d433f8473269611140018070807f004400d872d145d0046517820d007e029c0c48103002228a400d85611442161c2ce8a03026603d451841338036280c43b87e5143a287c8dc81c109d61a8c1c940119442006c3fd8a1d0022280c518811b84b64eaa01fc03f041a288201fca2f023628740998a1f007e146451441339406006c29581a10205046e183811b143e1b1c13e82d71405046e2c98519145e28c426d8a2881d7012407580e7016e044413b89f0821f04fc10940eb80922894088804904ee29aa073c0490222039c53582771449039e02482932946044407a848f021e110c0738a0114ee156c3f68773155e1f842b0872d08b2189c8db83272395039e0248111021e039c075804902220a4ca51810f08860a3c2478269023627c4360855b0ee608143f092e30265046e0248111021e110c2c1813f023609dc081411b86fe)))) (q (q (ReplayFast.packedGroup 6 0x182c0b88173022603ec077807901b6007c0c291d7079602fc3e384490066013c04a814526cd01be05981852329017e038816b00ed00f6055816b007a19dc7e2813e807b02bc055817101c2042403c803d016a034c0c880ff086a02b402f863f0c7a178c2f380df057e48a4037815a80bf02ec049862700be05c408480bf02321acc97d808b0066187c0b1408b81ba013c77f808a8233033404981710212037408e84c3077a1b3c08c411d82122564357826a82333dbc36d82bf0d3208f49f340ad815605c40708109007a03fc04980af02d601e406e80e7021a187408c80330c9e047c34c8eff015a0d749f340ad815a022a08cc0b501a618fc08c810327c5046631f819100f202d4055817101c2042401e816b021a04642f382bf06d20374060853701fe02bc313805f130a25bc0b08499043a0b9404541198bc61e92084c4bd026903fe055816b01ba03fc47a80c081ff02bc055816b01ba001c066927b08a902be055816b00f200f406e80af24e60434288867702a902be070934f015605ac03c803d0c16050c05793f90dde03fa070c0ab02d600f431380dd009a179407080c10cee017c078846d07b6144c322845f0a221de408c860d011503c60a18297021102ae01e80dd015603c408e807700fe04cc06d84bd00ce0b6c0a891708267505c3fe81db00ce05f208ec0dd0cee03f407385d081e302ac01e80dd01e219dc211811d01fa046c038850b22da05740af8287003503c605585e5007a189c06e807725ba0fa405f81490176017c078815107b612f42a6861f006604cc0bc850f027a1b3c143804926cd04ce25e80dd02ca057c1fa813311f248f485c936682a3037400b81db0a0206620a4c0ab007a037407e80c10236039c0bf916d020b05e40af814926cd02ae06980dd029e19dc07380e901fa01e401e80b50322048430a843701560eac082811f82be1b3c086410589da25aa055c0df24ea1b3403786ef1ff500f605a80d3032203740bb817302da01e401e8187015619dc2ed8105023e043409f87a5077e0fa41f8818f0756037c0a8418f821a04fc1f483f101ba047c4558da50d320c541ae82c1047e0546074896702a211447b481f51fa9054686d81f51f3102ae0bb816d007a061c06e814f00ee17941f480bf01564d94112880f01e102ae0bb816d007a061c0a785e5017e01dc03c8173016a034c0c880dd01560c3c276815101be3694327893103960a0c30f8621051603aca0a83db27a209bc9f1415181ba0eac1ae84c303120a24287939d01d60542055c17702da00f40c3814f0bca02fc03b807902e602d4069819101ba0c5402783ab050600cc05580df06d2188407581cb07b64f4416e93e2807b05b40b98177016a034c003818f00fe01dc0a7807901ba064c06d8109097a03ac0b787ad0c161a9401e84d68327053c03b87fd282e005432293d1046a4f8a0c7c17701ba19dc33580fd01ce078c090418981ba507a0c3c99525b905fe02b91e082d3037426b40af82d2089c0574169a1ea086c88141558c1605520add2571fbd05569fc80b0814734dc181800719d90036051800c813b0274006402980520032044c0890019000e001800c82a71284006414d853a00320a4c1490019052e8dc800c82874344006413f84be003209bc255001901c6038800c807300e40064135a4d20032099c2650019047608e800c825706f40064129a43a0032093c6550019047e398800c823704ac006411383ba003207cc0f9001901e603c800c82230784006410d824e0032085c9d900190426466800c820b243c006410390b60032080c839001903f6165800c81f720ac00640f382b60032077c3a9001903b6a51800c81d7460c00640e7900e0032072d30100190386925800c81bb161c00640db8aba0032069c1a50019033e396800c819b1c9c00640cb894e0032060c59d001902f62cd800c8177166400640b38abe0032057c1b521e50196006859b00c9023e300808e812b00342ae87f280df03a401f8277016e27c2030c06f2475008e21d8022804309c4006401b80c2082c496400d801a06bc00d400d801a0e3c0a180ef05420082043c30b038900361c7870b001901263b8871f029d003604380af0286006c06080ef00420d34079818701fa16140068007012a02cc17b8733026216a40728651090201240898685037e16aa059c01b015e050c06080bb01de00841a680f301fa0ebc18381f902a502be0a1801b018204140a1801b018203bc01080f301fa036c1d78152815b4bec4c18688810f064404340a38ac2221204ec4c500e100a62c3800702be185c4ca86770ce200a4288934b05e2143c3ab84c30d1a234a014c6710cee001c0af89950c2e068439686cf103e00cc025802900e2150c26286251b26126419c83330656087c0bc8637028e02ba014c6770ce2012c14781a503421cb41f484231f8a05e42cc812f22e61c7c0518247007e48a401490c304023ec203dc6170cee19c402581de80ab0154369401da1fa445c0c590408033076407080dc801f00741144007800e003c00c811100f50066007859b000d003e00380490032006c003800f02be233486881dd07521b5c8e780eb23ae526c00f808908ba019c13040898752460c0ee858700ce02f200cc00f1156057c00d8587003205dc086817112da144436b880704a2022491491510436) (ReplayFast.packedGroup 6 0x10bc2779061206a433403589870dda1f5c869926112ee000c941844d01420b140bd925307e5009e00c800502d6034c00e8143031a05dc003869f219608ac867401982d6034c002801d028606340bb802703e60064113822b0216446a00cc1f3004e17ec03681ad02d6034c002801d00e214cc0a1818d013a14440bb817109de10bc24c8249007a1f4c3eb8803028200640189066803310bc0e9818d0dda00ac4bb916d003100ae036844d078e0534050802b2036406423f817a806302640c6903d022e133c20b9117008225dc00180312119009e002816b01a600740a1818d004e00ec95481fb03da427a01dc027000a05ac069801d0286063404e8171085e126401e803b0de241b201dc099085e06b4038853302860634277806905921bc4823811725061d9c3778417229601044bb8003213e00c60628930804f05ac0698005003a14440a183b102ee020c01386ed220e17a4015c1370f49009e95481f1211100760268075084a025a005c11724d60922002c16b02ee05c406984ef0016007400384ed000a009c81c9065219200ac16892cd21fd00ae0349411210e06ac08b8075012e011c7eb803125061d9c3b584170f1a026c80b80f72576093c87d85f703ad009e05a817102120074277823900550016069800b00ea007404b8047000e13b4a088171048a009c01d8005017a413c00e8171004e042405a84ef099a00ae18580a2800b09140da803d000a00ac824403b9f8a002a015c1b5099a0a540f68fd1008a4382013c00b1f8a007412281b502e205dc277810b01110076005807502d605dc0b8819101a613bc2158093085200f4013801d008640ec81e903f089e018401d807f03ee1a0c07490350056254c2a4406180c200ee08380e8803b009c0058429007a10ac0bb80d3003a405c0308107006e03a200ec02702ee002c21590f7085200f40b8903902d6419408b8ec104a6024c1f3819101a60374277806300761bb43739101003a43fc05d84ff0f8e01ec16281610e6a12643b3809900de029420b803710e501ee066939c807740e408484ef007601047eb908700fe08ec09b90f70dda1b9c00e90ff217203249f34027801610a4129809308560f9c03a816b02e2034c277807b01161bc4774906b022e02b486c81ad059201a494187670dde1bac89d9137227202ec27f87c70152407c0138417007601047f3909b014a269485c4027817600f404981710322034c04c809b09323f9c0b085d7004e01fc9ce8935022902b6277817102d6002c2158429007a01ec04582530de241ac08b83e700ea0514162816109320264056901f0e6a018c3b386ef226e1bfc84d81ab0082105a056c42908560bcc341408b8de2411203dc00b02e20424378807a80ff036406f80a5025101ee277816b0856024c214803d008605c403d81ff206501ee0b884ef02d610ac0498429007a010c377904b04a617ac85c89a51c820f9c37786eb209e412c82680bb0f4a1f1c224820e808713340c58043028220048da8761049617242ec85d320de034485b400b82d605c4277807f012601ec21a80bd011602b405784cd0316010c0a08801236a1d8412585c90bb2002c836909f01a30344804400b808613340a08801236a092c2ec85c90b3e1ffc90c876103160924005806b0fb64174068c291039d02be378904e815b01fc03d8435017a44ec378808b80fe01ec21a80bd02ee05c42778089a236410c0c5910080f705ac04e807f093201c42a385430a66144406e85ff086601ec060407f82d601c42998191016a034c06e8007011201fc06080e701ae01c429980dd0a2201fc06085ff08aa186407a8997284d01fe28885ff01ba01fa044c0ad017a022c10a80888117022c11381b5224d022e045912e815b02b410d8245229902b6896822b227502ae7f186f11fe5025601e86828117086c8a0408984560914892405f80be180430c808902ee05c496b40898bc2177402f8601000e02244c2808b01a605cc0b69409282a043433887510245022e00384ed0bba1784a328e3125ae034c0b2810d0ce222ec13393e28113177c066812080bf037402f8089011616b496b816d00fe04fa045c089000200f406e807901160334060811b027e14d4285816d103e17344dd80d08117022402f80010116263403c80d30112000401e80dd0a22142c957816d02d6046c26186710d5e0afc4dd92a90c4a254c10182370066180c074844f1ef5022e03c85d7007a037430a8455017e05b40b5815d086e022c28592af0a8e046c261828b0ce200cc4dd862481170374281881f057e45b403791e68113017c06e8165027e14442ff807f819a115202fc00102be0c3c014813e800303f403c80cd0002017c03f80eb011203cc0a185ff02be4e72044c0dd0c02108c003939d036501fe000807900be03f433880cd01a605940a18423011e285c39c8aae80bf037408480ef02ca04f44659272800300040848171029d000603f84bd00be03f40668079011200040b580f0811303740b692730c164e741879254800301fc2f484e1097a017c06d80dd02f205740ac8509011200048f3805901aa061401c854d07ce112401986a5039d022625e807f09c2041203fc4bd00be00f407580fb022605cc0b8807f02a6473c04a936680ff03ac0b884bd00be022c1ca83e900fe0222045c0eb02ca12f402f80dd24e6)) (q (ReplayFast.packedGroup 6 0x5b400c91d902aa475a00cc00501a6003c065803d00120644001800100224aa403e803e802f03740634013800e03741ec889d130a143a008c0d300a651cca1f83d922d60082007c191001200140078011020606e405a80d327c500460048005001e14848fa800707a6261400c80bd0275003e00f80b5002e03f4069803f001e040c0618a0504e62822007c01f016a0014033801701a600fc0748007001e1f5400980b70022043c4f8400f800a034c00f801701be03f425e8009000e0374076800f003649cc0d9816d0155007e05e8000802f036c25e8009000a477400380d301ba072400b8127022205942d6850d24e605bc8eb802710620cb4121401781ba12f406d81c901fa47748a785e90072203400b8243065a0cbc096802b02ae06ec095401ba29e00e400b939d0b6e182c2ff844b09ae37bc1158df4801f12f406d8009000a049c96381d50d01002600280090006019400740098006003c002867d045a0014007867d0cf200240a580d30ce6023c82891cf0cfa0232004c00f016a00140c891db218a00240038147062a05e2007c009000a034c03c801b000602d402f86b32452003a00dc003029d0026084813d01b612f42718005000e037400481b311961a4c2ff865b0db5002606d84bd09c60424002800701ba006c00480030dee196c019854d02ca25f49a5401b8212050c0b380228013042409e80db097a138c25d8005000e037493d91d70066053c00f815d1292032c0b79259124e1f1a002c28f000a05b40018187007a00240c480cd051e1a2434286170739002605a828f000a00040698079032200241878aaf14ea2a8452b887713fd002605a828f032201e4069800505ee081400d8a16800b034c14780790322037405a80090002001408080e70052285c020820500372abc2c289ff0fca04c4012883501c62912002c28f000600ec21b83e9000a00b400d80cd12d5006e1478009000600ec21b83e9000a00b401a80d3007a0644018896b0ce2006c1348983214a49048d94031851e0024001803b086e0fa4002802d006a185430b80d3007a02d41c6896b0ce2006c4308983214a175c1ae802f0a7e377c29c4005851e000c01d843707d2002400086150c2e00f40148031023e14d400281e512d500d61478003007610dc1f480090002185430b8079007a037401b86d300aa04e401a804f005200c429a800503ca006a01ac28f006900de069828f000600ec21b83e9016a00f40af802d006e014400d403781d200dc020c30b0606296a01dc0090c2e0a3c000800307b645b400a81db02be00d6016801a8013000c14780dd00ee053c004817902be140401a8041007601640484041851e01dc284814f0bd202c201dc28f00020f6a01ac28f000601dc28092dd029e03749b283c7113a02fc0374009851e000c03b814f00f2037400485430a8a151c26184ff051602c2004c003051e053c02b816500ee0fa496e803d01ba002405983c7017e01bc017812f030611ac0c08049005a4d9a004c16501ba143c001828f029e000402b807707d20f6c05c8041051e00f434480bb0006053c000916d007601dc0698211001236bc3e3916101d2114c01a4041851e025201dc5e9051e252c0db86930f4a173c03c86d8806b0a3c7ed817700ee00d47b38fef0dce3fe402084ed007501060bb8f6705c200ee0fe8fd2806b1bb47ed81771eca1b947f98ff1019e0334069816d02e63efc7dd805d099e00d401d84ef028220143a987b280771b74187922880232a6453680e504ee0042019c033042e027c77340339b7a09146d8403181ba0302015c5e90a420f5c00b801507de0a640b440278c164b9c01391d7002a03e2013c17523fd007600e9155042e3e9200ec21504623eb200cd1f507a604941ea85ad09a201da005c22f014d0016019839704c5000e002816b01a600740a18027013a12640058003003201c426185470a8a0634288802b0d3e3c1c173821d21321bc4042402b8de24372013c00b00060064002816b01a600740a1818d000e4aa434f9079040e4372005c003003200140b580d3003a050c0c6804d02ee05c4015803100164aa43c482bf045641f48748295099e2942005c4ef02e205ac00280d3003a050c0c68019000600ac018802700e2130c288842f027e1bc4831800b0bea4914873400b8606002a018c6f1206d009e0158003003205ac0698005003a01c426185330286063404e851102ee05c427780070dae10bc24c803d013200c40139037040e40aa018c5ed126245b40628180804f18441629243277e1bc4013402b800605ac0698005003a01c426185470a8a14440a1818d013a01340b885a700e61a7c78382e7005e0b1410e809921321bc427780270dde412a013c0270dde42ea013c0270dde41c2013c06b022e00aa005c06b0015000e0b580d3000a007404e80270932026400c80710a8e050c0c68511076205dc0b884ef0006020c867903d20ce169c34f811700d64234162802ba50606ac02087e6800705ac0698005003a02740138499003201c426185470a8a14440a181770006432c34f8f0705ce087484c86ed220d000e0b580d3000a0074013842f027e00f404e8499003201c42a385430a6614440a1817702e213bc2f880030d3e0b1401589770dda44448349041130e01ac7db402b9e0e183406e83c703be197402540038be2) (q (ReplayFast.packedGroup 2 0xa3c0068277032d000e069800b0003037400280070012003c05980cb0202000c03380012552004400988c500a61184062943f07b20a94010802f010226140f786e50039004e0088009000a003c0658001255200f412340118012001400780cb0002000c0598079007a06440808011211619fc0098015002e) (ReplayFast.packedGroup 1 0xc00080d3014d000e0698003016a08140028aaf020609d45224005800602d4102800100b627fc1a680868007000c072803f016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33273 : (runProg 6 (evenMask 217) (s33273,get4 s33273 0) p33273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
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
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h64 h76 h79 h80 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s33273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,Z7082,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4767 u8 8),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u44 Z1823 44),(R Z5441 u62 62),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4027 u8 8),Z7498,(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),(R Z4863 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1987,Z5544,Z1987,Z1987⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6372,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z380,Z4331,(R Z7696 u64 64),Z380⟩,⟨(R u60 Z1420 60),(R Z5125 u62 62),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,Z5673,Z2230,Z2230⟩,⟨Z3205,Z6572,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4552,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5233 u62 62) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),(R Z5831 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3465,Z6813,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3810,(R Z7151 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z4802 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z5466,Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z6148,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4151,Z7534,(R u65 Z221 65)⟩,⟨Z1330,(R (R Z4887 u8 8) u62 62),Z1330,Z1330⟩,⟨Z2067,Z5571,Z2067,Z2067⟩,⟨Z2978,Z6414,Z2978,Z2978⟩⟩,⟨⟨Z459,Z4369,Z7730,Z459⟩,⟨(R u29 Z1477 29),Z5148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2253 44),(R Z5717 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u120 Z3292 120),Z6614,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4588,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5253 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z5962,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3566,Z6857,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7245,(R u1 Z43 1)⟩,⟨Z1141,(R Z4820 u8 8),Z1141,Z1141⟩,⟨Z1871,(R Z5492 u62 62),Z1871,Z1871⟩,⟨(R u120 Z2774 120),Z6212,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z281,(R Z4194 u79 79),Z7557,Z281⟩,⟨Z1358,(R Z5066 u79 79),Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R Z5606 u62 62),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3004 60),Z6496,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z503,Z4420,Z7770,Z503⟩,⟨(R u93 Z1497 93),(R (R Z5170 u62 62) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),(R Z5741 u62 62),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R Z6671 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z926,(R Z4648 u103 103),Z926,Z926⟩,⟨Z1736,(R Z5276 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6010,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,Z6946,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u8 8),Z7321,(R u1 Z92 1)⟩,⟨Z1192,(R (R Z4841 u8 8) u103 103),Z1192,Z1192⟩,⟨Z1957,(R Z5524 u103 103),Z1957,Z1957⟩,⟨(R u120 Z2820 120),Z6274,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z298,(R Z4228 u79 79),Z7607,Z298⟩,⟨Z1395,Z5103,Z1395,Z1395⟩,⟨Z2182,(R Z5645 u62 62),Z2182,Z2182⟩,⟨(R Z3050 u124 124),Z6536,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z554,(R Z4507 u62 62),Z7835,Z554⟩,⟨(R u93 Z1533 93),(R Z5212 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z5773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3413,(R Z6712 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z983 u84 84),(R Z4730 u62 62),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1787,(R Z5306 u79 79),Z1787,Z1787⟩,⟨(R u113 Z2552 113),Z6048,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,Z6990,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7087,(R u1 Z8 1)⟩,⟨(R u20 Z1005 20),(R (R Z4773 u8 8) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1827 44),Z5449,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2614 113),Z6114,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4043 u8 8) u62 62),Z7513,(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),(R Z4869 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R Z5551 u103 103),Z1999,Z1999⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6384,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4338 u103 103),(R Z7704 u64 64),(R u80 Z388 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5130 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2235,(R Z5691 u62 62),Z2235,Z2235⟩,⟨Z3209,Z6584,Z3209,Z3209⟩⟩,⟨⟨Z688,(R Z4559 u103 103),Z688,Z688⟩,⟨(R u93 Z1592 93),(R Z5237 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z5846,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3498,Z6831,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7169 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1098 24),(R Z4806 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1851,(R Z5473 u103 103),Z1851,Z1851⟩,⟨Z2744,Z6160,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z233 65),(R Z4159 u103 103),(R Z7538 u64 64),(R u65 Z233 65)⟩,⟨Z1342,(R Z4893 u8 8),Z1342,Z1342⟩,⟨(R u120 Z2072 120),(R Z5579 u62 62),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2990,Z6426,Z2990,Z2990⟩⟩,⟨⟨Z477,Z4382,Z7736,Z477⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5723 u62 62),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u120 Z3299 120),Z6624,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),Z4601,(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z5978,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3574,Z6869,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7266,(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),(R Z4827 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5501 u62 62),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6224,Z2778,Z2778⟩⟩,⟨⟨Z286,(R Z4207 u79 79),Z7578,Z286⟩,⟨Z1368,(R Z5072 u79 79),Z1368,Z1368⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4447,(R Z7775 u64 64),Z512⟩,⟨(R u29 Z1501 29),(R Z5176 u62 62),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R Z5752 u62 62),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z6678,Z3337,Z3337⟩⟩,⟨⟨(R Z930 u84 84),Z4655,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R Z5284 u79 79),Z1751,Z1751⟩,⟨Z2522,Z6018,Z2522,Z2522⟩,⟨Z3635,Z6954,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4006 u8 8),Z7350,(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R Z4849 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,(R Z5530 u62 62),Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z6288,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z317,(R (R Z4246 u62 62) u79 79),Z7620,Z317⟩,⟨Z1406,(R Z5107 u103 103),Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z5654,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3061 60),Z6548,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4523 u103 103),Z7844,(R u76 Z594 76)⟩,⟨Z1552,(R Z5216 u79 79),Z1552,Z1552⟩,⟨(R u109 Z2362 109),(R Z5791 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,(R Z6730 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z988,(R Z4753 u8 8),Z988,Z988⟩,⟨Z1800,Z5420,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6060,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,Z7004,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7099,(R u1 Z16 1)⟩,⟨(R u20 Z1009 20),(R (R Z4777 u8 8) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1831,(R Z5456 u103 103),Z1831,Z1831⟩,⟨Z2628,Z6128,Z2628,Z2628⟩⟩,⟨⟨Z180,(R Z4123 u79 79),Z7519,Z180⟩,⟨Z1307,(R Z4875 u8 8),Z1307,Z1307⟩,⟨Z2031,(R Z5557 u62 62),Z2031,Z2031⟩,⟨(R u49 Z2908 49),Z6394,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z397 80),Z4349,Z7709,(R u80 Z397 80)⟩,⟨(R u76 Z1445 76),Z5138,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2239 u108 108),Z5701,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3235 u64 64),Z6596,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4564,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5241 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5868 u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3531,Z6839,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7207,Z35⟩,⟨(R u24 Z1111 24),(R Z4812 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,(R Z5479 u62 62),Z1860,Z1860⟩,⟨(R u120 Z2763 120),Z6182,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z256,Z4167,Z7543,Z256⟩,⟨Z1349,(R Z5058 u79 79),Z1349,Z1349⟩,⟨(R u120 Z2076 120),Z5592,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2994 u124 124),Z6434,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4395,Z7743,(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z5727 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u120 Z3310 120),Z6656,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4619,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5263 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5990,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,Z6875,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u8 8),Z7285,(R u65 Z67 65)⟩,⟨(R u24 Z1149 24),(R Z4831 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨Z2787,Z6242,Z2787,Z2787⟩⟩,⟨⟨Z290,(R Z4212 u79 79),Z7583,Z290⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2154,Z5620,Z2154,Z2154⟩,⟨Z3042,Z6516,Z3042,Z3042⟩⟩,⟨⟨(R Z533 u12 12),Z4467,(R Z7795 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1506 29),Z5182,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R Z5759 u62 62),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R Z6688 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z934,Z4671,Z934,Z934⟩,⟨Z1756,(R (R Z5291 u79 79) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6026 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z6963,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u8 8),Z7385,(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4853 u8 8),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1972,(R Z5534 u103 103),Z1972,Z1972⟩,⟨(R u120 Z2871 120),Z6358,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4252 u79 79),(R Z7629 u64 64),(R Z323 u8 8)⟩,⟨Z1410,(R Z5113 u62 62),Z1410,Z1410⟩,⟨(R u44 Z2192 44),Z5658,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6555,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4533,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5222 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2381,Z5802,Z2381,Z2381⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z993 20),(R Z4757 u8 8),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),Z6070,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3690,Z7025,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7122,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z4783 u8 8) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1835 44),(R Z5462 u62 62),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6136,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z194,Z4134,Z7523,Z194⟩,⟨Z1323,(R (R (R Z4881 u8 8) u62 62) u103 103),Z1323,Z1323⟩,⟨(R Z2051 u56 56),(R (R Z5564 u62 62) u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2934 113),Z6406,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4364 u62 62),Z7721,(R u1 Z420 1)⟩,⟨(R u29 Z1471 29),Z5142,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5711,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3259,Z6606,Z3259,Z3259⟩⟩,⟨⟨(R Z748 u16 16),Z4572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1648 80),(R Z5247 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2477 80),Z5954,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3555,(R Z6847 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7238,(R u1 Z39 1)⟩,⟨Z1128,(R Z4816 u8 8),Z1128,Z1128⟩,⟨Z1867,(R Z5483 u103 103),Z1867,Z1867⟩,⟨Z2770,Z6198,Z2770,Z2770⟩⟩,⟨⟨(R Z270 u8 8),(R Z4183 u62 62),Z7553,(R Z270 u8 8)⟩,⟨Z1354,(R Z5062 u79 79),Z1354,Z1354⟩,⟨(R u45 Z2089 45),Z5599,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2998 u124 124),Z6444,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4414 u62 62),Z7757,(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z5164,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z6663,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R (R Z5269 u79 79) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z5998,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z6907,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u8 8),Z7311,(R u65 Z71 65)⟩,⟨Z1161,(R Z4837 u8 8),Z1161,Z1161⟩,⟨Z1948,Z5515,Z1948,Z1948⟩,⟨(R Z2810 u56 56),Z6258,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z294,(R Z4220 u79 79),Z7591,Z294⟩,⟨Z1384,Z5097,Z1384,Z1384⟩,⟨Z2171,(R (R Z5630 u62 62) u103 103),Z2171,Z2171⟩,⟨(R Z3046 u124 124),Z6528,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4491,Z7810,(R u76 Z542 76)⟩,⟨(R u93 Z1529 93),(R Z5208 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),(R Z5763 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3378,Z6696,Z3378,Z3378⟩⟩,⟨⟨Z979,(R Z4688 u62 62),Z979,Z979⟩,⟨Z1762,(R Z5297 u79 79),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6032,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z6984,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4019 u8 8) u103 103),Z7492,(R u65 Z126 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4859 u8 8),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1976,(R Z5540 u62 62),Z1976,Z1976⟩,⟨(R u120 Z2878 120),Z6364,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4320,Z7692,(R (R Z348 u79 79) u103 103)⟩,⟨Z1414,Z5118,Z1414,Z1414⟩,⟨(R u44 Z2199 44),Z5666,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4547 u62 62),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1566 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z5818 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3460,Z6807,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z997 20),(R Z4761 u8 8),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6082,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3704,Z7034,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z7084,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4769 u8 8) u79 79),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6096,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z139,(R Z4031 u8 8),Z7499,Z139⟩,⟨Z1278,(R (R Z4866 u8 8) u62 62),Z1278,Z1278⟩,⟨Z1993,Z5545,Z1993,Z1993⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6378,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4333,Z7697,(R u80 Z381 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5126,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2231,Z5675,Z2231,Z2231⟩,⟨Z3206,Z6578,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4553,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5234 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z5838,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3467,Z6815,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3811,Z7160,(R u65 Z26 65)⟩,⟨Z1091,(R Z4803 u8 8),Z1091,Z1091⟩,⟨Z1847,Z5467,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6150,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4152,Z7535,(R u65 Z226 65)⟩,⟨Z1333,(R Z4888 u8 8),Z1333,Z1333⟩,⟨(R u120 Z2068 120),Z5572,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2979,Z6416,Z2979,Z2979⟩⟩,⟨⟨Z465,Z4374,(R Z7731 u64 64),Z465⟩,⟨(R u29 Z1479 29),(R Z5149 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5718,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3293,Z6616,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4590 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5256 u62 62) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5966,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3569,Z6860,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7247 u64 64),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),(R Z4821 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),Z5493,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2775 120),Z6214,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z282,(R Z4196 u79 79),Z7558,Z282⟩,⟨Z1359,(R Z5067 u79 79),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5607,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3005 60),Z6498,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z504,Z4424,Z7771,Z504⟩,⟨(R u93 Z1498 93),(R Z5171 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,(R Z6672 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z927,Z4650,Z927,Z927⟩,⟨Z1737,(R Z5278 u79 79),Z1737,Z1737⟩,⟨(R u113 Z2518 113),Z6012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,Z6950,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3998 u8 8),Z7326,(R u1 Z99 1)⟩,⟨Z1193,(R Z4842 u8 8),Z1193,Z1193⟩,⟨Z1962,Z5525,Z1962,Z1962⟩,⟨(R u120 Z2822 120),Z6278,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z299,(R Z4231 u79 79),Z7608,Z299⟩,⟨Z1396,Z5104,Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z5646,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3054 60),Z6538,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4508 u62 62),Z7840,(R Z564 u79 79)⟩,⟨(R u93 Z1534 93),(R Z5213 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5777 u62 62),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,Z6717,Z3417,Z3417⟩⟩,⟨⟨(R Z984 u84 84),(R Z4731 u62 62),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,(R (R Z5312 u62 62) u79 79),Z1788,Z1788⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,(R Z6991 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7089,(R u1 Z9 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4774 u8 8) u79 79),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1828,(R Z5452 u62 62),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6118,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z174,(R (R Z4044 u8 8) u62 62),Z7514,Z174⟩,⟨(R u93 Z1292 93),(R Z4870 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5552,Z2001,Z2001⟩,⟨Z2893,Z6386,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z390 80),(R Z4340 u103 103),Z7706,(R u80 Z390 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5131,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2236 u108 108),Z5692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),(R Z4560 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5238 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z5852 u62 62),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3503,Z6833,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,Z7202,(R u65 Z30 65)⟩,⟨(R u24 Z1099 24),(R Z4807 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨Z2753,Z6164,Z2753,Z2753⟩⟩,⟨⟨Z244,(R Z4160 u103 103),Z7540,Z244⟩,⟨Z1344,(R (R Z4896 u8 8) u62 62),Z1344,Z1344⟩,⟨(R u120 Z2073 120),Z5580,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2991,Z6428,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4386,Z7738,Z478⟩,⟨(R u93 Z1486 93),(R Z5155 u62 62),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z5724,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3300,(R Z6626 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5260 u79 79) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z5980,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z6871,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7280,(R u65 Z64 65)⟩,⟨Z1146,(R Z4828 u8 8),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5502,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,(R Z6231 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z287,(R Z4208 u79 79),Z7579,Z287⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z5611,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3037,Z6510,Z3037,Z3037⟩⟩,⟨⟨Z524,Z4451,Z7784,Z524⟩,⟨(R u29 Z1502 29),Z5177,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z5753 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z6680,Z3339,Z3339⟩⟩,⟨⟨(R Z931 u84 84),Z4656,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1752,(R (R Z5286 u79 79) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6020,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3637,Z6955,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4007 u8 8),Z7356,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z4850 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5531,Z1968,Z1968⟩,⟨(R u120 Z2867 120),(R Z6292 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z318,(R (R Z4247 u62 62) u79 79),Z7621,Z318⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨Z2187,(R Z5655 u103 103),Z2187,Z2187⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6550,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4526,Z7846,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1553,(R Z5217 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z5797,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3428,Z6793,Z3428,Z3428⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4754 u8 8),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1801,Z5422,Z1801,Z1801⟩,⟨(R u113 Z2557 113),Z6062,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,Z7011,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7103,(R u1 Z18 1)⟩,⟨Z1042,(R (R Z4778 u8 8) u79 79),Z1042,Z1042⟩,⟨(R u44 Z1832 44),Z5457,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6130,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4124 u79 79),Z7520,(R u76 Z182 76)⟩,⟨Z1310,(R (R Z4876 u8 8) u103 103),Z1310,Z1310⟩,⟨Z2032,(R Z5559 u103 103),Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z6396,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4351,(R Z7711 u64 64),(R Z402 u88 88)⟩,⟨(R u76 Z1451 76),Z5139,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2240 u108 108),Z5708,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3237,(R Z6598 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z714,Z4566,Z714,Z714⟩,⟨(R u80 Z1638 80),(R Z5242 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2470 80),Z5875,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3547,Z6840,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7209,(R u1 Z36 1)⟩,⟨Z1114,(R Z4813 u8 8),Z1114,Z1114⟩,⟨Z1863,Z5480,Z1863,Z1863⟩,⟨(R u120 Z2764 120),Z6190,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z264,Z4168,Z7544,Z264⟩,⟨Z1350,(R Z5059 u79 79),Z1350,Z1350⟩,⟨(R Z2078 u103 103),Z5593,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2995 u124 124),Z6436,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z495,Z4396,Z7745,Z495⟩,⟨(R u93 Z1490 93),Z5159,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z5730 u62 62) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3313 u124 124),Z6658,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z5266 u62 62) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z6876,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3983 u8 8) u79 79),Z7307,(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),(R Z4832 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨Z2801,Z6244,Z2801,Z2801⟩⟩,⟨⟨Z291,(R Z4215 u79 79),Z7585,Z291⟩,⟨Z1381,(R Z5094 u103 103),Z1381,Z1381⟩,⟨Z2156,(R Z5623 u62 62),Z2156,Z2156⟩,⟨Z3043,Z6518,Z3043,Z3043⟩⟩,⟨⟨(R Z534 u12 12),Z4470,Z7805,(R Z534 u12 12)⟩,⟨(R u29 Z1508 29),(R Z5185 u62 62),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z6690,Z3359,Z3359⟩⟩,⟨⟨Z936,Z4675,Z936,Z936⟩,⟨Z1759,(R Z5292 u79 79),Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R Z6027 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z6968,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4013 u8 8),Z7390,(R u65 Z117 65)⟩,⟨(R u24 Z1203 24),(R Z4854 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨(R u120 Z2872 120),Z6359,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z329,Z4314,Z7688,Z329⟩,⟨Z1411,Z5114,Z1411,Z1411⟩,⟨(R u44 Z2193 44),(R Z5661 u62 62),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6556,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4534,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5224 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R Z5809 u62 62),Z2382,Z2382⟩,⟨Z3455,Z6801,Z3455,Z3455⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4758 u8 8),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1815,(R Z5429 u62 62),Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6072,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z7026 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7125,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z4799 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1836 44),Z5463,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2682 49),Z6138,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4136,Z7525,(R u1 Z195 1)⟩,⟨Z1327,(R (R Z4882 u8 8) u103 103),Z1327,Z1327⟩,⟨(R (R Z2053 u8 8) u56 56),Z5566,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z421 1),Z4366,(R Z7722 u64 64),(R u1 Z421 1)⟩,⟨(R u29 Z1472 29),Z5143,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2247 44),Z5712,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3260,Z6608,Z3260,Z3260⟩⟩,⟨⟨Z750,(R Z4583 u62 62),Z750,Z750⟩,⟨(R u80 Z1651 80),(R Z5248 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2481 80),Z5956,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3559,Z6848,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7240,(R u1 Z40 1)⟩,⟨Z1138,(R Z4817 u8 8),Z1138,Z1138⟩,⟨(R Z1868 u108 108),(R (R Z5486 u62 62) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2771 120),Z6202,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4184 u62 62),Z7554,(R Z273 u8 8)⟩,⟨Z1355,(R Z5063 u79 79),Z1355,Z1355⟩,⟨Z2107,(R Z5600 u103 103),Z2107,Z2107⟩,⟨Z2999,(R Z6446 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z500 76),(R Z4415 u62 62),(R Z7758 u64 64),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),(R Z5165 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z5736 u62 62),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z6664,Z3320,Z3320⟩⟩,⟨⟨Z883,(R (R Z4643 u62 62) u103 103),Z883,Z883⟩,⟨Z1733,(R Z5270 u79 79),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6000,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,Z6911,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,(R Z3992 u8 8),Z7312,Z88⟩,⟨Z1167,(R Z4838 u8 8),Z1167,Z1167⟩,⟨Z1949,Z5516,Z1949,Z1949⟩,⟨(R u120 Z2815 120),Z6260,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z295,(R (R Z4223 u79 79) u103 103),(R Z7596 u64 64),Z295⟩,⟨Z1385,(R Z5100 u62 62),Z1385,Z1385⟩,⟨Z2179,(R Z5631 u103 103),Z2179,Z2179⟩,⟨(R Z3047 u124 124),(R Z6530 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4492,(R Z7811 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1530 93),(R Z5209 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),(R Z5767 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,(R Z6700 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z980,Z4692,Z980,Z980⟩,⟨Z1763,(R Z5298 u79 79),Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6034,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,Z6986,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4020 u8 8) u103 103),Z7493,(R u65 Z127 65)⟩,⟨Z1254,(R (R Z4860 u8 8) u103 103),Z1254,Z1254⟩,⟨Z1980,Z5541,Z1980,Z1980⟩,⟨(R u120 Z2880 120),Z6366,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4322,Z7693,(R (R Z350 u79 79) u103 103)⟩,⟨(R u20 Z1415 20),(R Z5119 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2205,Z5667,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6567 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,(R Z4548 u62 62),Z618,Z618⟩,⟨(R u29 Z1567 29),(R Z5228 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R (R Z5821 u62 62) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,Z6808,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z998 20),(R Z4762 u8 8),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1820 44),(R Z5435 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2591 49),Z6084,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3706,(R Z7035 u64 64),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z7085,(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),(R (R Z4770 u8 8) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1825,(R Z5446 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z6100 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z141,(R Z4032 u8 8),(R Z7500 u64 64),Z141⟩,⟨(R u93 Z1281 93),(R Z4867 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1996,(R Z5549 u62 62),Z1996,Z1996⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6380,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4334,Z7699,(R u80 Z384 80)⟩,⟨(R u20 Z1424 20),Z5127,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,(R Z5682 u103 103),Z2232,Z2232⟩,⟨Z3207,Z6580,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5235 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R Z5841 u62 62),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3491,(R Z6817 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7162 u64 64),(R u65 Z27 65)⟩,⟨Z1095,(R Z4804 u8 8),Z1095,Z1095⟩,⟨Z1848,(R Z5471 u62 62),Z1848,Z1848⟩,⟨Z2731,Z6154,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z4155,Z7536,(R u65 Z227 65)⟩,⟨Z1335,(R Z4889 u8 8),Z1335,Z1335⟩,⟨Z2069,(R Z5575 u62 62),Z2069,Z2069⟩,⟨Z2982,Z6418,Z2982,Z2982⟩⟩,⟨⟨Z466,Z4376,Z7733,Z466⟩,⟨(R u29 Z1483 29),Z5150,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5719,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3294,Z6618,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z5974,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3570,Z6861,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7251,(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R (R Z4824 u8 8) u62 62),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z5494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),Z6216,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z283,(R Z4198 u79 79),Z7559,Z283⟩,⟨Z1360,(R Z5068 u79 79),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5608,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3006 60),Z6500,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z505,Z4426,Z7773,Z505⟩,⟨(R u93 Z1499 93),Z5172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z5745 u62 62),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z6674,Z3333,Z3333⟩⟩,⟨⟨Z928,Z4651,Z928,Z928⟩,⟨Z1749,(R Z5280 u79 79),Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z6014,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,Z6951,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3999 u8 8),Z7343,(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z4843 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨Z2828,Z6280,Z2828,Z2828⟩⟩,⟨⟨Z300,(R Z4232 u79 79),(R Z7611 u64 64),Z300⟩,⟨Z1401,Z5105,Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R Z5652 u62 62),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6540,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4512,(R Z7841 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z5781 u62 62),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,Z6725,Z3422,Z3422⟩⟩,⟨⟨(R Z985 u84 84),(R Z4732 u62 62),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5418,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6052,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3679,Z6992,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7091,(R u1 Z11 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4775 u8 8) u79 79),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u44 Z1829 44),Z5454,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),Z6120,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4047 u8 8),Z7516,(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),(R Z4871 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2003,Z5553,Z2003,Z2003⟩,⟨(R u49 Z2895 49),Z6388,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z392,Z4343,Z7707,Z392⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z5693,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3233 u64 64),Z6590,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4561,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1604 u79 79),(R (R Z5239 u79 79) u103 103),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2435,(R Z5855 u62 62),Z2435,Z2435⟩,⟨Z3505,Z6834,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7204,(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),(R Z4808 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R Z2757 u56 56),(R Z6168 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z247,Z4163,Z7541,Z247⟩,⟨Z1347,(R Z4897 u8 8),Z1347,Z1347⟩,⟨Z2074,(R Z5586 u62 62),Z2074,Z2074⟩,⟨Z2992,Z6430,Z2992,Z2992⟩⟩,⟨⟨(R Z483 u12 12),Z4388,(R Z7740 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z5156,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2309 45),(R Z5725 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u120 Z3304 120),(R Z6628 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4615 u62 62),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5261 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z5986,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z6872,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u8 8),Z7281,(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),(R Z4829 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5508 u62 62),Z1924,Z1924⟩,⟨Z2780,(R Z6232 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z288,(R Z4210 u79 79),Z7580,Z288⟩,⟨Z1370,Z5090,Z1370,Z1370⟩,⟨(R u44 Z2151 44),(R Z5615 u62 62),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3038,Z6512,Z3038,Z3038⟩⟩,⟨⟨Z529,(R Z4463 u62 62),(R Z7786 u64 64),Z529⟩,⟨(R u29 Z1503 29),Z5178,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),Z5754,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,Z6682,Z3351,Z3351⟩⟩,⟨⟨(R Z932 u84 84),(R Z4667 u62 62),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1753,(R (R Z5287 u79 79) u103 103),Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z6022,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,Z6956,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u8 8),Z7364,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R (R Z4851 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨(R u120 Z2868 120),Z6350,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z320,(R (R Z4248 u62 62) u79 79),(R Z7622 u64 64),Z320⟩,⟨Z1408,Z5109,Z1408,Z1408⟩,⟨(R Z2188 u108 108),Z5656,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6552,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4527,(R Z7848 u64 64),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5220 u62 62) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z5800 u62 62),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3451,Z6795,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z991 20),(R Z4755 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1812 u103 103),(R Z5423 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3688,(R Z7015 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R Z7106 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z4779 u8 8) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),Z5458,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2660 120),Z6132,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z185 76),Z4130,(R Z7521 u64 64),(R u76 Z185 76)⟩,⟨Z1321,(R (R Z4877 u8 8) u103 103),Z1321,Z1321⟩,⟨Z2035,(R Z5560 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z6398 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4352,Z7718,Z406⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5140 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2241,(R Z5709 u103 103),Z2241,Z2241⟩,⟨Z3242,(R Z6599 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z722,Z4567,Z722,Z722⟩,⟨Z1639,(R (R Z5245 u62 62) u79 79),Z1639,Z1639⟩,⟨(R u80 Z2471 80),Z5919,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3551,Z6842,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7216,(R u1 Z37 1)⟩,⟨Z1120,(R Z4814 u8 8),Z1120,Z1120⟩,⟨(R Z1865 u108 108),(R Z5481 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2768,Z6192,Z2768,Z2768⟩⟩,⟨⟨Z265,Z4171,(R Z7545 u64 64),Z265⟩,⟨Z1352,(R Z5060 u79 79),Z1352,Z1352⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨(R Z2996 u124 124),Z6438,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4400,(R Z7747 u64 64),(R u76 Z497 76)⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R Z5731 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z6660,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,(R Z5267 u79 79),Z1725,Z1725⟩,⟨(R u113 Z2510 113),Z5994,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z6882 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3984 u8 8) u79 79),Z7309,(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),(R Z4833 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,(R Z5513 u103 103),Z1943,Z1943⟩,⟨Z2804,Z6250,Z2804,Z2804⟩⟩,⟨⟨Z292,(R Z4216 u79 79),Z7586,Z292⟩,⟨Z1382,Z5095,Z1382,Z1382⟩,⟨Z2161,Z5624,Z2161,Z2161⟩,⟨Z3044,Z6520,Z3044,Z3044⟩⟩,⟨⟨(R Z536 u12 12),Z4487,Z7806,(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z5186,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),(R Z5761 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3373,Z6692,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z941 20),Z4676,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1760,(R Z5293 u79 79),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R Z6028 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R Z6970 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4015 u8 8),Z7490,(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z4857 u8 8) u62 62),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R u120 Z2874 120),Z6360,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z332,Z4316,Z7689,Z332⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨(R u44 Z2197 44),Z5662,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6560,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z605 76),Z4535,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1564 29),(R Z5225 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5810,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,Z6803,Z3456,Z3456⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z4759 u8 8),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1817 u103 103),Z5432,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6078,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3699,Z7029,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R Z7127 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z4800 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5464,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6140,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4143,Z7531,(R u1 Z200 1)⟩,⟨Z1328,(R Z4883 u8 8),Z1328,Z1328⟩,⟨(R (R Z2055 u8 8) u56 56),Z5567,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2946,Z6410,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4367,Z7725,(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R Z5146 u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5715 u62 62),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3261,Z6610,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4584 u62 62),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1654 u88 88),(R (R Z5250 u79 79) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2482 u108 108),Z5958,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3563,Z6850,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7242,(R u1 Z41 1)⟩,⟨Z1139,(R (R Z4818 u8 8) u103 103),Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z5488,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2772 120),Z6204,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z276,Z4187,Z7555,Z276⟩,⟨Z1356,(R Z5064 u79 79),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3000 60),(R Z6448 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4416 u62 62),Z7761,(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),(R Z5166 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z6666,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4644 u62 62) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1734,(R Z5272 u79 79),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6006,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,Z6918,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u8 8),Z7314,(R u1 Z90 1)⟩,⟨Z1186,(R Z4839 u8 8),Z1186,Z1186⟩,⟨Z1951,(R Z5519 u62 62),Z1951,Z1951⟩,⟨(R u120 Z2817 120),Z6270,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z296,(R (R Z4224 u79 79) u103 103),Z7599,Z296⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨(R Z3048 u124 124),(R Z6532 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4493,Z7815,(R u76 Z547 76)⟩,⟨(R u93 Z1531 93),(R Z5210 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z5768,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,Z6704,Z3384,Z3384⟩⟩,⟨⟨Z981,(R Z4703 u62 62),Z981,Z981⟩,⟨Z1765,(R (R Z5301 u62 62) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6036,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,Z6987,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u8 8),Z7495,(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z4861 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1983,Z5542,Z1983,Z1983⟩,⟨(R u120 Z2883 120),Z6368,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4325,Z7694,(R (R Z351 u79 79) u103 103)⟩,⟨(R u60 Z1417 60),Z5120,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R Z5670 u62 62),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6568 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4550,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5229 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R Z5822 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3463,Z6810,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z999 20),(R Z4763 u8 8),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,Z7039,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,Z7086,(R u1 Z7 1)⟩,⟨(R u20 Z1004 20),(R (R Z4771 u8 8) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1826 44),Z5447,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2613 113),Z6108,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4042 u8 8) u62 62),Z7512,(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1286 93),(R (R Z4868 u8 8) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1998,Z5550,Z1998,Z1998⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6382,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z386,Z4336,Z7702,Z386⟩,⟨(R u60 Z1426 60),Z5129,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2233,Z5688,Z2233,Z2233⟩,⟨Z3208,Z6582,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4557 u103 103),Z671,Z671⟩,⟨(R u93 Z1590 93),(R Z5236 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z5845 u62 62),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z6829,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,Z7165,(R u65 Z28 65)⟩,⟨(R u24 Z1096 24),(R (R Z4805 u8 8) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1850,Z5472,Z1850,Z1850⟩,⟨Z2734,Z6156,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4156,Z7537,(R u65 Z232 65)⟩,⟨Z1341,(R (R Z4892 u8 8) u62 62),Z1341,Z1341⟩,⟨(R u120 Z2070 120),Z5576,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2989,Z6420,Z2989,Z2989⟩⟩,⟨⟨Z476,Z4378,Z7735,Z476⟩,⟨(R u93 Z1484 93),Z5151,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5720,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u120 Z3298 120),Z6620,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4600,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5258 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),Z5976,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3572,(R Z6862 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7259,(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),(R Z4825 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5497 u62 62),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6218,Z2777,Z2777⟩⟩,⟨⟨Z285,(R Z4199 u79 79),(R Z7566 u64 64),Z285⟩,⟨Z1363,(R (R Z5071 u62 62) u79 79),Z1363,Z1363⟩,⟨Z2136,(R Z5609 u103 103),Z2136,Z2136⟩,⟨(R u60 Z3009 60),Z6502,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z510,Z4427,Z7774,Z510⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5746,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z6676,Z3335,Z3335⟩⟩,⟨⟨Z929,Z4652,Z929,Z929⟩,⟨Z1750,(R (R Z5283 u62 62) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z6016,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,Z6953,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4002 u8 8),Z7347,(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z4844 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨Z2831,Z6284,Z2831,Z2831⟩⟩,⟨⟨Z315,(R Z4235 u79 79),Z7619,Z315⟩,⟨Z1404,Z5106,Z1404,Z1404⟩,⟨(R Z2185 u108 108),Z5653,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6546,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4516,(R Z7842 u64 64),(R u76 Z593 76)⟩,⟨(R u93 Z1536 93),(R Z5215 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z5788 u62 62),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3424,Z6728,Z3424,Z3424⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4751 u8 8) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1799,Z5419,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6058,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,Z6995,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7093,(R u1 Z12 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z4776 u8 8) u79 79) u103 103),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1830,Z5455,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6126,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4048 u8 8),Z7517,(R u76 Z178 76)⟩,⟨Z1304,(R (R Z4874 u8 8) u62 62),Z1304,Z1304⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R u49 Z2907 49),Z6392,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z394 80),Z4348,Z7708,(R u80 Z394 80)⟩,⟨(R u76 Z1442 76),Z5133,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2238 u108 108),(R Z5700 u62 62),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3234 u64 64),Z6592,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z696,Z4563,Z696,Z696⟩,⟨Z1606,(R Z5240 u79 79),Z1606,Z1606⟩,⟨(R u44 Z2446 44),Z5856,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3527,(R Z6838 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z7206,(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),(R (R Z4811 u8 8) u62 62),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u120 Z2762 120),Z6180,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z255,Z4164,Z7542,Z255⟩,⟨Z1348,(R (R Z4903 u8 8) u62 62),Z1348,Z1348⟩,⟨(R u120 Z2075 120),(R Z5590 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2993 u124 124),Z6432,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4392 u103 103),Z7742,(R u76 Z488 76)⟩,⟨(R u93 Z1488 93),(R Z5157 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z5726 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u120 Z3305 120),Z6654,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4616 u62 62),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z5988,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z6873 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u8 8),(R Z7282 u64 64),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z4830 u8 8) u103 103),Z1148,Z1148⟩,⟨Z1936,Z5510,Z1936,Z1936⟩,⟨Z2785,Z6238,Z2785,Z2785⟩⟩,⟨⟨Z289,(R Z4211 u79 79),Z7582,Z289⟩,⟨Z1376,Z5092,Z1376,Z1376⟩,⟨(R u44 Z2152 44),Z5616,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3041,Z6514,Z3041,Z3041⟩⟩,⟨⟨Z531,(R Z4464 u62 62),Z7789,Z531⟩,⟨(R u29 Z1505 29),(R Z5181 u62 62),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z5755,Z2329,Z2329⟩,⟨Z3352,Z6684,Z3352,Z3352⟩⟩,⟨⟨(R Z933 u84 84),(R Z4668 u62 62),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,(R (R (R Z5290 u62 62) u79 79) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6024,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R Z6958 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4011 u8 8),Z7383,(R u65 Z115 65)⟩,⟨Z1200,(R Z4852 u8 8),Z1200,Z1200⟩,⟨Z1971,Z5533,Z1971,Z1971⟩,⟨(R u120 Z2869 120),Z6352,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4251 u79 79),Z7625,(R Z321 u8 8)⟩,⟨Z1409,Z5110,Z1409,Z1409⟩,⟨Z2189,Z5657,Z2189,Z2189⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6554,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4531,(R Z7852 u64 64),(R u76 Z599 76)⟩,⟨(R u29 Z1555 29),(R Z5221 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z5801,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3452,Z6798,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z992 20),(R Z4756 u8 8),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1813 u103 103),Z5425,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6066,Z2575,Z2575⟩,⟨Z3689,Z7024,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7118,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4782 u8 8) u62 62) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u120 Z2666 120),Z6134,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4132,Z7522,(R Z190 u84 84)⟩,⟨Z1322,(R (R Z4878 u8 8) u103 103),Z1322,Z1322⟩,⟨Z2041,(R Z5561 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z6400 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4362 u62 62),Z7720,(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5141,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2243 44),Z5710,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3258,(R Z6600 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1644 80),(R Z5246 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2476 80),Z5939,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3553,Z6845,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7221,(R u1 Z38 1)⟩,⟨Z1127,(R Z4815 u8 8),Z1127,Z1127⟩,⟨(R Z1866 u108 108),(R Z5482 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,Z6196,Z2769,Z2769⟩⟩,⟨⟨Z267,(R Z4182 u62 62),Z7552,Z267⟩,⟨Z1353,(R Z5061 u79 79),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5598,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2997,Z6440,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z498 76),Z4403,Z7756,(R u76 Z498 76)⟩,⟨(R u93 Z1492 93),(R Z5163 u62 62),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5732,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z6662,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,(R Z5268 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z5996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u8 8),Z7310,(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),(R (R Z4836 u8 8) u62 62),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1946,Z5514,Z1946,Z1946⟩,⟨Z2807,Z6252,Z2807,Z2807⟩⟩,⟨⟨Z293,(R Z4219 u79 79),(R Z7587 u64 64),Z293⟩,⟨Z1383,Z5096,Z1383,Z1383⟩,⟨Z2170,(R Z5627 u103 103),Z2170,Z2170⟩,⟨Z3045,Z6524,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z541 76),Z4488,(R Z7807 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),(R Z5192 u62 62),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),(R Z5762 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,Z6694,Z3375,Z3375⟩⟩,⟨⟨Z962,(R Z4687 u62 62),Z962,Z962⟩,⟨Z1761,(R (R Z5296 u62 62) u79 79),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6030,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,Z6982,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u8 8),Z7491,(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4858 u8 8),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨(R u120 Z2877 120),Z6362,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4318,Z7691,(R Z347 u79 79)⟩,⟨Z1413,Z5117,Z1413,Z1413⟩,⟨(R u44 Z2198 44),(R Z5664 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6564,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4546 u62 62),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5226 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R Z5817 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3458,(R Z6805 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4760 u8 8) u103 103),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6080,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3703,(R Z7030 u64 64),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7131,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z4801 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),(R Z5465 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6146,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4147,Z7533,(R u1 Z201 1)⟩,⟨Z1329,(R Z4884 u8 8),Z1329,Z1329⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5570 u62 62),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z2962 60),Z6412,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z455,Z4368,(R Z7729 u64 64),Z455⟩,⟨(R u29 Z1476 29),Z5147,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5716,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3263,Z6612,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4587,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1659,(R Z5252 u79 79),Z1659,Z1659⟩,⟨(R u49 Z2490 49),Z5960,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R Z6855 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7243,(R u1 Z42 1)⟩,⟨Z1140,(R Z4819 u8 8),Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z5489,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2773 120),Z6210,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z277,Z4188,(R Z7556 u64 64),Z277⟩,⟨Z1357,(R (R Z5065 u79 79) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5603,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3002 60),Z6494,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z502,Z4418,(R Z7767 u64 64),Z502⟩,⟨(R u93 Z1496 93),(R Z5167 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,Z6668,Z3323,Z3323⟩⟩,⟨⟨Z908,(R Z4647 u103 103),Z908,Z908⟩,⟨Z1735,(R (R Z5275 u62 62) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,Z6926,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u8 8),Z7318,(R u1 Z91 1)⟩,⟨Z1187,(R Z4840 u8 8),Z1187,Z1187⟩,⟨Z1956,Z5520,Z1956,Z1956⟩,⟨(R u120 Z2818 120),Z6272,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z297,(R Z4227 u79 79),Z7606,Z297⟩,⟨Z1394,Z5102,Z1394,Z1394⟩,⟨Z2181,Z5638,Z2181,Z2181⟩,⟨(R Z3049 u124 124),Z6534,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4495,(R Z7816 u64 64),(R u76 Z548 76)⟩,⟨(R u93 Z1532 93),(R Z5211 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z5772 u62 62),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z6708 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z982,Z4707,Z982,Z982⟩,⟨Z1770,(R (R Z5305 u62 62) u79 79),Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6046,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,Z6989,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u8 8),Z7496,(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),(R Z4862 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1984,(R Z5543 u103 103),Z1984,Z1984⟩,⟨(R u120 Z2887 120),Z6370,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4326,Z7695,(R (R Z352 u79 79) u103 103)⟩,⟨(R u20 Z1418 20),Z5122,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2229,Z5671,Z2229,Z2229⟩,⟨Z3195,Z6570,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4551,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5230 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),(R (R Z5830 u62 62) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,Z6812,Z3464,Z3464⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4766 u8 8) u62 62),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6088,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3725,Z7054,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33273 ok33273)
