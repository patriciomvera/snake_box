import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s34775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523751521) (lf 7231862345302922264590) (lf 57349)) (node (lf 15503581351) (lf 1080958479508570156) (lf 1108013059601662040) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 7527055295275178770462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1071941932995690510) (lf 876647) (lf 876647))) (node (node (lf 13355901063) (lf 3326247) (lf 9076843000750429503508) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 123158389325888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 9371864818334892130348) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 1130533260654116912) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389073414974177288) (lf 3473755) (lf 9002803831672416895012) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 918820090991050768) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 8265105214304626065460) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194287) (lf 6493893499862860808200) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302683) (lf 117658683621392) (lf 1044931877553242160) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1080981565829988368) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 8855401037858544992332) (lf 761883) (lf 761883)) (node (lf 16980549813) (lf 9076842994153359736840) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7674737325460087685134) (lf 1335431)) (node (lf 15637733513) (lf 1080959579020197934) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 963857187447767070) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 1130493676490096662) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3408183) (lf 6789194535126662774806) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 1080973874818842696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 7896026214343152943150) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 107762542116932) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 3260777) (lf 8560181053094384680996) (lf 29139004465157)) (node (lf 134702322458773) (lf 819749693805658128) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 1144014369366474806) (lf 1728659) (lf 1728659)) (node (lf 7584210993) (lf 675614716802023432) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302559) (lf 89620667170844) (lf 891813887195267128) (lf 1302559)) (node (lf 1548349) (lf 7379472334386467536924) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 9372026976508780085344) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 675616915825278988) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 8559964871516177481748) (lf 2483200005)) (node (lf 1044936280432214152) (lf 1080962874132160564) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259986953) (lf 9298167906335885885470) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 792723704772952100) (lf 15638241445) (lf 15638241445))) (node (node (lf 918820095354028164) (lf 3547567) (lf 7305793441184017317910) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 1008923977362178134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730827) (lf 9371846805035894243374) (lf 16040730827) (lf 16040730827)) (node (lf 130307900154029) (lf 1130538759688732742) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 3342711) (lf 9076870031144286797860) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 1144009971319816208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184144532) (lf 9372080996614564446262) (lf 134155184144532) (lf 134155184144532)) (node (lf 132507192074417) (lf 8781442887394336833544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1835164) (lf 783713201077731358) (lf 8560226106682844512324) (lf 1835164)) (node (lf 16980091037) (lf 900805692213428252) (lf 16980091037) (lf 16980091037)) (node (lf 1810589) (lf 85221278679048) (lf 1810589) (lf 1810589)) (node (lf 135256306679992) (lf 7674638245168773726220) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 9076590799171296296980) (lf 2617319431)) (node (lf 59926672416805) (lf 1080971125167358006) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 8855256905078282829868) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1130512369261789222) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3391821) (lf 6494001601647080685604) (lf 11745222795)) (node (lf 132503030849709) (lf 1144037459110920259) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159822) (lf 9371765743541136310324) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007367613317292) (lf 1130533264412213352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5972877321) (lf 85766403489808) (lf 8707691961886615994416) (lf 5972877321)) (node (lf 35737953558581) (lf 117653516058640) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1080987063388209216) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 8560181037701221892104) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369347237) (lf 1008893184392585246) (lf 1071965570348023878) (lf 15369347237)) (node (lf 17114325167) (lf 8855401011470265925660) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1130534357749841932) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703804) (lf 1107962482066653196) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548869) (lf 8389533761) (lf 8560027918612425900046) (lf 548869)) (node (lf 127005875364007) (lf 1144008871808360492) (lf 1108016358136594520) (lf 127005875364007)) (node (lf 15369576645) (lf 6715425577628246376478) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581))) (node (node (lf 1140924423) (lf 3506477) (lf 6493992586751244533782) (lf 1140924423)) (node (lf 8707709974640019669132) (lf 138549404860480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9298167914032467279916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1130511270958104632) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3408225) (lf 7674674287159932289060) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 1144000075715018768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 8855446060660679245876) (lf 16174948557) (lf 16174948557)) (node (lf 17114718439) (lf 639585919782993928) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537050976269) (lf 131952334995472) (lf 1107982273275953200) (lf 33537050976269)) (node (lf 1548443) (lf 1135030259721961488) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 9298167931624653324364) (lf 680011) (lf 680011)) (node (lf 16980549861) (lf 6051171644292049518604) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 3227913) (lf 9076734911060837531662) (lf 1597579)) (node (lf 12416491657) (lf 1144009973803499566) (lf 12416491657) (lf 12416491657)) (node (lf 14430036103) (lf 7896107270340352737310) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 1130511268676403222) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3522871) (lf 792716003695263766) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1144024269602144328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 9371765740242601426990) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 3162479) (lf 8707800041680603316260) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 963864884028997648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 9298059833138968330294) (lf 16443400389) (lf 16443400389)) (node (lf 62129722695729) (lf 738665111585325064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399822) (lf 900827138327379996) (lf 1044936275599753272) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 9297933718055750565916) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 7181033515) (lf 100066497396790) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745221) (lf 783720897457799212) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1130504672546062372) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707908) (lf 3260741) (lf 891795195497594902) (lf 918828892453707908)) (node (lf 26941189365777) (lf 1135024764781297750) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027382927) (lf 8855401021365870575662) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091597) (lf 1130531063778312272) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532423) (lf 3391869) (lf 891803991590617126) (lf 118208171532423)) (node (lf 135802102669463) (lf 963869282075574288) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 1080973869248479296) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057660081) (lf 828737104132898824) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 819741998096760862) (lf 1062957271447437380) (lf 1351843)) (node (lf 4362592287) (lf 1080949679992602652) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 16376463544) (lf 9002803818478277361676) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 882786896731209748) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1144014371850010678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 963864884029161516) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 3539277) (lf 7674593222366639472676) (lf 11745353871)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1008905279020466228) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 1130534364192292972) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155861) (lf 95668450738192) (lf 7305793455477668479024) (lf 5973155861)) (node (lf 1405158271937331252) (lf 139646432968720) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108003719927611542) (lf 1144046255204073536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 9076689871766028861448) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 1134996726899245086) (lf 9076843028238220197958) (lf 125906229502117)) (node (lf 565315) (lf 9298239962830412316700) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1130485979371716622) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 9076861010750892507148) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 747675609374965774) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 95668450885678) (lf 9076870070726705397868) (lf 12416508069)) (node (lf 1630279) (lf 819741997895434270) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130500273425743892) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3178801) (lf 7674584207470803320854) (lf 13490004101)) (node (lf 26941189349391) (lf 139646432993344) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 9372080991117006307372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908965) (lf 1130531062167699512) (lf 1908965) (lf 1908965))) (node (node (lf 12013723795) (lf 3514795) (lf 9076626836764408348708) (lf 12013723795)) (node (lf 99517816152213) (lf 86865713807376) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 9372026952319524274228) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017710) (lf 666607517547266056) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020038606860) (lf 139648916504592) (lf 9076843016143592292400) (lf 10478164998020038606860)) (node (lf 1564827) (lf 1144052852273938448) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9372081008709192351820) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 639588118806249484) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1089541) (lf 3195149) (lf 8707908115977032499214) (lf 1089541)) (node (lf 15637881009) (lf 98960543318068) (lf 15637881009) (lf 15637881009)) (node (lf 48933166964805) (lf 9371846796239801221150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1130531059885998102) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 9002803823975835500566) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 1008918479804039244) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1008901980485582894) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 1130517868967493702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 3457393) (lf 1044925280483475492) (lf 810733704834072708)) (node (lf 31339772698647) (lf 810743593928343568) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832672917) (lf 9298077847537477845046) (lf 14832672917) (lf 14832672917)) (node (lf 7584161841) (lf 747672310840082440) (lf 7584161841) (lf 7584161841))) (node (node (lf 12819095695) (lf 1008892084880957468) (lf 9076861034940148318264) (lf 12819095695)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130504670667014152) (lf 6241755165) (lf 6241755165)) (node (lf 140204310323383) (lf 8560027917512914272268) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 8560027921910960783380) (lf 11074117765)) (node (lf 11745452171) (lf 900827140072210486) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 8264925065921484406828) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1130517866685792292) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 1062931982679998486) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 1144031961552699459) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040681615) (lf 9298167915131978907694) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 1130538760359821392) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851410) (lf 3359103) (lf 1107976775717814310) (lf 963870386419851410)) (node (lf 135801968320663) (lf 100059853537296) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1008918473160097856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 7674728314962298044424) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 900809546275553310) (lf 9076843027138708570180) (lf 1351717)) (node (lf 8523341879) (lf 8265042150715703230492) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1130538755527983112) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 882782498684698636) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 8560181044298291658772) (lf 9597689991)) (node (lf 97318390292645) (lf 109964249595968) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 1144008871808335916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911047) (lf 1130504673351368752) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3359063) (lf 6789194542823244169252) (lf 44531361898509)) (node (lf 12148170899) (lf 1144052854756982908) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 7527172400960118521908) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 1130537662861443182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1261056277933637652) (lf 100066497314832) (lf 7674737344151785357360) (lf 1261056277933637652)) (node (lf 1515701) (lf 1080973869248479248) (lf 1515701) (lf 1515701)) (node (lf 6510288983) (lf 8855401035659521736776) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781798452) (lf 9076734907762302648328) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 56628540203047) (lf 783720904101576748) (lf 1062963868517204048) (lf 56628540203047)) (node (lf 1614019) (lf 7379472335485979164702) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1130500273023090702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 6493929531958414721038) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7305793436785970806798) (lf 1335429)) (node (lf 11879637129) (lf 918829986596020270) (lf 11879637129) (lf 11879637129)) (node (lf 12027664485213765386246) (lf 9297978755151535980574) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 1130534358286712852) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3391797) (lf 6494001593950499291158) (lf 9597722763)) (node (lf 61026184060943) (lf 963880277192015907) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 8855247898978539700270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 1130538758749208632) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3342691) (lf 8560172045895129923620) (lf 1220629)) (node (lf 134702591025317) (lf 1080950779503951888) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 963870381587300406) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946225) (lf 6124994647185017716744) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684861581) (lf 783712101566103580) (lf 7305793459875714990136) (lf 12684861581)) (node (lf 1400987) (lf 6420241642551826022428) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 9298239994716249522262) (lf 1827027) (lf 1827027)) (node (lf 13798700558169410289718) (lf 666609716570521612) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 6051207677487115059220) (lf 4630585349)) (node (lf 1044936280432230564) (lf 1008905283517022260) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874311) (lf 8855401012569777553438) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1130538756467507222) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3440961) (lf 828744800714293270) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1144026466477916236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 7896107279136445759534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 1130531063107223622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 3211639) (lf 8707908128071660404772) (lf 3691241495)) (node (lf 65424633159703) (lf 918829986595848208) (lf 65424633159703) (lf 65424633159703)) (node (lf 120960373522580) (lf 9298167919530025418806) (lf 120960373522580) (lf 120960373522580)) (node (lf 132507192107241) (lf 7674638242969750470664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033680028) (lf 1134996726765027356) (lf 8707755023276515573828) (lf 15033680028)) (node (lf 12685058205) (lf 8855247889082935050268) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1130512367248523272) (lf 16980386013) (lf 16980386013)) (node (lf 16577896633) (lf 9076536751577721241612) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 26941055131685) (lf 1008906378532118582) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 8855247897879028072492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1130531060825522212) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448981879765196806) (lf 3342663) (lf 8707908120375079010326) (lf 9961448981879765196806)) (node (lf 62126769446929) (lf 1135030262339436640) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845455) (lf 9372080992216517935150) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007368016167084) (lf 138004682096728) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675913) (lf 3473791) (lf 7305739412282139934768) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 1080963973643681808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 1008923970718318656) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 8781532959386884407304) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348923200854310916) (lf 963859941058854942) (lf 8560226107782356140102) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 7896125283639350624284) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1130512367516958732) (lf 1843423) (lf 1843423)) (node (lf 8389566573) (lf 8560181039900245147660) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 1062930883168370708) (lf 10134610055)) (node (lf 130304007577765) (lf 117653516083264) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 9298059827641410191404) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 1130517867491098672) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3539287) (lf 792723700276658212) (lf 26939175837705)) (node (lf 16308920467) (lf 810733698323546128) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 7896125296833490157620) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 5534653800828964536328) (lf 16175194343) (lf 16175194343))) (node (node (lf 253979) (lf 109955995164688) (lf 9002902917461288992816) (lf 253979)) (node (lf 516139) (lf 1080976068271767568) (lf 516139) (lf 516139)) (node (lf 778333) (lf 9371954905720602493000) (lf 778333) (lf 778333)) (node (lf 16443662517) (lf 1098953083654438920) (lf 16443662517) (lf 16443662517))) (node (node (lf 10847144912192639614982) (lf 918828887084392492) (lf 9076861048134287851600) (lf 10847144912192639614982)) (node (lf 1613893) (lf 9297933719155262193694) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1130517865209397262) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 675618015336906766) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90117) (lf 8523751489) (lf 7305649321597894688782) (lf 90117)) (node (lf 12282290311) (lf 1080958476085649452) (lf 1071986461069115480) (lf 12282290311)) (node (lf 11953940559313576148996) (lf 7895990176750040891422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 1130534357884059662) (lf 942183) (lf 942183))) (node (node (lf 13356032135) (lf 3375405) (lf 9076861015148939018260) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 131952334995520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8855401020266358947884) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 1130534360165761072) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750796) (lf 3539291) (lf 9076590807967389319204) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 963856087935844368) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078722576) (lf 8855401024664405458996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718443) (lf 7231763262812585050120) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269907) (lf 123156241842192) (lf 1062946276331159600) (lf 1269907)) (node (lf 1564861) (lf 1135024762163740688) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 9298122895628379537484) (lf 778315) (lf 778315)) (node (lf 2007269) (lf 8781713103371979554824) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597575) (lf 3383707) (lf 891790797451083790) (lf 1597575)) (node (lf 12416589989) (lf 1080959575597277230) (lf 12416589989) (lf 12416589989)) (node (lf 13490512007) (lf 1080950779504230430) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1130494776001740822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3424567) (lf 7231916392896497319958) (lf 15944059559947)) (node (lf 91277957943850287122169894) (lf 1135017065582231619) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 138001863344196) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 3309929) (lf 8707755005684329529380) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 94562295316496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7527172402059630149686) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 6493992579054663139336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551816850382935736334) (lf 85766403784732) (lf 8560181064089500958776) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 7895981168451274506268) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 17114783959) (lf 6125057699778824273932) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 1400875) (lf 1135006073083625524) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 9298239963929923944478) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 792723702625468452) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3178821) (lf 882787996242837526) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1080981569252753494) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 7896125293534955274286) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091621) (lf 114359611883600) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488019) (lf 3449251) (lf 792724799788285990) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 98960341893136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 918844280247222336) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 9002803816279254106120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 303139) (lf 810737553727979550) (lf 8707800059272789360708) (lf 303139)) (node (lf 1564735) (lf 918820090991345692) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 74775045799944) (lf 16980353229) (lf 16980353229)) (node (lf 16510779576) (lf 792710506137124876) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 828743701202665492) (lf 4764803079)) (node (lf 59926672416781) (lf 1135007172595253302) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 9297978762848117375020) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 3440973) (lf 6789149506826970382372) (lf 96217938911367)) (node (lf 16174686383) (lf 1144037463741677664) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065127054) (lf 900818886352961588) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999))) (node (node (lf 5973155863) (lf 89620801110032) (lf 8781478938181588418608) (lf 5973155863)) (node (lf 3825655861) (lf 123151745286160) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 1135030259721961536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148056197) (lf 1008913529518686238) (lf 1107994367903858758) (lf 12148056197)) (node (lf 17114325151) (lf 9298122869240100470812) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1130537656284774412) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054572732) (lf 8707908114877520871436) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 90119) (lf 8389402689) (lf 8707601871202370748430) (lf 90119)) (node (lf 127005338427527) (lf 810743601377476654) (lf 8781713156148537688168) (lf 127005338427527)) (node (lf 15369609413) (lf 7379508364282998194206) (lf 15369609413) (lf 15369609413)) (node (lf 1925349) (lf 1130494775867523092) (lf 1925349) (lf 1925349))) (node (node (lf 4899086345) (lf 3359023) (lf 6789140491931134230550) (lf 4899086345)) (node (lf 8707709976289488437388) (lf 138546787147840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9371954890327439704108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 1130512370469748792) (lf 1908967) (lf 1908967))) (node (node (lf 10134659219) (lf 3440993) (lf 828752497295687716) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 774706000279355408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 9298167918430513791028) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 5534689829625983565832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478020865789331144716) (lf 131948912074768) (lf 8707908134668730171440) (lf 10478020865789331144716)) (node (lf 2056381) (lf 1144037459110920208) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 9371954907919625748556) (lf 679963) (lf 679963)) (node (lf 16980549813) (lf 6493893502061884063756) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1044913185855569934) (lf 1335443)) (node (lf 15637880997) (lf 1144009971319988270) (lf 15637880997) (lf 15637880997)) (node (lf 8486466154191170060422) (lf 8265042151815214858270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3277113) (lf 8560081966206000955414) (lf 42334217707533)) (node (lf 131403519221931) (lf 963882476215304259) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960662733) (lf 900815587818078254) (lf 130306960662733) (lf 130306960662733)) (node (lf 59930564993069) (lf 1130534361507938372) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10537312389) (lf 3244399) (lf 8781587017975575740452) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 1080958476085461008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14161584277) (lf 9371846809433940754486) (lf 14161584277) (lf 14161584277)) (node (lf 7584194609) (lf 8707601867903835865096) (lf 7584194609) (lf 7584194609))) (node (node (lf 10671546511) (lf 918820090991370268) (lf 1062950674377670712) (lf 10671546511)) (node (lf 4094074925) (lf 9371720694350722990108) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 1130494775062216712) (lf 8389402717) (lf 8389402717)) (node (lf 16577650871) (lf 7305649320498383061004) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 7305649324896429572116) (lf 11074084997)) (node (lf 11745468587) (lf 100060054945846) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7379481350381815316524) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3293509) (lf 8560181045397803286550) (lf 1171471)) (node (lf 62125695688749) (lf 1135024762163740739) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730767) (lf 9298122879135705120814) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 1130533262801600592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782210711) (lf 3416479) (lf 8781541983078813581350) (lf 118209782210711)) (node (lf 100617327796375) (lf 1080962874132037648) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 1135017065582231616) (lf 65426781003847) (lf 65426781003847)) (node (lf 132506789224625) (lf 8707691939896383438856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1368227) (lf 89620801388574) (lf 1071964470836396100) (lf 1368227)) (node (lf 8523358271) (lf 1134992876326354972) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 1130533257969762312) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 828739303156154380) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3178789) (lf 8560172037099036901396) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 1144014369366499382) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595131529) (lf 1008900880973955116) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3178833) (lf 747687704002871332) (lf 783713206178758790)) (node (lf 3691421747) (lf 1144046257687216240) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1080962874132135988) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573166) (lf 1130537662727225452) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5973155849) (lf 95662008287248) (lf 7674728336952530599984) (lf 5973155849)) (node (lf 12416639157) (lf 918844280247222288) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 1144052852273938496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329415221) (lf 936823495189987336) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 1134993975838007326) (lf 9076861042636729712710) (lf 8412526040113556504708)) (node (lf 581699) (lf 9372026939125384740892) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 738675560569667598) (lf 1843297) (lf 1843297)) (node (lf 8523800687) (lf 6051198666989325418510) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7674638246268285353998) (lf 1106053)) (node (lf 11208532105) (lf 95662008434734) (lf 9076897092324469669996) (lf 11208532105)) (node (lf 56630687899719) (lf 7379517371482252951582) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925351) (lf 1130512368053829652) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3211569) (lf 738672808166719510) (lf 109960357789828)) (node (lf 26941189316623) (lf 139651063988288) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 7379508373079091216430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 1130533261190987832) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3539297) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 134702322573461) (lf 900806791724777488) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 9372080995515052818484) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 139646432993296) (lf 8781713125362212110384) (lf 10537312397)) (node (lf 2056383) (lf 6346391615862070296604) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 8855446079352376918102) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 5534689831825006821388) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3244301) (lf 8781695092272004923406) (lf 872488965)) (node (lf 15637815433) (lf 900818886352986164) (lf 15637815433) (lf 15637815433)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130533258909286422) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 9076590800270807924758) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 1080976068271767619) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1080959575597252654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 108862053744710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 3482023) (lf 1062939679261392932) (lf 1237015)) (node (lf 65424767508519) (lf 819750793317302288) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482261) (lf 8855401025763917086774) (lf 16443482261) (lf 16443482261)) (node (lf 62129454063665) (lf 6789194527430081380360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140077751713934) (lf 1008913529384468508) (lf 7674737355146901635140) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 7379508363183486566428) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 882790748243132424) (lf 8389369885) (lf 8389369885)) (node (lf 140204310192311) (lf 8707601870102859120652) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 8781388850795878055956) (lf 13221601413)) (node (lf 15772016811) (lf 918834384642531382) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8855220876281263800364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1044925280483049499) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3227975) (lf 1071939182068957206) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 1080987066810892384) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845511) (lf 9371954891426951331886) (lf 16040845511) (lf 16040845511)) (node (lf 130307497500845) (lf 127553751547992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870385950048390) (lf 3383707) (lf 8707908129171172032550) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 900819985864507408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1080976068271767616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919390896) (lf 882780299661443080) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29140078338053) (lf 900806791725080606) (lf 9076861041537218084932) (lf 29140078338053)) (node (lf 4228243487) (lf 8855337961075482624028) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 8707754996888236507156) (lf 10134560903)) (node (lf 97318390292621) (lf 112161125400640) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 7527172396562072010796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3408215) (lf 7231916400593078714404) (lf 26939175854089)) (node (lf 16308936883) (lf 1144052852273938499) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418129) (lf 8265042163909842763828) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194347) (lf 1130538762373087342) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261056277933637640) (lf 100060054863888) (lf 891809489148756016) (lf 1261056277933637640)) (node (lf 499763) (lf 1135017065582231568) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 9298122893429356281928) (lf 5973401673) (lf 5973401673)) (node (lf 1675403390463279156) (lf 1044909887320686600) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10846928735012479320070) (lf 94568939257900) (lf 1107999865461997648) (lf 10846928735012479320070)) (node (lf 1630403) (lf 7527046288075924013086) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1130504671069667342) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443678910) (lf 6789077437138304417806) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 7674728318260832927758) (lf 1597573)) (node (lf 15637815463) (lf 963865988708352046) (lf 15637815463) (lf 15637815463)) (node (lf 12027736542807803314182) (lf 9371765731446508404766) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 1107970730417373204) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3424565) (lf 6789149499130388987926) (lf 11476770955)) (node (lf 25841409253391) (lf 963880277192015939) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9297969756748374245422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946329107) (lf 3178857) (lf 8781532974780047196196) (lf 1946329107)) (node (lf 134702591025301) (lf 1134993975837704208) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1008906378532094006) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 6493929528659879837704) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832345229) (lf 810733699330375708) (lf 882806687940509752) (lf 14832345229)) (node (lf 2056363) (lf 6641602571436743295004) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 9372026971011221946454) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 9076464693983683182604) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 6493929535256949604372) (lf 1409392645)) (node (lf 1044931881714614408) (lf 1008905279020490804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453641) (lf 9298122870339612098590) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3473729) (lf 8560117995003019984918) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 1144026463994478659) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 8265042160611307880494) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 1130533262130511942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838725143) (lf 3252619) (lf 8781695104366632828964) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 963865983540641808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134155184259220) (lf 9371954895824997842998) (lf 134155184259220) (lf 134155184259220)) (node (lf 132507192107217) (lf 792708307113869320) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033680028) (lf 1134992876326379548) (lf 8781541999571487998020) (lf 15033680028)) (node (lf 16980091061) (lf 7379517370382741323804) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 936833943771676680) (lf 15101304989) (lf 15101304989)) (node (lf 16577798329) (lf 6789149493632830849036) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1105927) (lf 3490077) (lf 7305703368091958116372) (lf 1105927)) (node (lf 24741897609229) (lf 1008913531129298998) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9297969755648862617644) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 1130500274633703462) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879698046982) (lf 3424585) (lf 8781695096670051434518) (lf 9961448981879698046982)) (node (lf 11216124826914795126800) (lf 1135030259721961539) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1071978771065159878) (lf 7379517383576880857140) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855504637150434525356) (lf 138005084799064) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825393685) (lf 3506559) (lf 7674674293757002055728) (lf 3825393685)) (node (lf 9076653869361651826838) (lf 1135007169977434128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1080981565829988416) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927598900822020) (lf 963857187447791646) (lf 8707800060372300988486) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 8855355975473992138780) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 1130517865075179532) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 8707800028486463782924) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 1071938082557329428) (lf 11208351879)) (node (lf 103915728511117) (lf 117660831105088) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 9371846803936382615596) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 138000521166896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 3277145) (lf 8560081973902582349860) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 819740897712504848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192721) (lf 8855355988668131672116) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 6493884492663606050824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 221203) (lf 109964249595920) (lf 9076689893756261417008) (lf 221203)) (node (lf 1007679) (lf 1135019264605519888) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 9298239987019668127816) (lf 761939) (lf 761939)) (node (lf 16980549875) (lf 1107960283043397640) (lf 16980549875) (lf 16980549875))) (node (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 1062977062656868440) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 6641611579735509680158) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 137998239465486) (lf 876645) (lf 876645)) (node (lf 8523849841) (lf 6125057700878335901710) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 155653) (lf 8523620417) (lf 7674584203072756809742) (lf 155653)) (node (lf 15503646887) (lf 1135001675037114412) (lf 1099008059235991640) (lf 15503646887)) (node (lf 11953940561512599404548) (lf 8855220868584682405918) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843843) (lf 1130537656418992142) (lf 843843) (lf 843843))) (node (node (lf 7305658333200028598407) (lf 3391789) (lf 9076870022348193775636) (lf 7305658333200028598407)) (node (lf 8707655931444491223180) (lf 131948912074816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 9298122878036193493036) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621357445551800392) (lf 1130537658700693552) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10035389090457605750792) (lf 3318163) (lf 7231952429390097743908) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 1080949679992307728) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 9298122882434240004148) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 7305550239107557474312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 123151745310736) (lf 1071953475720118320) (lf 1269899)) (node (lf 1548467) (lf 1144031961552699408) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 9371909871923351961676) (lf 1007711) (lf 1007711)) (node (lf 16443547829) (lf 9003074032256896827400) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3178761) (lf 8560181040999756775438) (lf 1204363)) (node (lf 11879620745) (lf 1135002774548742190) (lf 11879620745) (lf 11879620745)) (node (lf 127008023060679) (lf 1134993975837982750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582155) (lf 3473719) (lf 7305703369191469744150) (lf 24740152582155)) (node (lf 91277957880799342247591950) (lf 1135017070347386952) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301381) (lf 8855256906177794457646) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 1044942876092203076) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537312403) (lf 3342697) (lf 936838888352776228) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 900814488306286608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 6789140484234552836104) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960965571011592206) (lf 900805692213190684) (lf 9076689898154307928120) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8264916049926136627228) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 9372081028500401651824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 6493992581253686394892) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 6493992585651732906004) (lf 4630814725)) (node (lf 3154485291) (lf 1144013272338382900) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 9372026940224896368670) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1130500274499485732) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3195205) (lf 8707745990788493377558) (lf 918828892453707914)) (node (lf 1450033) (lf 1080981565829988419) (lf 1450033) (lf 1450033)) (node (lf 14966988999) (lf 8855355985369596788782) (lf 14966988999) (lf 14966988999)) (node (lf 132507057823949) (lf 138002668650576) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532435) (lf 3187075) (lf 8707655927592038826022) (lf 118208171532435)) (node (lf 105015777091735) (lf 900818886352863248) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 963880277192015936) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 9076590792574226530312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 810734798842003486) (lf 9076734940747651481668) (lf 319523)) (node (lf 4362592311) (lf 963856087936139292) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 137997836812296) (lf 14832738461) (lf 14832738461)) (node (lf 135256306679992) (lf 8560081960708442816524) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1543626759) (lf 3473695) (lf 8781478922788425629716) (lf 1543626759)) (node (lf 59926403915789) (lf 1135007169977540662) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 900814488306450476) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 137999850078246) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 3457357) (lf 7231871364596804927524) (lf 10671480967)) (node (lf 16174686381) (lf 1135039058432458864) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770662473870) (lf 918833285130879028) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 1130537662458789992) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825377289) (lf 94568939094032) (lf 9002839867066505691184) (lf 3825377289)) (node (lf 4362543159) (lf 131948912050192) (lf 4362543159) (lf 4362543159)) (node (lf 999917328870719638) (lf 1144037459110920256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 8781541966586139164680) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 1080953531370700830) (lf 8707908146763358076998) (lf 15369412773)) (node (lf 4362543153) (lf 9371909845535072895004) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 1130538755796418572) (lf 2089183) (lf 2089183)) (node (lf 1139548160517701820) (lf 8781695091172493295628) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548871) (lf 7584096321) (lf 8781388847497343172622) (lf 548871)) (node (lf 8486322024707295297670) (lf 819750800632234030) (lf 9003074085033454960744) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 8264952079822667284510) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 792714901499109396) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3457327) (lf 7231862349700968775702) (lf 9740205138888510980100)) (node (lf 1433647) (lf 138551552344128) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 9298239971626505338924) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145189) (lf 1130517868027969592) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3473761) (lf 8560118002699601379364) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 783713199668314128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948553) (lf 9371954894725486215220) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 6493920521460625080328) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 138549404860432) (lf 8781695110963702595632) (lf 10478164980977407000588)) (node (lf 1564851) (lf 1135039055815114768) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 9298239989218691383372) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 6789041407241773760524) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1071934784022446094) (lf 1597587)) (node (lf 15637717129) (lf 819754099167117364) (lf 15637717129) (lf 15637717129)) (node (lf 1646665) (lf 8855337962174994251806) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1130517865746268182) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3359035) (lf 8707655918795945803798) (lf 42334217805837)) (node (lf 97318524477583) (lf 963882483530252364) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 918829986595995694) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 1107993270875504708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990677) (lf 3285391) (lf 9002947946860493013028) (lf 12147990677)) (node (lf 1499191) (lf 1135001672419213328) (lf 1499191) (lf 1499191)) (node (lf 16443400341) (lf 7896125297933001785398) (lf 16443400341) (lf 16443400341)) (node (lf 62129722499121) (lf 6494001586253917896712) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12819095703) (lf 963859940924637212) (lf 1071957873766629432) (lf 12819095703)) (node (lf 4094074909) (lf 7379481341585722294300) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 792718755695558664) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421687) (lf 7674584201973245181964) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 7674584206371291693076) (lf 13221568645)) (node (lf 11611234443) (lf 107214598045750) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 7527055302971760164908) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1130512369127571492) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226311) (lf 3342661) (lf 936831191771381782) (lf 25839664226311)) (node (lf 35737416622097) (lf 1135024766928781398) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681671) (lf 9371909855430677545006) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 1130534362313244752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003734659206) (lf 3473789) (lf 1044926379995103270) (lf 819742003734659206)) (node (lf 135801968418967) (lf 1135006070465789968) (lf 135801968418967) (lf 135801968418967)) (node (lf 65427317907527) (lf 1144024264971190336) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085498367919587536) (lf 8781478916191355863048) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1400995) (lf 86865915412510) (lf 1107993268392230980) (lf 1400995)) (node (lf 4228309039) (lf 1144000075715313692) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 1130534357481406472) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 8707691942095406694412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 9076680871163843870740) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 109962102112320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 1080958476085624876) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 3211601) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 3557187603) (lf 1144046255204073539) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 1135006070465888308) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541540398) (lf 1108015261108060268) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1261038683465875464) (lf 98966985670672) (lf 882802289893998640) (lf 1261038683465875464)) (node (lf 12416639157) (lf 963880277192015888) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8855355999663247949896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 8560226073697495678984) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368103) (lf 1144003926154002462) (lf 9076870049835984470086) (lf 1368103)) (node (lf 614467) (lf 9372080982320913285148) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 1130493675953225742) (lf 6510321745) (lf 6510321745)) (node (lf 115457101795695841518534718) (lf 9076464695083194810382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 792711605648752654) (lf 1138821)) (node (lf 15637733541) (lf 900815587818102830) (lf 15637733541) (lf 15637733541)) (node (lf 47833655336967) (lf 7527091324072197799966) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892547) (lf 137998642118676) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3244337) (lf 8560027923010472411158) (lf 1138699)) (node (lf 61026184060967) (lf 918844280247222339) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 7896017207143898185774) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974505) (lf 1130534360702631992) (lf 1974505) (lf 1974505))) (node (node (lf 14161436819) (lf 3195235) (lf 7674728330355460833316) (lf 14161436819)) (node (lf 103916265447573) (lf 918821190502694928) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 900819985864589366) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 8781316786604770230280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684861589) (lf 711654507528044572) (lf 9003074054247129382960) (lf 12684861589)) (node (lf 1466539) (lf 7379409283991684235292) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 9298167937122211463254) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390102) (lf 6051198665889813790732) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 8781713106670514438158) (lf 1409359877)) (node (lf 15637880969) (lf 900827139937992756) (lf 15637880969) (lf 15637880969)) (node (lf 40136939708425) (lf 8855355976573503766558) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1130534358420930582) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049483) (lf 3375425) (lf 7305739397988488773654) (lf 95118293049483)) (node (lf 105015105872015) (lf 1135019267223158860) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 1135002771931004974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 138001997561926) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080563219) (lf 3195253) (lf 1071946878650351652) (lf 2080563219)) (node (lf 30239992635415) (lf 95661806960656) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443285653) (lf 9298122883533751631926) (lf 16443285653) (lf 16443285653)) (node (lf 7583965233) (lf 7231916385199915925512) (lf 7583965233) (lf 7583965233))) (node (node (lf 15100797085) (lf 1080953531236483100) (lf 891820484265033796) (lf 15100797085)) (node (lf 8389107741) (lf 7527082315773431414812) (lf 8389107741) (lf 8389107741)) (node (lf 1843421) (lf 1130511267736879112) (lf 1843421) (lf 1843421)) (node (lf 9372058511608756486326) (lf 8781388846397831544844) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 9076545763175022510100) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 963870386754863158) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 7379508371979579588652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1044925283906158628) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 3260743) (lf 1098960780235833366) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 1080987063388209219) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966907023) (lf 9298239972726016966702) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 138004279394392) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851398) (lf 3408255) (lf 9076861025044543668262) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 918834384642424848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1135019264605519936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 8560172030501967134728) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 55528894341157) (lf 900827138461597726) (lf 9076870048736472842308) (lf 55528894341157)) (node (lf 8523341871) (lf 9298059818845317169180) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 792710508485935116) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 9076680866765797359628) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 9076734914359372414996) (lf 11208302727)) (node (lf 130304007577771) (lf 112155286855744) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747592) (lf 7896107278036934131756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781959) (lf 1130512369932877872) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3424599) (lf 7305703376888051138596) (lf 44531361898505)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 8855337974269622157364) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 5239505895649074839560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1261056277933621256) (lf 10939269136) (lf 8560181059691454447664) (lf 1261056277933621256)) (node (lf 499755) (lf 1144024264971190288) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 9371909869724328706120) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 1062924286098604040) (lf 16980549875) (lf 16980549875))) (node (node (lf 10847144912193109418018) (lf 94562496806956) (lf 8707908152260916215888) (lf 10847144912193109418018)) (node (lf 1663171) (lf 7895981169550786134046) (lf 1663171) (lf 1663171)) (node (lf 15101305041) (lf 1130511268139532302) (lf 15101305041) (lf 15101305041)) (node (lf 1148555360443547838) (lf 7231799294908138962958) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 882783598196326414) (lf 1138823)) (node (lf 12416508041) (lf 1008901980485607470) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 900806791725056030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1130538756333289492) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506485) (lf 7305658333195195957270) (lf 11476787339)) (node (lf 34637770711055) (lf 963880284506996808) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 819750793988456494) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3211625) (lf 7674737337554715590692) (lf 29139004465171)) (node (lf 103915996881045) (lf 783720896249823248) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 1080963973643763766) (lf 1761491) (lf 1761491)) (node (lf 62129856913489) (lf 6789077433839769534472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572181645) (lf 819744752848519196) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 2056347) (lf 6715389547731715719196) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 9372081014206750490710) (lf 2056415) (lf 2056415)) (node (lf 16577880279) (lf 6051207673089068548108) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 6789077440436839301140) (lf 2483134469)) (node (lf 1044936279761125512) (lf 1008913530995081268) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745223) (lf 9371909846634584522782) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1130494776941264932) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3506497) (lf 8781478923887937257494) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 1008923975214694486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 8855337970971087274030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 1130534361642156102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5838921751) (lf 3277175) (lf 9076843009546522525732) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1080959575597105168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154513055892) (lf 9298239977124063477814) (lf 134154513055892) (lf 134154513055892)) (node (lf 132507192107185) (lf 8560081958509419560968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033680028) (lf 1144003926019784732) (lf 9076689904751377694788) (lf 15033680028)) (node (lf 12684992669) (lf 7896026204447548293148) (lf 12684992669) (lf 12684992669)) (node (lf 1810637) (lf 1130517864806744072) (lf 1810637) (lf 1810637)) (node (lf 16443580601) (lf 7231916387398939181068) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 792714904183635988) (lf 1006706695)) (node (lf 59926403964941) (lf 1080963977066709046) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 7379517379178834346028) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3457353) (lf 9076843001849941131286) (lf 96217938911371)) (node (lf 11216124835161333678096) (lf 1135030264486920288) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999913480043151502) (lf 8264961099116549947444) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298240007368015970476) (lf 135250333057112) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972877333) (lf 3539327) (lf 828759094365454384) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 109955995140112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1135024762163740736) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 7674737322161552801800) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148121765) (lf 963877533244899358) (lf 1044943972181147718) (lf 12148121765)) (node (lf 17114325175) (lf 9298077833243826683932) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 1130531059214909452) (lf 15101321375) (lf 15101321375)) (node (lf 139104664527069) (lf 1044912086343942156) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 1107966880113164308) (lf 13355835527)) (node (lf 130304007577741) (lf 123156241842240) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 7896125292435443646508) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3359067) (lf 8707655926492527198244) (lf 44533509398541)) (node (lf 1482805) (lf 85766202163216) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 9298077846437966217268) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734831) (lf 7674476113383164837896) (lf 17114734831) (lf 17114734831))) (node (node (lf 221195) (lf 112155286593552) (lf 936845485422542896) (lf 221195)) (node (lf 417835) (lf 1144026463994478608) (lf 417835) (lf 417835)) (node (lf 761931) (lf 9372026963314640552008) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 8707908112678497615880) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282355879) (lf 1008900880973979692) (lf 1071984262045827160) (lf 12282355879)) (node (lf 11953940561512800755778) (lf 6715398556030482104350) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181)) (node (lf 8523849825) (lf 6493992582353198022670) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 286725) (lf 8389533793) (lf 738668410120208398) (lf 286725)) (node (lf 100617059360903) (lf 1144008874291871788) (lf 1108015258624950360) (lf 100617059360903)) (node (lf 13758963909) (lf 9371729702649489375262) (lf 13758963909) (lf 13758963909)) (node (lf 106994141370981130044981282) (lf 1130538755930636302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1122313) (lf 3457325) (lf 6125057705276382412822) (lf 1122313)) (node (lf 8707709976289488486540) (lf 131954482479168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710733) (lf 8855446056262632734764) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621357445551784008) (lf 1130538758212337712) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10035389090457605734408) (lf 3375457) (lf 7305739405685070168100) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 1134992876326060048) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 9371909858729212428340) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 7674485120582419595272) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 123158389325840) (lf 1098975073886994480) (lf 1286173)) (node (lf 1548459) (lf 1080987063388209168) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 8855446073854818779212) (lf 778267) (lf 778267)) (node (lf 2007221) (lf 9076861008551869251592) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335435) (lf 3211529) (lf 936826793724870670) (lf 1335435)) (node (lf 15637815461) (lf 1135002771931029550) (lf 15637815461) (lf 15637815461)) (node (lf 15503909063) (lf 1144001175226941470) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 1130504671606538262) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3506487) (lf 7674638250666331865110) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 1144024264971190339) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9297978763947629002798) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925139) (lf 3244397) (lf 8560226089090658467876) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 918828887084204048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 8855337975369133785142) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 7674584199774221926408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 900805692213452828) (lf 9076734934150581715000) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 8855211860285916020764) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130481580922486792) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 6789140490831622602772) (lf 9463472261)) (node (lf 3154468875) (lf 1144013269854871604) (lf 3154468875) (lf 3154468875)) (node (lf 44535120437257) (lf 9372080983420424912926) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 828752501791981604) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 9076680872263355498518) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 1080981571400237142) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730823) (lf 9298077843139431333934) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 1044949473161969744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488007) (lf 3219847) (lf 882796792335859750) (lf 100615985488007)) (node (lf 101717107859607) (lf 918833285130780688) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1008916274136809536) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 7305739390291907379208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 417827) (lf 819744752982736926) (lf 1044942872669519940) (lf 417827)) (node (lf 4362592303) (lf 1008892084880932892) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1044920334828765192) (lf 16980353181) (lf 16980353181)) (node (lf 16510681272) (lf 8707655913298387664908) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 7305793440084505690132) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1135014320695902262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 918828887084367916) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3490125) (lf 7305658340891777351716) (lf 11745222791)) (node (lf 131953275027628) (lf 1135039055815114819) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 963869282075672628) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 1130538761970434152) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5972860937) (lf 94562496643088) (lf 9076626843361478115376) (lf 5972860937)) (node (lf 4362543157) (lf 138546787123216) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 1135039055815114816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 9002902895471056437256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413499013) (lf 1080950779504255006) (lf 8781695123058330501190) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9298167905236374257692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 1130484879860072462) (lf 1826975) (lf 1826975)) (node (lf 9335178535360133824700) (lf 8781713105571002810380) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 9076536752677232869390) (lf 155659)) (node (lf 11879637157) (lf 819750794189783086) (lf 9076861061328427384936) (lf 11879637157)) (node (lf 8412634141899923931268) (lf 8855247890182446678046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 792714906532446228) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3506479) (lf 7305649325995941199894) (lf 13490004103)) (node (lf 26941189349415) (lf 139648916504640) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468941) (lf 9372026947921477763116) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638241481) (lf 138001058037816) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 3490145) (lf 8781478931584518651940) (lf 14161191059)) (node (lf 101716973740181) (lf 819741997224149008) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079633) (lf 9298239976024551850036) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 6789068426640514777096) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478164998020038606868) (lf 138546787147792) (lf 9003056039848619868208) (lf 10478164998020038606868)) (node (lf 1564843) (lf 1144046255204073488) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 9372026965513663807564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 7674485122781442850828) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1107963581578280974) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 98966985769012) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 9298059819944828796958) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 137998776336406) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 3391803) (lf 8781442895090918227990) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 1008918473160097859) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 963865983540789294) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 1130538759554515012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147925125) (lf 3342703) (lf 9076734923155465437220) (lf 12147925125)) (node (lf 31339772796967) (lf 1144008871808172048) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482309) (lf 8855355989767643299894) (lf 16443482309) (lf 16443482309)) (node (lf 7584161873) (lf 7305658325498614562824) (lf 7584161873) (lf 7584161873))) (node (node (lf 14966579351) (lf 963856087936163868) (lf 1107986671322464312) (lf 14966579351)) (node (lf 8389107765) (lf 7895990175650529263644) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130500272620437512) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 738667310608580620) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 738671708655091732) (lf 10000375941)) (node (lf 15772000427) (lf 900819985864613942) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 7895990184446622285868) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 936838892849070116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 3162439) (lf 1044917583902081046) (lf 25840603766799)) (node (lf 62126769446959) (lf 1144031964036055126) (lf 62126769446959) (lf 62126769446959)) (node (lf 13624729743) (lf 8855446057362144362542) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 1130537660848177232) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191810515078) (lf 3539325) (lf 1071947978161979430) (lf 963857191810515078)) (node (lf 105015642742935) (lf 1144013269854748688) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 963882476215304256) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587504) (lf 7305793433487435923464) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1466531) (lf 107212987432990) (lf 8707908145663846449220) (lf 1466531)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 1107970729612066824) (lf 6510338079) (lf 6510338079)) (node (lf 2072827) (lf 7305793435686459179020) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 891794095985967124) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 109955995164736) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747652) (lf 1135001672419377196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854093) (lf 3244369) (lf 9002758795676143108132) (lf 26939175854093)) (node (lf 12282405043) (lf 1144046259834699888) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1144013269854847028) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182190) (lf 1130538762238869612) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1261056275651919880) (lf 98960543219728) (lf 8560172052492199690288) (lf 1261056275651919880)) (node (lf 1515703) (lf 1008916274136809488) (lf 1515703) (lf 1515703)) (node (lf 53332287348809) (lf 9371864833728054919240) (lf 53332287348809) (lf 53332287348809)) (node (lf 1675407238955417700) (lf 8707800026287440527368) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 30239724199943) (lf 1144001175226966046) (lf 1044949469739286608) (lf 30239724199943)) (node (lf 680003) (lf 6420241643651337650206) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 1130494775464869902) (lf 6510288977) (lf 6510288977)) (node (lf 140204310388927) (lf 6051207674188580175886) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 828740402667782158) (lf 1204357)) (node (lf 12416589991) (lf 900827139535339566) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504451858498) (lf 8855256897381701435422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130531059751780372) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3375413) (lf 8781388851895389683734) (lf 1006739467)) (node (lf 34637904994319) (lf 918844288233209928) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 8264952088618760306734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908937) (lf 1130537659237564472) (lf 1908937) (lf 1908937))) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 882795692824231972) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 963857187447488528) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 918834384642506806) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 6051207670890045292552) (lf 7584211053) (lf 7584211053))) (node (node (lf 14832345237) (lf 774704902311346204) (lf 9076861030542101807152) (lf 14832345237)) (node (lf 2056371) (lf 7895918118056491204636) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 9371954913417183887446) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390070) (lf 6493920523659648335884) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483101701) (lf 3211535) (lf 9076861011850404134926) (lf 2483101701)) (node (lf 828759099600830600) (lf 918833285130903604) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852103) (lf 9298077834343338311710) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3408193) (lf 7674674279463350894614) (lf 112710479093899)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1144009971319963694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 1044943975603830854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838659603) (lf 3277173) (lf 1107975676206186532) (lf 5838659603)) (node (lf 65424633258023) (lf 900815587817930768) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184259268) (lf 8855446061760190873654) (lf 134155184259268) (lf 134155184259268)) (node (lf 111225344864161882050265136) (lf 7305703361494888349704) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1294492) (lf 1080949679992627228) (lf 8560181070686570725444) (lf 1294492)) (node (lf 12685058221) (lf 7896017197248293535772) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 891797947497889800) (lf 15101305037) (lf 15101305037)) (node (lf 16577896681) (lf 9002749775282748817420) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 6789194534027151147028) (lf 13221666949)) (node (lf 1417261) (lf 1008906383028650038) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 7527082324569524437036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 1044925281758674980) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879765196810) (lf 3293511) (lf 1107967979624792086) (lf 9961448981879765196810)) (node (lf 62125695672337) (lf 1080987068958376032) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040648847) (lf 9372026949020989390894) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167116) (lf 138004547862616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7231952435987167510576) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 963870381587218448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1144026463994478656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085497268139327664) (lf 8707745983091911983112) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10773348927599370608674) (lf 918821190502998046) (lf 936857580050448454) (lf 10773348927599370608674)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 828739301008433164) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 891789697939456012) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 1044916484390453268) (lf 13355786375)) (node (lf 97318390243469) (lf 117658683621440) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 8855337969871575646252) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781927) (lf 936845489918836784) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 3490135) (lf 7674638258362913259556) (lf 44533509398543)) (node (lf 16308953267) (lf 774704900767711248) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 9371846808334429126708) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 5460866824533992112136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 237595) (lf 4496818192) (lf 8707755012281399296048) (lf 237595)) (node (lf 516147) (lf 963882476215304208) (lf 516147) (lf 516147)) (node (lf 1549291054346977352) (lf 9298167929425630068808) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2007283) (lf 1071931485487562760) (lf 2007283) (lf 2007283))) (node (node (lf 10847144907794593103878) (lf 900827139401121836) (lf 9076843033735778336848) (lf 10847144907794593103878)) (node (lf 1728707) (lf 8855211861385427648542) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 1130512367651176462) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555359906676926) (lf 7305586271203111387150) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8560172033800502018062) (lf 1204359)) (node (lf 15637880999) (lf 1008913530592428078) (lf 15637880999) (lf 15637880999)) (node (lf 12027736550504384708614) (lf 918821190502973470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 738675561106538518) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 747680007421476886) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 1080973869248479299) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 7379517380278345973806) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1130517868833275972) (lf 15906726091) (lf 15906726091))) (node (node (lf 3557007381) (lf 3228009) (lf 891802892078989348) (lf 3557007381)) (node (lf 134702859460757) (lf 810742494416699408) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990867) (lf 1135007169977516086) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 7305586267904576503816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414155484147122316) (lf 819740898585133084) (lf 9076680890955053170744) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 774704902110019612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 9298240000213807661152) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 6789077436038792790028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3440913) (lf 675621313871790100) (lf 4630618117)) (node (lf 1044936280432230536) (lf 1080962877555081268) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 48933166964745) (lf 8855446048566051340318) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 792723697592205339) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3522881) (lf 9076626829067826954262) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 1008923970718318659) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415751) (lf 9298059828740921819182) (lf 14027415751) (lf 14027415751)) (node (lf 139104127639725) (lf 1130537660177088582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 3309943) (lf 9076861023945032040484) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 1135002771930857488) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269451923604) (lf 9372026953419035902006) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507192074449) (lf 8707655911099364409352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1835166) (lf 1144000075715338268) (lf 936856480538820676) (lf 1835166)) (node (lf 16980091053) (lf 8855256896282189807644) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 74772696489992) (lf 2072797) (lf 2072797)) (node (lf 16510779624) (lf 7305703363693911605260) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 8707655917696434176020) (lf 1543577607)) (node (lf 26941055082509) (lf 1080963973643788342) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 7527091331768779194412) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130511269750145062) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 3375437) (lf 9076861016248450646038) (lf 10671480971)) (node (lf 11879702701) (lf 1144037461594194016) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074081079438) (lf 8855256909476329340980) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298226494919463764140) (lf 138005219033176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825393673) (lf 89620666875920) (lf 8560118009296671146032) (lf 3825393673)) (node (lf 1515577) (lf 112155286831120) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1144031961552699456) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 891787498916200456) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 1008895937332641822) (lf 1062958370959065158) (lf 11611185285)) (node (lf 12819226783) (lf 9371864809538799108124) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 1130533258238197772) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 1062926485121859596) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 8707908119275567382548) (lf 11208417415)) (node (lf 130303739076749) (lf 123151745310784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 8855355984270085161004) (lf 1925323) (lf 1925323)) (node (lf 1621357445551800420) (lf 1062946276330831899) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 44533509398537) (lf 3391835) (lf 8781442902787499622436) (lf 44533509398537)) (node (lf 64324987412517) (lf 900805692213133328) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 9371864822732938641460) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140203907735727) (lf 630578720528236552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286299) (lf 112155286855696) (lf 9076734929752535203888) (lf 1286299)) (node (lf 1007667) (lf 1008923970718318608) (lf 1007667) (lf 1007667)) (node (lf 1007709) (lf 9372081006510169096264) (lf 1007709) (lf 1007709)) (node (lf 2072821) (lf 8781695088973470040072) (lf 2072821) (lf 2072821))) (node (node (lf 11745419399) (lf 1008913530458210348) (lf 1099005860212703320) (lf 11745419399)) (node (lf 11953832472922519257092) (lf 783713200876404766) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827427) (lf 1130533258372415502) (lf 827427) (lf 827427)) (node (lf 8523849793) (lf 6789140487533087719438) (lf 8523849793) (lf 8523849793)))))))
set_option maxRecDepth 524288 in
private def p34775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393c046816102ce00c401c933f2122413488a845d0c7e103c215851d0a62128c2af85a4a70705ac8925381908621829bfc253073d4df601c9350a6f70714331833903f14dce9b99126a6f3071433281f8a6ef06ac8025375852607da9b9d36926d643a43dd9371a23a19940e2912500c644bc9b388d7119e24144a2887f104a07e4046832d0672059c01c9091209a4454085927702a606bc2958562a6df235c9af81f6a6db22cc46c92e2a6d7087c9b4d12502d644229b3c3eb0cc2151420e5341a68222029b2c27b04e60e7a9b1c19303814d8601c83e925024c6a462c947118a100a9afc90510fd4d7698088c2a6b709f425880c2a6b3189c34153578d064d569708009a596246a003c07f21d2020488e866500f240140018001000e0024149932d03ee068444088b311b210742a1854502a20d248975353852a07da9a8c3e90c6a100a9a7c82d0ad722cc46c92e088330fac20c45698ad216642b5534d8e4a19fa9a5c51d0acd4d263ad86490c454d1e26b912aa68b013c0c992f0a6870ce419553419166249433f533f806e00cc7d6533d8cc2153c20e533b809e009404d92eb073d4ce60d7930aa66f2414415435b8cea01dc215435986b20e341ad5335808e4bea999c065012e0042960c1c325810cae0e2832aa663054c00b8092a65f071419981f925ae1a12996c1c5052607dc068932b90f64ca649d8838a64f005c009814ca64b004c0a7432b8cb201ac0fc412f83c604bc194c32b070a0ca2991c5df0842158a990c5e50dfa1fc2933c3e124cd05561d483a3074a316a0a8c155003e054298fc7a525494c7623c84dc8dc3042c09846dd8dc2182c36e47f787160e0c3fb494d929a221e4998886a637195c3415319848a0a9a98bc64d03d54c561a8834904714c4e29585a4a6231a74388530f813202fa106c3db07be0832986c3d906a54c2e085814ea61318243058710908b211424a88c111d14c1e4598924a60b0c4c09853038c8a4922980c945119e4b820ecc1c3007a09940ec52ff825a0c9a97ec09901d54bee04c80c2a5f3042c04c802ea5ef072c97ac6770419255e19e89571147250c45152f3824a4a4a978c09901814bbe28f8766a5db251c49a52eb861e04c2974c1cd049a00ba969c06325a54b9e19981f8a5cb008431152e38cca4b861f5841aa5bf0fac037841ca5bb21c449bc92d126d4b6e0e586730c4521b6046886d128e209a44ac93b11294b6634081f725af22fc48d4891928a224296ad2cb11d54b4e1f5841b25a30234467894510494b3e31187d30ec21692200c3e908014b361f58416a597251446752c983860762963c07301254b0e3e992c2a58b0fa4315844508014b0e3ae85a4a5830c04316804103b54afe31584490d054af63c587e2819317a41f187f6818b031400a80c8a57713c408152b98b7a101c25a52b78fa217843d987f48ef705e41e78139034d15f634985130ead126e3bd8622892b12542be849aa56b174c0bc813b034a4ace2aa881b9036218a6d0cda11aca35843fd8d629b434acc6d087ff1b3d4ace40188091b451f962e187e4a56311fc3ea85e50e061fdc1c786a6801f1f3c3f187e50eb6190c3114005801e001424580b0902700444098810a55f1f443cd87f50b321d9a425c94310954ab61f087f8a5571c7c954c6530d094a9e31681d8a54b0f743f9452f8a5214bc2d252a38ca61c6c34252a18f3217f4341529f8356053c08984cf09aa1694941c1bf0b7606da006c00d00024a0a94ec2f7073d4a6e3c387c4a53306ac0758025029d4a5e4a2891aa52b042c0a947f98fa21fe2949c3f10392016401752918a3a1692947c5bd0b494a36944868292532514494528b897e13142ad85a49c03380c70085a4a51321d448e52878c9a016420748cb920a232a942c1ab029a00940754875928e21b240cc81910e9027e0c2809ea50718ac3419281a49a100a93ec92d11f549c6264927c90bf49c442f527f8fa21fda93ec4c7057d49ee3e8820d0ce619dc3fc52798396083293bc10b029949d612582df057d49ce07482bea4e3254c483526f82560494017526d81d249ae12582bea4d316f429c52678fa2179438787f6a4cb072c33c820ca4c706d461a52618d5209a2419c93b1065249e49d8926a4bf497c6cf86cd1911497e36486d5190d49763e787e4a4b7251c46248f192a623c247bc843121122164a5888491eb244447b481b903623d292cc8f71222229a92bc8cb120a21ca92ac69708ed494e44d894310ad1fce3e887f2a4a30034000862b0802493e341924d918a251c48e524b85b20b3c59b52498d3a1b62923c24b0575491629685a492630f5c609481d903a24c2921c373067949060e681cf073d48fe1258286964b2c945b882d318ed208e411889f0679489e1e29226a47b2074420810290ab22dc421c94b10a9207e40f8842a47707741db82809133252c44c523987ea0fdc2d2523785de48ca91ac3a9074e2f52919c24b076e0e7a918c1770b66063a592c2d505b22c92917c51b0b4948b641188f10aa948ae1db81dd051148a61e383c5193d489e175833ca44b21ac45fc94510ed208641088be911b24cc446488b92a6222a911c10b005d488628e853a9293252c4a4521f916a48764a9885e90cf2444433495192a6254290dc3b70505216e40f885aa433040c90bc855129620f290ac47f09b5) (ReplayFast.packedGroup 6 0xfa431588c4a7d30fa420153e78e361a029f2c1c503f14e9e0e28659274d4f8e068821721ed4dbe0e29311053e4dba9f0c657269d4cfe7d6933f27a703b404652f580fe072c1a892f4a54320b445988d9000e250632b92e0863719640e281f9110222cc4928941254103469c18f27224a4f4c2a1831b223a0fcc0038455058a19f47288e4f0476072c0418161212215841a3912f24ca19541468167209a042c93b81a1035a06ac802805d01e603440468031267e00bc0c9933b062a1b82068c007105a20944598945124a20d495f80d1222a025402b802ea72f17ec340431b800e11541f5865700c6107446b88cf120a25140b5816102ce248c41291092122413408593bf225a0c6c9cb80f91f5a013c9efc19302614f7695f8683222a4f6e31493d98a6a44b29ebc0e1005d4f4e0038f27224a0b1433e938327a608ea9eac5b50bed4f4e9e78161212201fc1a39294a7a3151c20e5353838a4d4a9e4c65926e94f163988684a78703e404653bf8c524c6a9dec65726a9106e48d8945119e106a9c2c69f0b494c1e41693070d014ab6983882ca24f1c3c95643398e521a02003d127278a4efc89391251c9e3944003842d277a0fcc33583392122020422591150856156c2ef938486734f1489387bd225a1eec89787592792198c89281c500d6152419c8799127a24b443e81f8a70b18fc9e1455d8aba4e1248cc8810c0e22cc48c53c3a7864f3e0b3904ca79b13542d253cb87e602042b0842aa79343a49e2821f224d4f169c193c5209a01249de8007085a4e0c9e3c07701254f16892816922114f0e02b840f0a62138a9ded127223a0fac9e1805b278e3c9c0398075212243a433293c522121eec3de9125225e44b42a3833927794f169e38f27278a44929dec7590f324ef449e53c7a23a001c21f9124a78b4f0c039816321214f0e88e8007224a10b421f8f2708624f06456911489c711e42d244df89be166c27153bf846a3c9a9dec92d11aa107a9dac945106924ae49d892a9123224416d53738dd224be44088b3125d24fe0d5814e90730a4c0fb887b127620e49b980d5012e24fa9b9c0ef127f1d1c7d648ad809a024a2a0c953115a0e02003c541000e020403b8935a1221d0649a8f26800f150402d9127223a1d04003807300ea424487486650f761ef4892912f225a151c9b3875906724dca003d1270a821d0488e8f27276a43a433287bb0f7a4494897912d273215143ac88d7120a24fc3cc83392122001c11890f6800f01e4802805b01e64dd443b8945104a02340039124a6eb07149ba53bb827a10729dcd283037e4ede2ec85f6a76b3c9c03f893521211d06884938300e61d029c1d10927063c9a9d9c1b502a14ec631d869d0e721b6a9d7c33126f14ea68848741a75242422a0c7411e4e449c11a8697275d14f629e85930a814ebe88493ada24a05a482693ab8092024a9b5c06f26d54da6037936925cd4ea60b19124a6671eac2b448118cca01bc0e283eb012e0a4c9998817102a20444598905128e236443f8837083a07ec0a080d0a73f167c2cd8562a73b4c341ec8395057122464488876a2530e1c15c4747808e024a3a0d1271ca2393c3a38741273e0fcc335938322121ef4892912d02ce18d4894904d222a3eb422e80ed085614c429590050bbe133c2d251298c5e18d4894939d222917fe2ff85f9274f0cc40fc539f8e8217f42fc911d00c64e0c88487bb224a44bc0b3816126ce1514826909111ae042c482893f0f320cb493b81530bc606ac26e859f0ac54e561f8805327294dce46b93730f310c3e18a830f073d4dae9b3935f25cd4a7e23c84e08e833944727936b273e4e0c88487bb0f7a4494897912d0eb21d0488e816702c2413484889151f5a03b480281ab253e06fc941855f0bed24560c981b7038216d40d785f68e830fac9b385450cc2234446b8947120a245443f893f0f2a1fa43f5912b0cce086c3a090e9038a07dc303828d0d321c429cfc061043643a2973c1c525cd4dae87b80f3200a394434a869726d61eec10f912f21d201849cf93a6a6d7021c9b58236a74f447426b84d522561fc439087eb1af94e960c980c0a7470c541cf53a1832606da99ec3eb06724cf49bc935fa6be235a9cfc1c50cc24e7c46b890510fe4de40fb832d06720a349429090a73f1984970539d87e618ec029845d272b12c420753858ab216929b8c1ab02a14db62ef85a4a6d34db444053118cba4b823a3d12726221d1a2b5c56b11014c462ff85fd0bf24da48949395225e4dac8748061270644243de912526e244b41f9866b270a18d4416882b222a22cc482845d128221fc21581f70a860a343ca87e90fd644ac39c9310a7371e6c31153698c5e44b43de9368a733018c9b35397811a05ac0b0816700624cfc8849091209a064c18d86e0a72b1eec9b45393928e24543035373920a24fa139c04f0326026c13980be926b05848924747a24e394449a93730cd644949c191090f7644bc10f90e9038a018433193851056241443f81f903ee05840b3832d051a42448269277035a06bc0d587f5200a0a4c14f90f722561d1c9885391838a0184973c66325cd4e3e34e86daa71b0fa401c8402a717150c9c4c32d02a54e1e33292d2926b449c8949373224a4dac8748061270644249c28827128e24d43dd87bd225e44b43ac87d90edd4e1633583f31ca2)) (q (ReplayFast.packedGroup 6 0x393a4a9c65d26dd252e03c9284928f01e494c4945839649ea068c3f101a1250e03f9382927b10f49df493b80c24dd22ffc06b0bfd24ce1f89348925b01bc99e491780de4eba488c10d25d5243e0869304920b070c95349038f9e4af20c7c177031d068e0bc81a2835305e40d447db8f961f6a0ebc1c303ad076e0e181da832305dc0c8418b82ee062a0c6c17703190ff61f483fc87ff0fa41ff440587d21012480c361244d069e0bc81a6834b05e40d241fb838a07ea0f9c1c503e510761f5841c83ef07140fb41f5838a07d23f6c7cd0fd9107e1f5841e918311249e748a9918222a2434c8c110d12176460885c90a3230442848e79222243a459c91111cd213e488884e902f22cc40b482d916620b240ac9051029235e48288d691cb24cc47248dd92662372420c9331081236e4a188da9137250c44d48af929622ba407c94b101d23864a588e09163254c458489f92a6227a47fc92d127923be49d88ee9063251c4184011928a0042303c9170c0d163e481858e91fb24042c748b191fa163a457c8ff0b1d0e064588380901f22bc1c04011901e004240ac8150021205e40b8010a12301a4988504d80de4de21adc3f306b5401621f9398841b072c1064fad83924c5a462c7d325dd076631981d891571f44990487780de4b8a3fbc5db0fed1f963e787e4822f060c08b47678fa61d9a12ac1cd04a91fc63e887f08feb1f443fa419f82fe067a0f5c1c903d51a9e3ea86a68fc71f3c3f147e18f9e1f823efc7cf0fbd10ae1f9842a85f7073c17d41b3830206ca3f3c7cf0fcd103e1f8840e9073179489344178cea4f2a1b4c3dd256d03263e880c88637020c932428b87e24a1a0fcc65912690346254840e800f0da421681f9223a0fac00386570516150c20b88d7120a248c18d806f21d2034410c93c521ed0a2e0fc911d063601bc8748069200a0344145807303564a640fe815086d30da42ef91250a86034414581f9223a0c6c034900500de43a410c90f7000e195c1f5843d082e235c4828923255644ac15b92f5106b14742b14369851607e488e831b00de43a40688073266207f4068828b03f2447418d8069200a01cc94c41f981a20a2c03983f303f208748848839224a05a4826810b039601240178095000e117c88a862b085a10849c18153261644bc19681a1035619548028683123624844a2892d106a22ac43b836926cd21de00380d1051607e410e9109107244940b4904d00e610849c1912f0caa10b422f800d22290da606880490516036c06980ef059a3eb41b4819305fa1b8241cc0d1051608748848073275907e600380d12122117c88a9125085a43a432c828b118a4afc826891b0216251443b80070cb20714068828b00e6108441c814f03f206ac0339004a1230a2c892800721d219640688073012601340249115209a24d622488c4924b19640e2893503f120e6068845f222a44942168421000e196419680d1051601cc0a9810b118a4132145c83927510a161428387051522064028d109073034410e909121d24ea4892815d209a001c068806b063608bc87b91250cb207149a39005052607dc44088b3124a20e4068800708be4afc88a5347863603440248077000e196411790f7012610b422f91150c5639449a34839800e0344035831b00ee19640e28838a79f010c20153c1832604c401280bea777195449a9342a5431a7436b441b834206fa18dc0d1224a0c6c20d904d02d208bc884441b800e106c314862b254144b60d6814c883744b4848810b01a201cc003911d224a10f420d92978cae4f3c94b931a8637001c88e9125087a195c87b93bb224a106c00390f7225a424488e843d038a195c1f5831aa777251448d93c4a25b001c88e9125087a106c0b188cf267a4424314912f0f7244b29cac6452729233e0e2865707d64c6c48d894510ee233c9dd81f8a46f0f6491b441b800e447406890e900ea106c216843327814e0e0859382883743a40689367000e447432b83eb0e62106c34253db916622029ecc3df037d4f3e0e283eb10ee233c0fc938b08394e0e1a88152a6ef01249635367843243da99fc47909714b66398867ea5030134793c071012539460e282950e3e4b622b5c6570ad50c6e43b88cf03f207dc20e832d0526150c18d48c58086231495f4e4fa5ce24d696b868291f74d54340482b80121a023a0c5e708f2136a068cf27000e034422a912486374ddc0a840d19e4e39448748061000e394487486591c9e03442a191251e4e4fc4826874121221584040912f06360cb493b9281222a24d44908923125a241447d882b0356401499f8193038217ac2bb5281800e0fa4315803925024afa728d3e32705100e1f4862b0805393e0688543224a3c9c003911d07d6195c031841d11ae241449193bf02ce44b482692bf0a6a445249ac00727b61a0a068d12501a243dc7938007270624d4727912f0caa39449b38081042e4a54874832d038a01840fc8881116624949ee53679ca2001c727912f0caa4494793911d00c64d9c46b890512464afc9df92a1a7b24452728cf27279e4492727c9352706034487b8f271ca2393c1a493f1209a042c94a8151003a004c02d808100f206b488e900525424cfc0c992eb27e74d9405f53f1a24a059c79353ef90aa0f9a9e8c3eb27a14fb623f86d6a62714c498953eb838a0a7c0fb48c5923a) (ReplayFast.packedGroup 6 0x3dca0d526580d24adca0190f0a22308d49fa939ca01b08cc2fd4c29917e4fe22fdcc29025e3fec72b900922223ff42fd8006a0174f949af841c8bf73fbc39985fb20061964806887701fa4b2c7c4891b26f21a048008627272a402a2fdc0770bf5403e45f93e4a01b506c7f745fb8cb201ac1ad9373201e40349a182951ca221ec2fd9264a22330a4804812f1cae001c7f78ffb2222400c1179347a8063ffa888c06b00ee0d6c9b9900f201a1c74884822f1ffd30a69e48e57025e001c61494070472444407b90fb21ea438432b8877125a4b2c881891b0f724404314872f0d014446a0d9406997314043408483281d30a69e48e57025e50a41178e57025e001ca0d942d008e024c00e941b00ca137c65c8c290bce06cc98e84dd07be0f8c06080c30d46064c1728711282a194433792e111b24f6c9a38917125a4442614cc29027a06dc0c9941526624d1e9a390e2a82b50548834cb9834204ec067942b197150b607893dd1f56500c7d3542b85be06fc94280c2a853001c8479095210e509e43b9425a596508e48d94218e5e1a1a99dd33b0e5e43eaa0ed0f90a92440a9e4c077085619449b98e57025e001c84b93c9045e50729e4c07726e610ac328909700ca0d6c1ac874701260134a0f80f127ba3ec47d48fb927923e9aa0fcb6d027a2d4aa0ec0770126011c4d2941b96da04f409d8b53162650662f383db0365505e0ad8163209d425e84a9087212e019c14f871d03ee21ec45f892b12364e5e9cb86e8a82b056c8255413809a4ff631f840ea6cf1c0426f534782b6410a996d32d01b14cf632c866522414af609d8b56a50f0a4c95e522781ee4cf272bc007244e395c9a3900727ea10dc801522780ea44bc11092269caf001c72b9287046a489a72bc007025e4a1c913823327fa03dc72b806526ce504c21b90eb0cca245c99e887f11ae04ec20f541382c6447a943d287282301349e3539da20e423c873833121ea03dc1498b53273a2cdaa02c069280a421aa07c625081d503684a90892817195c3999409a5c200243435407a10e019c8479405a56e4222a01c331266150068829047221a24d488553ff85e2045a9fed0f9086e43d29fdc47909694d7632b8069007e4d7472953c98c56393a943d28700ee44ac9e49117088a44c29fcc91b0d0f1a1c2fc8684a7ef191499f53f580ee44aa9f8c5e903654f8e2ed85f6a6cf441c21b910a9caf424c21b908e9c97392c72685a496d7205443f4605891610020c4d3b501ad04be097822104664b1c039801702a60cb40a7818922560124023804d000e18149988ffb27ba2d145b585e7263918168018fab01e218120c4c073025e44ac9638047009a005c003814f0342395c03982330442062272bd003085e40020c4c189134b03dc0788fa48313395c21790f321ca199499e412fa58e011c0268031002e01cc003814f02a6068419689a526ce04bc80490031f12400432b8e531186496c45f891d209a4de47fd873304323ff2097d367000e01cc963804d008e005c0a781a102a60cb44d28049025e4cc49ee85e7224a4c740c453dd81ee03c47d282191f450626039832d134a4cc40348b6b168a08641a881890cae4b8446992cb2652246c06980971f4a3ea43999378968b3e8c24590e4825f00c48908fab2226412c07880970916394c46388330162047c5a2836b0f0e04ba9b3c00700e64b1c0268047002e053c0d08153065a26941ed80310856105c89793730bce1944270847926ce40247c4900d20021c7472993cba49a4de29b3c073065a26949b380f11f623e8c7da8fa900ce4f9438e936fa5ae4de29b3c073065a26945b5936706de44142458fa6a6cf0d7c1aa82ef168a0d9c5ae49a5a6de4f2c078809726ce2694890844522254d9e215912f0ca24d9c03393e5279f21ec99480d2a7973ec42228fa8a793113c2219118a78b4de431580432783247492d93e8a75f0cb494a53a983424ea29d6c10b267200bc24084e0a7530dbc0a8539980ce4f229c1c65903ed4de63158680a6e719c4215536fa01211148005367a1da111487253498cae1ccc97092d50a054d1e803844f20114cf6033829303ee4cac06c533b8e661c8c89d533190ee4cbe9af904ca65b4cac0f94e57a0063eac04b90e721ea0a4c033860501aa042c994815310f60cb40f94e5389164b1254cc7c90eb61f1a4d2c439085e446240bd2ed0ee50a5e03492b6838f4a6443b418987d604cc87d90091ca6395c89e8fb120a201a4330809700764b8446988d9265203540698291052e06840a78109102e071c54c854d034e218440783a10312067c4d253218c521a1a98bc645081d4c461a892f50e1e4c163da875b0f911cb6399872d22714bbe0b49050a5d7195c399868512364b2c97092cd00d2401c2a2900ea5c705a48224605a1ea400c873904b1f56071414980670076025c06a8837265221ec0f981f7065a18140a981091025493e245803f0c56493c96252bd81aa4cac0fb5227a44e447c21c9130a56f21dc33292a785264a6646c93db03ed4a1e943911f085e445a943c443086e444a892c59122494a162ec931ca4f71a6c9b9526592561ba2913c44f086e4482897c679085544ae335842aa24b165426e481181de204288ec18526754456033932ca213196499750f7809e4f02728c6591ca10ce63138338a1d319649e24e4f8cb2))) (q (q (ReplayFast.packedGroup 6 0x3eae0db9283033d3e8e24492c49f3b447c22f91169f2b16dc2fb41fb81b204e40fd4e578bd606e2726c5b90fbd392e0c381c09c9301ac9d34e2191823882723c3bd033d38f60b190949c43394c7ca4e1f8c564eea0fcd053126a446a002c12f0d2e0012084c1691fd500160978007000a04240fc4735a50617dc0df45ef8b6a14e20fcc42d201243b487d8297224244c414980f700ce07e484a87350bde140c47593b5117e036409c81f283f343b411c808f08be07e4331913d06924a5413dc7b90a7907e680490ed21f608e49d49226821300140978007021210b40fc8e1f00ca09ec870940b21cd07e6216845f03f23fec803900100d6196471041f983f243848758e3b81ee17ea0fcc0650cb207e487c90f31c4318ac95f8925124249f42f7813d0aed0426002812f0212001a487d3990e664dba084c42d0212243c70fcffb1ffa400c704c73318532d14343490f84f64384873873300d220ce32b940884f707e4a1390f48213023c216845f02123fbc7fd90072002196413d41098212438487590e501ee1ccc343891d123e496c4778e531182140c7d190430bd64d8a084c1f921f2042487941f9a7321ccc61441098cb2019c31592bf126a249448d832d117e4e648449295208900160028109045e44340b1913082130014117812f085a04247fd8fff00d619649d3833110fe235c492842d0c56400422f900727a2400a084c005025e001c08481f890574b8438e882a83f308bc871816321d504264878109045e44143158e491c8e19640328091085a1a0c48e891b24b622fc9658e5303ee21dc7d3829f220e443c41984cd09a607e2084c065085a0422487c22f085a117c4879427220d243e032810982124e9a002c12f000e00147f78ffb2012243c801842d284d2d1648d8915a59621da487c659011e10b422f9007200209ee49a8feb0216054c196800d22210016097842d000e001484a908704f6423c43b831fa596246c216942084f742548438659045e387c7108091085a117c849908d126a4afc81c891d24b6425c72984cd09a63e740fcc1f9063e16940ce827b121e1f2218fc52d0f9109ee0ce81310a6616f4192827b018907e6012810f0b4a06742de80c0800b08bc097808f012210b4002831f03f224540038e0921ce4394034865725c24b2c48d8b449c134cf403380071c76054c1968e0927c938ee0338007004a060c088810b1c124f941968151284e3934889904b0c56010c341891d035a496c9b284010906030a704c87f117e235c48d887722262d16397937883f30c7c002822f025e023c048842d03f2245672c8e55224243b4886913100d24dac43b8953267a4cc489e88d922760cb433793db02a605440fb80250222044c14691250bce4c742d280c30d460b949b283e30e2107e6216800703f2439c03488c98cae509497041f9a67a023c216800703f20cb4464815283f3019c0fc48c9812210b4003802503060444089935b11920cb40a894271c9a06b40d79365017e030c0cd84a31c952326033892527ca189c43f912311ae21da18fc005045e04bc0478091085a117c18f90e3221a4414033862b1066042c0a98837865a2492419d10d0cb2500218fc007063e44c40b4891520a10c7e4198e3b1c7a43ac87281690c56410c085930b032604c41398153035a0bf4177839f26ca0c7c06290ef09060ff4464925b126e24743b98603257d20ce03386591066445c3159111065a054c3418025021624745a2904f24b6010c96248338cb2019c0b48833222220dc95f483390664ebc8244b4589061224061827d226520de196891b02a6054445f802503060444085811303ee382414f90530bce13342d281ad03364fca419c65903f34f94084c8bf28450016117812f011e10b40038005106e2d144198e570212439c9ae90e4821307140fc810907d2444a72bcfab1f463ea443b862b118f4b2c48d931a8213025c033933d03f2444c01f8108906710b441b808f1066231a5a2d10721c607e47d348c7a23e43ac0fc8fae906f448487681f91f6120ce4198fab1f4601a49b5865710ee254c9988fb925963ed4196866f1236054c49e935900563edc7d9869d126520ce07885fa83f3019c04b80f110ee4cc4469832d265205440d080d2800b08bc097808f085a001c22f8e57000a042c985815303420cb45a281f901e249949ee41f983f243b47d88067012e00fc06988372652496c43d84010bf24f920fcc1f926be3e8a0fcce5324b62474a104005800a4dcc871910d03f2411a002c3e921d6413c7d79131038a019c01d80f1012e394c46188c7002220cc08d8004a6e705a48218f9520a219649274e57a20a445c0b4904902164c2c0a981a1065a395a9afc06722212d165a2848b24cb019c7d891118c56249272bd11921ca3ea4033865927ca03c404b93ce8213394c46188bf00224f9408493888bf71cbc2f792650a0504be003812f1cae17ec8888fef00ea44bc801806d044208648048ffd0cae1ccc343891b259610742a39006a22317ec1109110a56f4b542805111800e04bc72b85fb2222087410c92b721e2058c87c4127824e045a9a3c6290d05394e01f8e52a4cb23bc48f8686a22301d4897908f00d20864a06500d8e661a1a2fdd00d0bf64fd48018ffb025e3fbc72b8235268d40362fd8e57025e001c80682352222501493290e1256f) (ReplayFast.packedGroup 6 0x4248f5806d0a8e195c463841c8213072c216809900e2011c1f9845f1bd6474c7c486532422140c15b81089cab10b409a913f1caa47ac22f846523a6483c6f586591f1139560358135227e32e48cb86651caa245411a891b241e18b4728868124221cbc26591f89fd700447f48fb580e21d1a72cc547086e107209ac2291ca9004686f9207002240dc09a8e589f3b012c0494e5980e239625b6c04b050925f631c92c924ae4fa2408c44308623ed209ad207085a437c65c9197096e45540b191b1045208d489f920f007a097c3168659120a21ac43a8915123a47ac34084630e6647e2008d0df240e32e48cb809701de2db400881a1026a455425bc21d1ca904d665c9197222a199432c91eb08ca483a008cb6d085a32e48cb80ef012e437c0329207002247ac2b4854702c62c5c8d88135096e204410e9154896f00f4114913e8023028422f846508c6474c90791f9096e0fa401f848b1ca625f458a88c3026a00425b6ccb9232e03bc06580a121be481c7f58f9d21be2db40b1857323622c5c1b7813925792db65b6813b16253fae86f92071fd63ffc0b1941f06de46c27ffccb9232e3ffc7dc5001846a46c27ffc383071e0f7c143857316522d841638b3a9fd7437c9038f9d8ad201dc72cc093009205748414cb99972396225ec45f08c612f2710c659251932e665c8f9d210608cc1178225241e46c489f865925824a247104cb99fd647e465c903700ce3e7484192070466483c21e865923d608bc11291b1227e4b0443588bf03ee0a7c7f7c4c724213fae2168233241e10e422291eb2822474a7cecf9d240d3ea619889249f3b012465c90371f3a437c039810b1f5247ac0348093085a08cc10c8225241e455489f862d252d3ea60398cb90432024c8aa8233085a117c23184bd241d3e761178e5582c646c265cc233241e3fac8e98cb9088a10cc7da4cb99fd6474c112913f0466483c7d4822f236208648aa8e55197201248fc9083258221ac48a8f9c9fd708cc9078fa904324554940842d08be47ac5a28e209f6b3e748fc4fa98cb2396272ac071012608cc10c920f22aa395432c8fe91c42247448d925b122a394c8f5846323f139560238e5523f21cbc10c822522aa44fc32c8fa923a611147c44fa980e23ea47d8c42d01253ea6316865900e21a0448d891523d6117c0494e5580e2011c72a80929f3b13248f54f89808a18b4340891d24b621d420092c90906095c99a4e5589964844329842d08c647ac72a89151cb308648aa4e559236388271ec71b242138ee49a90829c4308946f6d13f0c5a1a0a6f5c46323f21c7426b92109973011c9278fe8897b47e48e99037097a465c31586590d06247492d8225121f44fc475c04527d112f632c890e896f12dc2ca84bc91931994037872d852a071a299c6cd0ea1149e32b843925c2234c96588ef123632e2281c2b7041b19cc93c41f983fa03a40a8412fa796394a084c02f01d60bd4048c3db06ad002e3da85270ec6045a002c007025e0014005820d0212400c0488fef200e0874396409188ca402410e845f2002401c6f68deb00ea10b410c80911ffa03f43998f890d0e247492d85031182120c7f5810b2672064c29981530dc203140fc834b076e0c92084c00b000a04bc21680070442087410c90091ffa195c399868712364b2c80385fb02123fba2fdc06d27a10426803842d02124baa281c62b07f908360058005025e001c10690030a0617ea396c1631ffd17ee7f7806d085a088410c900928163ff2281c00b000a088410e90070f8e04267ff894302110836005812f085a001c23290070bf64022005c0050442001410e9053001601a4003812f085a083407b88c921f50836829820d21f6002c208812f08de00142819131221a058c84a867307e2072c0038e3b0e5a23ac89e854517021f1437986491c4138ee898910d02c6425433983f10396191434e8e218c46443447587770f8923ae898894325dd140e281800a841b002c0979053041a001c097842d0bf5140e20884de841b01a4003842d208506260c983288017001410e9053025e10b4003800b2242447c71d90f481af094c311400b825e024400280750cf2117c829842d000e035c7ce8fb5221643e407b87330d0e247448d891f24b64ed44778e530a063ebc2f5800b051a08340c490930372064ca0b420da5ea44dc32a93c526c6413a005c41b0015035e00380d7041a03dc7d8453388f212049d2420d800e17ec71e4189841a3ee206bc3f30396001c06b80f7134a43ec8798e451c8218ac29984cd09a606248818655126a4afc822891d021607e40c992ed220204c43ac82fd0ee514ce9d690ff208a194c49a40d78cf20fcc00380d7099a134c0c485fb1cb2395488692ef0f8a07e62999244831319e498840d9a49a1a1a06bc1cb275a414400381f924f2054c0a8828d07be0afc01281a1035e092c27084790186062471088c3276a002e06c800b01ad0626879911b1f524aac04b8189123507e60fe8351209207e43298655228107e649a81f9208a1c7414c88eb167615c42815049a20a05a482450538432001271ece3d22194146977910ca0970d1c0a85047a56e4b82374c2990dd1410e87c940b226140e632b862b26ad3fee30986d69f73179c0d948eb8ca623ac4778929123e4e5a7dad11f08ca44c27d9c7870a6d3ec6844816321e1)) (q (ReplayFast.packedGroup 6 0x465c0c98277261d197622d80d08c0b064c0858317026104d60088f8700c64844059920f0ca604d402991d30c5623ec0598e3d241d0ade146938322a904d60088f8700c64844059920f0ca604d481b89532122455446b8923056e4b4c0799197041e37b215bc0b3241e00447c38039006a474c8418535240e24f49094135813200447c38063242202cc9078653026a00dc01c8035227e474c8418193274a4c3c24184a904ee47e48cb871d01fe411a09ac09900223e1c09a91d3056e47e425493a5240e059c84142b780223e1c03192110166483c32982b725a618b407f913f232e088c80191b0856f194c41541358166483c31580111f0e018c908865326aa4f9a059c0111f0e401c8cb860501fe47e407c8fe9016613248f582b72422197403181350e5a455209ac0111f0e410c8e984c923d60adc0318215227e04d4980886a826b18e40088f870072076c96482fd04ae43dc84188c70269410e31f846701a118160088f870c0a47ac82192110c0a47ac8039197209e23248aa504fa42218148f5865d00223e1c10a913f006e4b4a068c05301a1412624b88fd91ca23f2302c0111f0e18140308e3b22a918167f780b3099247e403e80111f0e3bbc776882f0c0a00dc01c8033227e474c7f4845d051644ac29884a303f520be00890491f0d18168039197242202cc26491f90e4601f41f980111f0e023441388251052496c45f889511de39648aa81cb0c0a3fa404c804f105e00bc08590de8c0b413c02a8057227e18148e9504f8a02120c24591d3201318fc4be482f8266484480391971cb245540e580b3099247e4391807d0cd60fcc04c804f105e49e4017821505ea087c0c9835707060e3c14185010906031a7f5c4cf2799396632f9352905f013c8039197242202cc26491f90e460a3416d825703264c3a059d007232e48440088f87206e37ac8d880b3117e402410f9154816737ac8d8905100223e1c803919701e60174412882f10d6023472c8fe9012e3fbc72c8fe9085a00447c38feb20a218fc02b822b081e44fc241825f01653966216905100223e1c72c9083009e08ac89f905323a6481c228863f209d414e72c90830c72076c96482fd04ae43da828c0111f0e00dc115913ea09f03448fc50098cbe24ea376c30320111bae37586010dd941262289206a08710fc9034deb802237ac7c350098c6e076a302c6390c0911ee23d86a6a00f00447c382311c110ade0088f87056e10d402991d2a00700447c3815f02ca437c841900183564e827ffc1ab21bd3fbe72c90829fd7474c22592069f6347e47c4c4c9206d39660088f8702ce481a72ac097053e035271dc0111f0e087c704d1b11bd705ac9034cb980223e1c0af815923620c5c841497d88ba103a15bc0111f0e10b421d8435056d243e2f581c0919b1ccc21c86809033019c40c48cb807a097c96448c780860c040ed487380d60cc49f24819812e03bc943455f80de1964315843326ad12f69ba92d7257d12de491868683f714749b64109919a20640ed4011a40e32e48cb810923d612f489f80110062013402391d31fd210c412f897c802300440398fb1240e004408491eb097a07ec907913f00e6157c31c84b68abf07ec907913f0abe21cc8e9810b008a420c9f488cd1032076c180900091832454435487380e621cc43c88d1044245540378665209a4e2c20e487380e6496c47584b7896e474a2afc073096f11ac04941fba27e195c21e862d03f612dc8d88683123a246c92d887525964b0484188eb23a6157c18188118a6a484a2afc1db00024b820fdccb9232e00c4026804723a63fa412f81fa896f18b40398093043a4554037843d0cae01cc25b929723a6042c71d44bd821247ac0089207045a483c25e821322a912f6025843d00e601bc25e90830216024c94b84b70c56474a25ec04b0cae10f4039893523a6024c25bccb9232e11a470491f8826b087c8d84109802201cc9038cb9232e0424018804d0096011c8e9913f1fd2097c09a81fb241e44ac2ad855f04be18e47778eed12fa4b24221881110de21cc8fc9037112a232c25f84c701de10142d2921109060a642da82db0e2614620fdc44912f904d6216897c821300449038109206e0fcc0398cb9232e04d48aa92c7085a117c232846323a6483c8fc862b0cb21ccc340812f123a3fa492d80991f12230489f90830392488a09ac0730126072c1f980731972465c216845f08ca118c8e9920f23f21ccc343891d24b62304729908325f23fa2084c0111972465c06592c7085a117c232846323a6483c8fc862b03f61ccc8aa8687123a496c109890e80cb1ccc38f8fef23f100460088fe9008e01948f580770212483c2328092821301948f58077021200447f48047026a455404981fb885a12f209ad0df096e481a032d0df021240dc03280111fd2481c2a3813503f64554110920f0426195c21e913f083a18b446341fb8a8e01940238cb9232e0a4c33281fb241e4a9c2a3841d1cb210c415bd1f923a618fc06841fb8cca10f494c841c826b437c2a3903700ca32e48cb842d026a483c32b841d11b24f6c0fd937522a907ee25b90de826b10b486f8547206e019465c919708da47e407b841911a6236499493db026a08848aa413580ca32e48cb82930cca07ea084c0111fd2437c9038135227e3fac2168e5522aa0874110920f0c5a) (q (ReplayFast.packedGroup 6 0x4fa41908635242517fe15b80111f0e40dc02e860523a600e4139808d104a22fc413925b1fde01948aa86e121be17fc9f44273a06e00447c380ed1fd23fbc079919704e6064c0278eef1dda06dc6f591b11222204437081ad274520460088f87240e058486f42b78c0a474c01880111f0e111c21a82b68c0b1814903475f8a82220c13646058ebe3fa481b80111f0e2044907904323f203d4417860490231d7c7f48fef00ca45540088f87206e1154408860501e603d48cb91f9032612a4062825704ee44fc01b8e2112091816415875f1fd23fbc02b80111f0e40dc02e808d02c205ac01b90df2362181489f481190223fba415c0111f0e4cdc49188eb241e115441548eb904a4b2c3af8fe91fde015c032915500623bbc776863f208647e4417887723d625f425184d326251d7e7f7806522aa40dc0088f870ebe483c32c8535242618a49038455055a4ab4341482b80ca455432c8fef10531a0c408c62910211d7e81b80111f0e03b4019806522aa481c3af91eb0cca10fc969475f8c7e3fbc02b897d08f23fbc31f80570a6225f401880a1098e12e2342d2590aa9140643b91ea80cb019471d920e896f18e447541f98ebe0bea052c5e50fe9019601884b723d6131c25b91eb03f200447c3903700ba02948cb80f300ca474c01c808d266e248c80691f889ab23cc2a84065896e47ac0088f87206e02948cb80f300ba07e40088f8709aa023499b892300ca1a1a26ac1f900223e1c01b8033227e3fa4326865d23f21ccc26a44b7a40e00447c384410cae40dc02e80a5232e03cc9a784b689ab481c18a84b780223e1c046803702d6140489f41f9806200440fc8f86894b18b44654315a66e12da059c6a504a90296052821b241d0296018903700223e1c05280b308a6110415bd1f9098e47aa059c031055e19cc0088f8700ba3bbc77682ad1fd2083c89f8037011a03d48fc87431056437c03f9279069e0d2c9b282e6814b00c40088f87206e017405291eb016607e622984c723f104d63898686816700447c3903700ba029405991ea82130f743fa40b38062131c8fc933712465082052c825259600447c38441128100c6059920f2422042409a913f0c5a194c9f380a521be04240188fe900223e1c4919337055a40dc03c81f900c212948aa41f980223e1c0188fe90212248c99b82ad206e246c90880b3241e04d489f862d03f20adc8fc42ad806601749e94135a40e0c5441292cb021202cc907921109aa1a1438e91f9026a0ab481b909123d51a1618a93371246042490880b32552483a09ac315104a4b2c059920f24221c7409a91f889ab0c5499b8923021202cc907921100223e1c03191eb0d0e1c7415691f8862b029486f80111f0e0c5402d806100ba455481b84a5a40e06ac0088f8702ce05ac84191b1068e49da18ac10900223e1c0188fe9006602cc9079211011a03ec07691f9206e0adc48d92a2814b04240088f8700623fa4019805f014a44fc18a808d02be03e4414431582124844059920f0ca64cdc491831523f21c743424315904a4b2c052913f02124844059920f0ca6481c2fd91eb055b0c548e9845b05590c5699b8923242202cc9078653257d0ab6059920f24224cdc49181090ca60a2c252849d0d0602cc9078eef1dda18a4909852905590ade965813582124844059920f0ca6132497091ea814b02cc9079211021218b432980111f0e00c47f4805f03f247e409a91eb27ce0fac0e1805f0066247448d892310ea4b2c99b8905083a023409b80a5102507e6019865301f61c74983808c826b00447c380311fd207e4059920f0c5a00447c3805f021200c47f480332422194c09a808c855b13142d241098166483c00881091f0d07e60768f88806302cc90780111f0e00c4084c455240d00c6059920f09aa44fc31692110ca604240188135a66e248c9f3410980223e1c02d805f00c2017404490df22aa40dc09a91eb0166483c90881ab25fa0ab426491970ea21c7c5b8842103f100c6018813523d600447c3808d0212465c07980ff1f610426059920f09aa44fc3168031026a47ac908865300223e1c08491f90e3a03d43409037123a246c03e8875117e24140ed825705fa43dc84181650e5a46c497e8217056d0426059920f09aa44fc3168031026a47ac90886531056437c18a865d23a60424841871b2789042602781930dc20bf408493e8905700447c38161240d0c5630883f300223e1c7778081240e059c0b590832362013c0c9810b026200bc0db8315035a4472414d1b10446465a396c0111f0e05647ff44d589aa3fba280c211236113560088f8700a204d48f583f30392135481b807d013200bc08590df00be00c4396808d105223bc087813523d602cc90792111dde3bb42648feb23f2067438e850109064bc2396c0510e5a13248fc44d580a200c441584d5232d20ae0088f8700ba4844059920f0ca61c7c14c80f3011a20a499b889512460b6c9bc868104ae474c3148fad0642484a26aceef1dda09dc0c9827321ee0c741888cb9073e437c0d681b681ab0a7c9c14031826a47ac059920f242200447c38eef1dda00040188003006e00e401a913f23a6420c326865d23f21cb426a90371056083c8aa829f01aa4cac9c1482ba42202cc907865300223e1c8cb928722aa084470444d5899e1354989472d80223e1c07a80ff206e) (ReplayFast.packedGroup 6 0x188a9cbc5eb037d4e3e284933ea71702a40c852fda5fa01f426d538987c21bfc3f953838f424e6a9b9c3e30bd203243fa86f727354dbe191812325d1492e925936716ba0b446a45367859e0b345b8524b997a492c655536187c64fc29afc37d078a0f9c19782a080a3014413f81ea895f128425785a4a50f190c94343778c564d821a0c03927810cfe1a08377067d1b9e34d86e6a6bb04340fc535b80c24e0a9abc0310bbe1194a0985bd0a3a138a9aac5bd08f207ea9a9c07325294d3e18381daa693101c23b533d894e1b5a99cc07902ad071e03781c692a701bc4a95311808a18e496452e580464b92932c46724c9071e33281c6918f18e4463530f862a0232200c62b08014c2e22d9264a60f116c980c4a705151ece3d9835ca5f310b404652f1963e02b45a34185830606140e58083005d21b643692c8a5df0184046412f888a04ba976c5d503514bae3138680a5a722dc1f34893910e22ea252c43926910b6e252889305b5224614a88911cb14b463d18562a58b0f9453852578c8a01342349256a57b0fcc26d52bb89ae0aea95bc17f030206ea58ec7750fc50b2e58e92a916460b2c5b252a9858e0b3c5954b1d963a2cf416a8b34a54f0db41934e9b9d3610fc21a8ea09d373a6c2258eb2a533018c9689004a1ef191487b4e5180de3942946c0570dc143de25390f6a513018c20e52878d3a4b6a932c64524ad496632a8682a4af129c207524f8c261b7a922c7150cfd489e02680490a71488e3ff8c8e912721d4449521382fe48460c081b6a41f10b498041a582760692903c5bf23f30eec48151eb815a06428e9c6b90d8a188a8d8c3f707e615928cbc6450c8614da8aac5e30f56052c2b351418782171c876925d0eea445289fc50d084203a49b3513d914622e2351c7d50d46169289dc1cd03960ae2891c5ad122144760a28149005d446e12882bea22b1b0c35b8622a227172c2e68d5e89771b2425d510f8b5a4412886c0bb033d09be2cf859b0acd09ae137837504d5441e284929ea20b0ec40538190a1ef1cec9c750ef8b821dfc876c3c10fc53fbe2e38feea1d70e94163909ca1cf192c0f542c18f4617843fa42bd85820e3c15e50e58f4622aa871c7a31071437e03e842aa13b0914136508f8dfe423a84bc64103d542562ed908f87c249fa846c525022d421e175833aa107120404f5053868e01fc93b50518ec6140a827c541110609a2823c88f054d40de3d287f4a017203c450833a911f219c447500783fa0aea801c245059609b27ffc6b30b5e1f6a7f7c3c124b93fa6321938e840f081c9864fb1902a181a35dc6c70d76188a7c4c69d0c861b5a71ec3bf1c793e1e17783269e5f1dfc7774f1984060d4a777c3bf0b721f8a776c8a310c538f62dc897c9c7719242074e2185ea382629081169bdb07741924deb8a3a159265cc07b005d1406306850092fb1b2c92e4911823e063a47ec395050523ae1c78282919f160c24b482f91fa1242415c49311ca2162414c8431091204632282810c0b093c36b45f980ae4c5a280c6190dad13660fe82b880db02ac06782c903524aec032c84110c9017e02f806500de01b478c406580be3cbc0358f1e80bf017c03080632139017631c88ca806311949fa401180ba00c40088f871dde3bb426c84d100ca00e401a91d32626420a032c0650062017426b91eb00223e1c26591f90876140430240658062017426b91eb00223e1c26591f90876134426c850100ca3bbc7768827104a496c43a92cb10ee4b848aa85f9039601ec10d8215043e465c89f91b1119600dc37692c903b63fa4909825706020264841804f0a6a474c2008483018e067491c85a5021e00ba302c08d0c0a03fc8cb472d82164a4a31ac66503ed181603282312362017410d9155006200447c384cb09ae47e48f5866525a603ec8018fe88a0300c402e80110a023e1a032c05d006200447c380650a03018c280406580ba00c403285008a07043417d4065a41e195c0088f870882019401c91d3006a420c97080111f0e483c220865711ae248c414920e80cb00447c3920f0882195c302913f269e0192139c07b0a0501960088f87011a09cc8cb80ff00ca47e2139c05d00223e1c111820f236245540af816521be420c03c82728c0b483c316860523d618d402e807921be01ec8aa80111f0e110403188ce8c6b00447c3920f0c0a47ac220865700c618b401b805d0062132c96992e123f2234407d80ff10ea3fa48cb890503b60264158825705fa03ac87b872d2105181602e84d7006117fe2ed87f48a03135c8f542b78356055a139c10b0cca00447c3806100ba06ac49f92770a860cb480540b1851a252a032c0310996017615b80111f0e40dc02e860523a600e4139808d266e248c03280b1241e12de3158682816300447c3903700ba0adc30291d3007209cc04680b1104e496c25b406581620adc0088f87206e017430291d3007209cc046882724b601948aa8659241e12de0088f8700721ef49a892128643196495f40b1a3620c8415b80111f0e40dc02e860523a600e4139808d104a4b2c41388311fde01948aa818703263fa404b80b1091647e401884c70a010c8615b80111f0e40dc02e860523a600e4139808d104e496c7f7832100aa44fc31c93e886430adc0088f87206e017430291d3007209cc046882724b63fbc2ff84b7227e))))) (q (q (q (ReplayFast.packedGroup 6 0xca2a39c5e524fd48f691e8864903f040c40f8888a4970394925521fa43e0f9aa38c69505ca077411c53c1a20e11e407293c083530f4c0d453d781ce4f5aa37c18305e248caa2cc0e328b151b60ee823ca21b04a4886546b847201d4120546983a20c8aa13c0cf07a6509aa33c0a7220a51968759409910e21622e4c1bf281240842e454638bca1bf493f545f824604a4017521fa43e068aa2ec5bd28654bfe1dc92fea8931a74141460b84064ba22e4d45d2812182c2e4540d825a0702925c0df005d251697a894500f64d8261fcd3728aa5032606c2cd05b2333a2e4d31f288e03241d48809199e30fc69b82cd019e17243c687a31b26174c0a0924b0351172698f80c9187e1fc42e481a9243a22d4a2a83e68c175124606860b281150ae139894500fe06ca305d45f0c1e18443058785285551863818ad2a8bf06fc1f1922f28a6517a411d447075220245698d931a6e333ca2a813d049e0b341f3839f116a0ba4411545f8cde1c0c4048ad2a8bb499ca04545b872a0e1c192545981ba00baa2bc2f30ecd27fe4fd89ff0c4551561b28d3695a72b4c56b8622a8a70bcc3bc92aea8a30f840749274a89f11fc353544d85e200ba19ac3b724664904179862285430a8419a81a2a89717140cf47b18dfe1d523d6c7b10f5922f640f88bca8930dc460640d7a482035c1cf4c51859a0b4c6285447878e0f14651526b87c249aaa22c2f3073d510e06781a8a8830e7c920824f0c454af61fa92bca87f48e4974543da43e0f9aa1dc02502a550e63b08622a86f17943f8543580e24d82a19c407096550c616c82d3190d1fe62f483e30ff150be096819ea83f1c2c3114c0d981a50223d6c7ad0c45502e81081be992f499c1734c0d9a1633a41d49267281634246748c97059a3032a05c80919d13406359940a981b33a4a0f942f07ce22ac45a87a3243a3034680542f99d20d9466e942d8f4a48bc0df542b8f921f0c3479382a85348949f254278ba606a2a12c5052571508e1de80bd050d508645a83e6981b4ad48108c0ca83f0f1c1e48c97275e3032a04d4091a19506e0a085d3034d50660969412a82f094426c51058b664412a0ac6e30545504e203853c8413188ca07820906a950266d083712811503e3cf87a90c45503609e833d05d237b2a05c0ab04d950263499400a80f0a9c44588b4a80b1bcc37c862281230bbc04854018f0e1f229fcc50d0ea94fde0ee8240a7eb1e1c9f9c3710f9113862ef84e0a7e30edc17081e904960a0a37dc4210ad11bd637a86fb0c4501b61e9806c897b196425e532d80ce4cb29d3c5d9274d0dde2198376894b03dc25252eb8cb24baa94cc43f2531233632b88cca07310cc81c52a78f0e4a9a25ac47909694ed617093b4a7cf18a492c534f8c6e4d3a954c2cd255106962e981a48977170c25d4911875a24426f6c3b71bd924fe03c893e81ab018406a537580ce4dd29e6c3b123d54f162ec93cca74717649d15029877640a27fbc3b51fed23462f288d0897316dc25c463580de18d29bec44b26f9010e02193509fff0ecc7ff535d8bce4f12028c64700a10c4e189935c830b0fcc0c250ed8b8e43b2897c46b2825020e041912e9f5b01647d651eb8b6247aa9eec5b127de47aa9e9c28b272a0a029e8c12b033d4a9e177812d254d4c360fe930ca79f1e7c3d491d28213176c08453cd88f2141c27053cb8b6e14542fb53c9874a0b4c1f3538b8b624e2a9e2c3df01d206ca9e0c4db0b4a4eee33a8559085512d69fb84b499730bc465c53b584021bec92353af8dfe03229d6c14b28314ace95981a6a75306a40328104a74f143c9cec4e10b2a17da95ac5d30276069a925d21d116a218c4518365059a490e92183e692630f4449844d987b21362917c5e907c61fd2814c7810fc1408637e80c899730aec15f8099197123f61db88fd1bd93fde2d9819091a31c243d087f0897311e428384b88b4f169c468939d1a8e176c1f08cab07c630745ae80cf07ba34541e1838f070604e40d1886110ca22644208ff6a03713cc0814ff7a4ba352c6558c1d16ba033c2fb84e70a0e143c0db8d432496040c05080ab033e319408c828903a20774671836305d60ebc18445a7a73a351c1f08cab07c630745ae80cf07ba34541e185a70b7616dc2dc8bc11fee350a468d39d1a8e0f8465583e3183a2d7406783dd1a2a0f0c9d38d4311a2169c2dd85b917823fde6a580a9076a0644429921d0272068a536c50f0bed234653688d1273a351c2ed8ff58f461fc2536c8d1274e350c9ce8d470bb617dc1f18c1d07860f846558b5d019e35142e981a910c6228c432884107ba34540a0939d1a8e176c1c883830fa2139c287924b020a040c05080a91782067c0a887f10f1a29b47fc92b5098648ba536c16b067a04b41758ce291a34e9c6a186a9273a351c2ed83e119560f8c60e8b5d019e0f7468a83c307220e0c3e886e30e061bf43f787092496352427988d11a8a174c0a081a910ca210440e8103020a1cdc05080a91782067c0a885f90bee132c2638ff506ee3fda468cb5d1a863524279924b19563074067854314da169426084cd09a240842b690132052198496682e704f24c9c4688257000e4c5c43a9311203529b65388a6d0a46188c31d86430f7d4e9e9ce8d47274b176c9d1c5b70a0e17da97ed2fd09c11b5636a87e4a73b0f8c9cb539b8e06) (ReplayFast.packedGroup 6 0x1f341dc85e70ffe2b6456e92ff07ce22dc4428189014202aca508d890252048c0cb850924c2492c25a82f32995062644283b92856099c6eb81d103114bfe1dc8365254e34e2930c5c507720c94a3481d124c24e3a0f1d4df037e1e1c0e08d6300f63144a748a7d15024bfc6a883b9025a179c1948327293e078c17982f1280a51ea97fc3b3048a0f543e680ab0b5e1acc97f82e90b1a13b4a468d46a9d702040a954e998d61ffc6445469877202840c99468a9bf3344a6f8cd2987f0f6c61f54df8ffe32c2a15c8852856203a628cc5129be32c2a73cc890ffe322aa72c78725fd3ffe90e81a483cb0794a4f869102323ffa823c0cf208d538e0969220a9c316bc35687daa08f411ca2148b390ce0e02444c24512991636136875f111216344598496a9bf0b341648c6aa9bb502413654db83ca1a4411e4fb186ca0f9a0f8c1f103de3ec2a6cc0790299535e1228266a8570ba4a158266a9ab178c0d954d385d20bbc2a083cd1a35534634a874c896716f425954cf89f2041a7ffc23d010e05ba4a6c3b31ffe253468054cd8bce441aa65d405220d532634a87568407217410154a58a1a529203dc07b03825324876546b816a09f4a35802ea9931e0403d54c78d523fba959c5d32565531612582df0505530e90b8106905320a40ba543f835e051c0a1943ea98343b40e054bd80e201d415c54bb8f9e48bc06485e90cde525a0f3c3b703ce1722a5cc5e524fe1fd438187ac831b02a40c654b5816a027aa59c3b527154d8e34993f8a2c7458c431407b80f64d8c1f181bea4630ed49185363a6c60b946d054578d261f229b1c37100f60e3c1c683b703ba48ec9b18322a89f148c3ce877928ad4fc635d944f0c4501ee03d9267037e4fc403d824b0c023682a1ac6770f8d4fc603d926700f60b846d0536f80fe4d72915c2ef06a5458e425817280f70dc403d494f80e650d2336c4f3092d080e4a787da83af3d0c3ec8f3e80f748ac0eb83b7150229f49b781dd00f60bbc1018323038204a4336407b837e48ac9b781dd22c601ea9b7d22b03ba08dc0df9163a966075c53e8a81038252d4336c1dd076e19b2809d24b1f7119b68b1923b072a4dba03dc2410cda01ec93c4f8b9e023e2c07d901280f701ec9f840f19e023bec0788f38a96f177c26d54b580e652e2a59c1dd076e012402394baa4570dc491554b190822132a42c39f0b46027aa2ac01501d54e6e2f288d1273649faa26c311073d511e44f8852a803093ca2753f180fe3ee2915c1bf24560b9497bcda1245e1e944a2522b837e075c1728da114fa2a0491781dd03824bdc11e87b70d220ca40c9922aa5ef0edc30581dd245e1e8c9f892f726c14fc60ee807122c648aca4f81230252492a8b1c0b922c54bdea5b928780e6054a8b3c047050107a60f488fca2cb005c0a95163876e064c05a944d06450d0e7768342924f46148c0871523050dae2168682841b090411c807525ed081603a820c83af0dc41b58add15b207040bf81d7076e368449382ef07ba51fca298204924f075c6d0836b124e33441e381dd1b3e0b6469c92dd037e48bc4a2878d0f46365409e8f1922be52d40b9515f8ae652cca004f19908e212c44f88b924850816a408623281e08141aa4c3f828e3c62493c1d72909208e44f88468c171e94917436b83ae52140eb81c102fe0edc0ee882305de0dac19181290246368440487d107ba1e9456b839f0c160d52411c1d710462024a2a4823a88e075c60683a9038205fc1db83e7116a227c6d088090fa20dc40df83e3245e2344a29878d0f46208c6c98785187d21be36086228ee30b8412586008d6b1b1c9f841d783ae0b841258603837e18061ef94b08b9302e414041d78e2607041db825705fa172456c8add19a20b340ee82e506e21a54a38824100ea075c1b294bd1a71075e878915f0c5a075c437887110ea249c49b891d0cfe180430186510caa194c35a877124f2459c8b1916122ca1e7c94343578f56052c1ab54bf82720cf22e4c7ff0b9152f617782051bda0c8c3bc812902461aec97482828b930b940ee81c1076e0bf42e483710d2a51c41208075012602e402494bba4760e54191542f8b8250baa5cc0711f7152b62ea877aa67f02f42e2933ea46f0bbca3f92370fa652b296ed45506ca202469c4773a5ba1dca4a2c5e907c62512a5bc2f102160c8aa5ac087011608f4a59c6971aed411e3729046a9631c0493950298d9640a2a57d3ef031552b6177923707b21f5410454ab86ea0f9aa34d46904cd52a633787b4a94f0b9414254a58d2611d2a51c78121d9528605080ab033e17146c4549f8f0a0794194522b819248bc9c1824f0d3a48aa9b9c0c90de24dcaa4ec253289d526e23f87030d4d224e44990eaa9331b2c7f75497a472003aa4ac1e3064550ae0e88324928b2514a1587f8a43302a490c5493871e0a22a48c6c90fc9523e1d3938aa91b1a5c3e444df8842137a65cc38d072a32e2a45c7010a121d52a43c5e70e02521aa44c6950e9d521e0749106a90b499c6d05483839e5132a28c70f28a152063ea824f073d51fe1db81e90f0a0c92150c179243a222c1508540a8fb177c88354438baa510aa3dd24b220d22f645e8104a8f31e94052546187c617a440480c9245e514ca15866f28c207943488238a8ef1abc1228268a89702f4a254ccf9012333aa3ac1e90f0a)) (q (ReplayFast.packedGroup 6 0x4e2aa90c0cf2751510e1ea944285eb0bd4986551f82964d7248cc1c5123207d297dc05325f554761cd85a4aa371e742918562aa3317040fd42af855e1d1aa8bc28f06754b3e33a92ceaa2b012c963551389da041a151c7ed0f1a0a8aa5fc863114652faa88c3cf07ae34eaa87c2450756203aa86c6cd2845542e2e0819ea97f0bac1b194beaa130ebc3ed530d86de4c32645c47f0db513862ef8c8b09c1541e1b1830aaa0b02e40cf42ff838243bc6d04269910a203c17f8268963b0efc58e550386c250f2a80c3bf073d532e1b78354981b3034a658cb0a27b0d8489e54ff83c208e2667cccf1a7153f6140869d0c8e1b5aa7dc027004203aa44ec3e30fa20604920889d24b953e63d1934aa9ef0d841f354bb86c60cf244ec6bf2975225e1d68177112e22742a0885b0afe2442976c3ad023e4bb448854f5809e04c2a79c7650a4a0bea17bc2f706a9491e16f81fd07b2491a8b0c4630125255e1e891610f2604f44ab5305a60a1f1a441c883046d53c63e982f9073d53be30f802d05f553b6012801701814d2634b9348a0370b4480d504785a2411a8b0c5d122c153a63b487daa9c7108423a46d5877e1b52299c5090a65537e0e481cb0471536e2658fb8a9a74f0456c54cb981a0b446b042a386fa0ba415154a1808e03025b5c3eb16d552561e283cb1a75097612e8540a90b4e0ca3dc5c328f50e0611c8381047d51ee36787e58efa1f7a24dc5c30fca1f8c35e86cf0935411e1e99046a8f319ac3114e0f8efe1f7a706ce0d1c1e203a8f5d003281247aaa34c77f28c316fc3f154458e1e0aea5b5c06f16d618d2a18c8b5279150ae34b823e872b13641ca930ca83f0f74a3c435786ae215a9fdc36306ce346a158c2b105cd439e1e293c8999f4fec68d42b3999e32c204ec2b301390e0602590e685470d540f682a284b309641c0541b8ed21f22a0bc2f724d71ddc46242a98e1e49aa152c2a906f20a92a0ac1290b3e4ae29fdc8091a6d44f6480913d07cd4f663c187c8a6df0f3ca0d52f78ffe3432976c85711360c22939c049003e04c2776c1410ba60cf477681a6a4d30bac2d9811f1222494e929830aa4571e0c31142038b660ed41018ff6a2cb0fdc1f88536a28b1c14a0f513b855e45940614c8b89ca108428c4855874a09b203dc07b29460702301c69f09c912ae193805506490abe00e801301850aae2ea83d7034d082e1eb92ec840f21549e441898e02441a03dc1bf0312081c03d860b05c63682103c1c1077206fc95b807b03120b8c1b883df1b421f44a2982c1245e03243d082af05620aac3829361073e0bc4943815329b64b920d7c3c507cd050e0748142832f50c463582d71ac101ee1b8807a82871c0415e406580ca068a094c40724d101ee0c481c102fe0ee403d82ef07b245140a18ad915ba06fc8af81288287070403d8189028606fc0949267095504a610582ef040e0f641dc817f064e04a409181970326180c98681ab035e13641cd92388c0700bca2c8251290912ae10584ab05de0ee41ec817f228a457a105c3d9039644ec0d5922a8287070403d81430311081e0a3820682870bbc5408a7d261a322c0df8c3f0356050ca0b802e80f74bdc0c4820b037e01ec387839524e6062203dc07b1b41082ea7281c080f701ec1ca8603031101ee97b81c1077205fc03d820b191234e46b183c5074a0b4c1b28e7127920e7c45b8243110a51a4a17420b8416499c0c4420ba5ee07040c481bf04161c0497f83b9064a0724193812302520624a2c911b057a4dbc017420b83121e143bc820b27824bfc37a53c194fa4dfe3ff8ade841707040df818907724bdc0bf914500f6082c97fca8109571ffc571420ba5221de43c283b90c461a243a787550dbe12b42558dd7033e048ca2c911b057a082c01752f7a7b20622948c1cd03960aea930c47f03f5492632386d8a2c31e4c3f6515f85de1e143bc8208a28b1f549bf510d8e0e1c34311504f828e050c01750378fa65112059c5bd2521027604e80b29f1749047e340f181e23e2c07680f51f813f1e2e3817f1fde52ec34e80c89e33170c3f286bd297539fe4a780929baf17141dc910c8ff31fe42f487d1278106261b8818899170ee40949494929b07b4a0a48838d2e024a25ac86306af212c0b8432f87b60d5a0f2c7870b82538a0c4c1c1077205fc0c487d103ca171c7f781bf07c60324920869d297507960c481bf0c160cbc25a8cd1078e2b740c4807b18a206fc917878d019207040bf83b90fa20f8c92089451a721c0c160938306ca365409e8f1922be079225ac189037e182c03d8189065e12d41739461037d21161ee90368ebf2114083432f831201ec62881c1196212d417381bf110603241738c6b0772171419792490c86191c0968328865f0f8c6b18d610d5e0ecc65882450f9639fc8b092f7228a182c1608d1b079a0cc419790ad209e1d7c0e880a1046e4d4c0cf488398d6358c6b086af076609143e583b90dba354473f80ab129a34047e387691106064ca698326896b502c0c4c1c1294606220f1c3db06a9062603d8c51038206fca6f878703c6368c6b28da100f6322c12283c7096a179c1d487cb00f6322c1dc817f07ce22dc44281891a0217040508d8b033e142423c926127f60e5c98944b587720d949538d3a83c736840df94df0f0e078c03d81c118a253a41d2824507aa) (q (ReplayFast.packedGroup 6 0x4e168cb86d70faa4e129c0d2312702069a65cc91127024ad2179c2f3221a32e2aa0c6c911e9521647a922f0d7a5212a9fc1fd29951fce1f087f288f71af423d47898d9e1e243f3552b875a063a0c6c5b1031951c61b89470a8331e1ca0c44a580d21292a78c3bf2a554a9e1dc92a6a69f01049a75123875a448aa4ec70729394a5e0379296a7bb0ec49ee502d87a232720c1c18329e107a631e81e8a0230f2c1e383c519513f2e7a984451ee53f1e7e39011205a0a5480a4fc79f963f1c8a1419187620642a9ec6750f6954ee2e685cf0b9630f2a9cc3c9256906a606781a89dfb03c407980ef01ee3bf2a9bc5df0ac93bd607f80fd1de9383e2cc8e0eaa53020421553f18cf2188a7f4cfe922f93e46a948f0901f23e42813c623049e4fc27f4cfe9204d54bea2a945f9ea6517c7b9552981de03cc77f54ef8b3e165429d54d9859231c2a4fc025002e030aa3bc1c928ed50be1dc942e824f14840935497811605caa41c44d237d5156a2a91c7086a4772a3bc1cd0505517e2198f5ea8ab110422691b4a8832df42748b74989b0b34626543b979a355c0548b68a7f7179c0df4f8b8b223e2a193c3b929060c9c19281c928bd4bd697a8562a67f07240e5823c93e327c44b482c712c927c616982cd13e14ce69b78a769fff3ffc483412785e2049a981c6110c3a1b7a927c609249d4b96026840e802b005400980eaa5bb0edca20522ba3ae47bc2208f6aa3d7217c0d341178356045a2acc5591fd5453e59c82c7164d42660548b9ea02f4dbc5a84fe981e603dc7b54fcb85320a4c8a74fc7853e46127cfc6cd0a124cfa7c5c59509b53cce7e1826521f13c668a183312151383e2cf84e49c1b367c79d816520b9367e8ae8f3302ce415a6c9c3a507522cb22a8c5cb0aa1358680b8f4901da3f2a667c08b1e41325e00e943a981b164c3b34ad7a7024dba14dc3d302f20a6a3bbc777245524161f18f1891eb16fc70748c191a2179446086bd2561230624d948507061fd2452c0ad0d6247aa437d0ed1fd23fba3b1c6430db512d609d84b525691cbe42986a5a43a1dea14dd21d113e15040d1829b0675162e0bf858a8b9304ec8b1458b8b8e525a2c3c3cf297d1606a7d952f0c450d360389455012509d6a989338813b02740df4273aa62536212ac71b0e2e40c20cdc371293d065e0ef85c8813b027417f922f07c60b0430581c100f60acc0cd80c9199e364c96e813d032e499c60641978f1a0f8c2c590a10f7642ac39794db214d027617f83e30582182c0e0809d077a01ec159819b245e0324337817f0fa20d34a40839f0486092c97a8c0d04ea4fec0f08691047208ec3dc9353250e044c13a93fb25ba161c322810d8b8214e204ec1c10336065c03d82ff056648bc06483e30c160b0412a936104e602740ca878d199e364c96e813d0b16426481d90a10f7642ac85487250cb224d485693032145027617f860b019209549b08273013a48bc1f182c10fa207042f4819b032e0acc03d817f073e1d8c08a810d0f1a333c6c992dd027a162c84c903b21421eec85590a90e4a196485689350dba12bc85142b387c605fc3e883c11f15095617f81c10336065c12a83c1245e1e3403d81330c160e84a9c8195199e4b749338d610f960acc40483cd18d633a4357824505d60cf445088851292543c70694770b020c1ca84425585fe070443783e300f648bc1a680c902fe1f441cf86a524ce0952437c01d004a09c213acadd120a2b5a138c3e30c160b040a9419b80f6070417f87d107c605fc64b83bd24823f1c16f82c5245e03242f4860b05821e6c138835f044608c43dc827526c2032c0cd83bd0cde1b8c3c6817f199e364c09e858b1ac20acc40483cd19d20bac19e88a5111a0a9c121839f10de0a243b1869d0dae04542e0919684eb0bfc1f182c10c1601ec0e087d102fe0ef49208fc7058a48bc064866f069a0e7ca40824304ea161a2c5c8c11a6d161e099878d199e364c4608d610f960acc40483cd150233a49fd82eb075e193c19e88a1114e203c47a85870b1615542b984091a8d35866858cd11ac60f1c1d1913c918335846cf83a92a6d09c617f8c9705be182c4a2807b03820ef40bf88c104e208f434882ff245e1e6c0e087d107c605fc9208fc7019219bc381939b15a62b74482c809150109c6917879b0c161f441f1924103c209c41cf94ef2735066e268819a91830bfc9729361192e0b7c3058945245e0f8c160807b03821f440bf83bd24823f1c12b80c90bd2089411984cb09ae13440cd8ccf1b2604f496e908b216a3e7c84d90bb216e00f421c88c11209364e6c98d59101236520cdc17f03364d942d281150ec54b9617f8c9705be182c4a2922f0f360f8c160807b0fa207040bf83bd24820324337834d073e52041389529047a1a449c192e5005a054aa94c2ff245e325c1f181c1077a05fc03d834d0fa24d9430582c126a6542a1a6c34d2a51325e64b82fea7f71e6c9c192e50056054a96ed3fb25ba33a2a9ccd372a6f35846849535878a44f2a99c5e124fd54c6012801f01d550e691c94390b4954be972802901d554b626b84cb08dd21be920839f051253bc369886eaa571b443be87e09e3306043e892411e3154a608887638ec60beaa93c2eb1ddb0f3c776518f8e4a1f648c755258b7e14daa25c3bd28954f462e083bd01724f42a91c0a92986) (ReplayFast.packedGroup 6 0x135c71a41ef81ee084c71182291cba058c73240f7842603dc32882dd266103de1168213044a08a4021800d117e1f4c3e880f703de4e640fb93e5051a0cb420084250a6719d4244c5610f69109696588bf1cb24f9419681f7051a4e642d187d30b3a165c3e885a1084a1ed4337894b1c0110962a1841d129637da200c32d04521004201c94b1be5100602188bf25ce252c70341ef81ee084c02192cb03de4b8473041ef842608a411682250086003409a891d24b6012c1c9839703de0d5416e84011c16100c72f845f258d100e49a8e64880301cc9a9842501250b761f987d50fa6165c2d081c9119a0ce431141ef87e61f542d1839d0b3a165c0e48675082e4b3c46684630c8e192c72f8e631cd218bc73640f7845a084c11282290086003409a891d24b622fc3ea85a30fa60e742ce85970fa2072400080f703de0fcc33a8561259e23343da864b065a0b7472f93511cd90b769cc81f5051a251c6fa93511c0907be07b8001045a084c11282290086003409a891d24b622fc16e806f0912100c29982951d7a19bc4668e9d099610040f784831f46394c75d8dd904fe4cd2299c1f5065a252a201c39b07260aec33788cd08063a7216ec21301ee08b4112804325960e6c1c982dd057601cc02580930cde233473080692a5a37ba16ece6100d237bc299894681ef08b410982250452010c00692cb117e03dc16e84891cc201a46f74489a73201bc6fb42dd85ba1224146887700de07d41998ec090ef0e5c1c983551cc206ac0a885338a864b32244c397072614ca16ece8b00de39720f7ce6300de3ac207bc3970726084c1148355044a0e6c43b8489045a084c11282290086003409a891f112a22fc02581ef01ee4e6470383331be503de72e8def01ee398c23192c681ef1ccc07b836505b907be0f78ee489130fcc1cb8393042608a41aa822d044a010c00688bf0faa0e6c3e981c912660ae470b8ee527320a547018671119a188c6fa8647098e49446ff84891bf13b961f987d50fa607246f782991cd619c446686231cbe191c26392511cd212247314e1783ea327c6f784631cc603dc5994933872e0e4c109822906aa08941cd8877a576252a299c3551295003645f8393072e396c738865910ee0d54743833325ce41340fa80671cea37c402587d1001a39cc326845f09ae103c6958e830dca4a6c693853303d521de45f8e711266247492d8e491c4a4b2c3ea85a3073a16742cb81c910ee39d41f98675082e4b3c46684630c8e192c7398e791d0218bc7424933839224ca021c229044a084c11681c91236010c73e8e5b1ce224ce70b8e871cf619649a38e850faa0c84739868726b224cc740866f24ae3a0c38e8e789c2f1964343868326b218ac7408e73119a495c73d8e7926d6230e38e8e750ce23a0a021c91b118608a41128213045a04d47488e6700863ae49b4822d04260894114891b026a399c46180431d72071c1168ee70086084c73382291d221f543e981c9052a0a4c7718dfd0cde132c76488cd1d4e11bc96286230c8e192c770862f1dc923363ea87d303920fc432686228c5f18bc25bc48907f9010e1168213045208943ea85a3073a16742cb85a103920fcc14b80431dce4b3c19cc64b0a6d010e1168213044a08a414b8ea707d20fcc7338e910faa1f4c1c9839703921e34331833306aa0ce431186250c8e192c7708ee500861d6470b84b71dc6233448cc29309ae37f2466ce670666198c0fa887d11fe1e642a193531c62058c76a44b7852a1a6c48c43399cce0ccc1cd83930ce20aec7718295193e10946508ed50a9205a471893531c2d0a5e1f98e671d221f541cd85a30fa60e742ce83930b2e0e5c0e4864d08be4b3c3118ee706aa19c419982bb1dc60a5464f413580961f543e981c9026a0fcc14b864d0c46194433883390d0e4aac3998ee926163b3214bc3f30faa1f4c0e482970c46194433884b725563aaa14bc6470c960a5c32c8e691cda1ca4990429786724d1c775413587360e4cab79259266204d414682b9052e398472f862b119a132c7314297838e55c474e4135a66204d47458e5d1d1218ac4668e8d09960a5c6f953318cae196473041358faa1f44998866f026a1c42998d56d26623abcab8c73126f14cc6199955b0c564cc474e556d9cc2557472f52598faa1f4c0e483f10c9a188c328866f24b20ce4734868724ae1ccc7315259aae2496419c86870e6655b49b58ebb24ae3ac2ab6c01124ae3b4292cce9924b2189c34387332ad955c675a806f1d1e0ce48488edf0e664422ab7d56f25563af2ab7c65725560ce4774955d1d56495c8068eccaadb3a4c92b8e8ca1233b5c92b8ec49ca342446fb8def1ca2380a848d2cb117e4e6473590911cc155ae7328e7b273237eaab4ceb91d4e10d46e455678cca4dd49129310aacb09849644faf84c23ebaab1c6492a855586474885d2799557eaaf8b8d0d662de2aafc6b10d5e2deaaaec62b08664c6a281c6670ce608ea188c3110a05556e32c868285370f241d182eb07ce0a6c45a4903877616e4481528f88f24a3a13ac1ab04e924be14c865f03ee24bc3745559a44a245aaabc7ab02994f0e01993c2a5bf199496f5555a34246642258f46aaa71ffc6be5551827a2402aa7c59f0b2a14daaa6c5d71bd5552e2da85372a9316642fb55479eea1f647bc55458b76067aaa1c5b52441)))) (q (q (ReplayFast.packedGroup 6 0x23343388e950cd63a443288061052e23343388e950cd63a44328868708a63a3498384011d25071e0218e89119a071c3458e90838f00346d88e5d00c219f4220823f066620ca021ce5d001a010c74581c7047e3a44315800d1b6210d4332806111f60cce38983310e4a3a4a0e3c00d1b62010c74584351cba089c73881c70cce0cca0e3ce711cba071c199c8c91d29071e34a87d50fa21c4414681c680871f543e981c907e6010c748864128f1010e72e81c9001200346d8806103e63a64331839707260d541f9867d089a08fc02186711d2a0ccc9bc84038e261c541988e928667018414bc91b117e07dc06a828d0805010e3158663001a36c401c83e900c207143ea87d30fa2072431186470c963a4c74b80430eb2247448d939324b622fc34d8fa303ee3a54746828d0e861c420f9c3f30faa168c3e9839d0b3a165c3e884170ac219d4967842d0f6a1894348832d124a3a42004c00d001236c471381611d1d010e315844d0d0500260218227001207cc2448043001207cc14b842506660cc432a81f3272222fc48d840111290cce32a81f30e2621dc343867f08a6113422085fd0c4e2464199939110fa23fc3f587969233398c72f8e61260e39a243bc91b117e4e4421242978012010c0f98425052e21dc030910908a6057c71a87431c590a5e43b8331052e189c44ac15f1c650a5e32a867f123622fc44a845327220a5c7354895884a0184727487790ee109214bc44d08820a5c73048778e260cc432a806125ce22fc48d815f1c6a38cc9ac8727089a110414b8e2a86631f543e78330852f19c446682968c5f3ad47518ed90ce223320f9c227001a37246d58da903e618bc25e8dcd0ce236e44968799887a3712317d343117e246c43e88ff06661964006867f0bfa1e642a48dc4897b1f543e787130e2a372c198c279249107ce9a188bf1236196400687d50fa607244668db50c56387caae867f088a36e46de83f30c46191c6e5871500bf131c6e640098086089c006800900be37246d58da91ba219647248675117e233448d8db5257e371202fc42500be19d40f9405f87e61f543e981c9119a188c312864b00be122432c80611f521a0c7148e371c5e0cc448e448982be38c2198d25b26f9017e02f8ea703df112c76a405f88aa113475140098086089c1cb839306a600340f788cd01ee017c00484891b9236ac6da8331222112260af80098fa61f447188e391c5638a499887b50a861074004955c83df00340f78dab084b057c71141ef801a07bc3378dd103e7057c71c41ef801a017c0218227072e0e4c1a981ef066236a47188e2b08824ef40f942dda59625020f7c59d0b42159432893e5117e246c3048227001a1f543e782dd03e607bc16f82e30db2057c6e48dcd1b961006313924485bb0034715815f1b7107be32893e5117e246c113800d03e607bc38982dd02be04d66e4843d02690b76006868705b907ce6d48e311c6a110495141ef83de10b4a0141ef83de07cc0af8dcc83e71f440f98d3f0e360b760af8dc883e71b946938d330a8e04d20f7c7d10f9e329465387fb195104d676a84411b89010e006823f0d1607241cb839306a6003411f864100861f543e988cd0c460fcc07b86970b3a16841f9856d072e0e4c1a987d114a22a7455487931d3239bc1988e3881ef03dc6e28eb5086a3a8a07bc0f71b6a10fc74e40f78862112c6dc40438faa1f4c2ce87d10cd21ed48d88622801b1f542d1839d0b3a165c0e48213044a08a400680f7026a010c0f783f30cea4b3c466864705ba131c26481f31be639c472e8e8f1d12019c25e42dd85ba3a8c2228ec483e707cc7328e7b1c5e3b6476b86591c921c7c14a927a83e711242278e291cbe39cc7548eab1d3e01ac394869b099224bc6fa41ef872e0e4c1a9842d00960e6c3e9859d0fa21684998856503de1ed4326840f0cde0aec20081f31cea39847158ebd1d6a0cc438f8295089e32946508eb10a2a15bc65141f3887a10e47328e7b1db242440f9871f0c4e4d02200ce8f087a3a2a0f9c06f122e389472c8e34808704d407b800d04520894109822d00864cc40f781f31d1638ac0ad8e13067314d43e242dd8892113c74f4297898e3a7a09ac04b026a00320f9c43d0872399473d8e8f1dbe424403792e70c4e1ca49a041ef83de10cc21e8ea283df3ad42248e9c826b10b496340f7801a03dc216951481ef08b41128e7d04523a441f2822d0426399c1148e911c620cc41c9839b044a012c006842d072e0d4c79382b91cfa37f41498c9c808701dc006842d1f390036116800d008603dc75c4043801a08b40218213122a399a07bc00d045a010c45f82291d22084c73382251cfa03dc71887d30fa204d46fe829300ce4dd40f992e70ca20cb42448ee6826b08b410982250452003473e829707e6010c45f8e911cce1f542d1839d0b3a165c0e484d71dc6197c14a81f5026a0ccc9678ee6826b165c2d0833881ef01ac48b83311cb23ae40f989191dc5003602192cb117e08a41128213045a0e4c1cb800d026a247492d80f706a607bc32c939905ba01ac4398e591be63a5474785fb09ae3a2a16ec7d30b3a1f442d08e271bd20b7471c84011c56159403787b51cb219bc71a44018faa168c1ce859d0b2e07241f98675259e2334323864b1c5238cc71b862f099238b216ece2f06664dac0fa8e2b052a) (ReplayFast.packedGroup 6 0x2c632c80b125b207da058c659062a02c413b845b1ce90c561b5930084ef02c4216845b04ee3aea058c64d07360e2c2cb85a101a214ec14380b084f309e422986810e66230a13cce791d6219c4766871f0cfd014603080430012088c0288455089a110413c42b78c4e18a47758ecf260e3afa13cce7b1cb218ba028c0430012088c0288279062a0adc87443158072035215bc0610012088c021805104f2246c72c93991d5637d426b89151d3909e632c8e730c5609e206ac62b27d24934aad40518086002411188cd00a2035415b867125463a0a15bc0d51cea4efc74281f78a6a38440b38e7a81ab2334030891b259603547418671128239d206ac0d51be2246c965864d07e2196403093e5065a4d6c14687d50b460e742ce85970392252c7129343027a3a1c94492cf1ce9014603080430cb200241158e5903ee0adc766873301fe014418c83171de2386431480350d024ab4977405180c239649cc8e030c9a0fc432c93e50faa168c1ce859d0b2e07242588ef3259e3af418a93c31bc2014477492eb12364b2c96f813d1c6a01e419044b180c239649cc8e03119a1e349a1867b1c6a01f41908de1062a4f0a190c06100a20264774929325d6042c4918e19266e00d404642b783ee010c9cc88cd0cb201849f280090cde0c849f093c3056e157c13b93e7096217f4028900d1bb517f68068eca896319343ea87cf063207747758de309621b7a2afc04300c207dc9de8320856f01849e1832d1c0e3b446f2873301fe023401a8e1d062e014400892eb12364b2c96f8543027a0adc71c4321919a19bc33893991bee3b0475893430e6603fc715831500f201849e1808d1bb200d404c872d1c2507de0308e5900864e6446681f71236248c99b93c3064219c42af84cb1bed157e0218061277a07da190c64d1bc2197448a8ebc83ef018472c88cd0c9a0fc402180090456088c3ea85a3073a16742cb81c903ee19bc9678ebd1db224f43dc8ef083ef09dc0308e592732233432687d50f9e0c8433881f700221cec99e4321919a19ec9838ee884ef1ca497541f7a7ce233433d84cb1c0a14d46f381672ad502c618b8fac808700241158043016238c20f7c1ef1b9102c6115800d1b92058476a404380120dbc1b8822b1cce00346e482231cfa0e6c1c980431d4e00e405881ef06424bbc07981f71bfa09dc15d432187e600346e480610faa1f4c0e48827104a496c45f8e591dc619c43118625271907de07981f68163372475380391cce39f475c95690cca02c41908dfd26ea03cc43f933725dd0c8601c938704ef03fc2658ec88163399c73e88c91dc5010e733839b072623347d680431d7202c43378ed505763b8c21f895303ef252c6fe40b19cce3b9c0218eb9119a19440308e7d1daa401446c93db127607dc0588dfc8087095c466864d00c239f43388ee30086377413f865d1dc23b2438c80ff1121010e46686711dc6095c0308e7d07360e2c05080f9050e224498387231d91002613b80090642100c02142b780f2042c15b44bd80c203b472a440382d63b5213bc68b039219040e382270642010c00687d50fa62334311840301ee09dc73a4403880610d43e787d10d2a1a5c5508aa509131fec55444039ce61a5c07b92c486430024021800d0392372411386410d1623340e387d50fa6188c07b8daf04ef1a5c96241c78faa1f4c1f994788013010c004800d0cfa08fc0e382771b5636d432c862b0abe36e4190800100ce369c201867f097a109626b8dcc88070034315891d24b6371422493e8864300342af8db90cb21f4c3e88321123622fc97393e51ba20cb42994321801a0c846e24277838e003433e823f04ee018c81c84410cae0cc421286868663110403193bc84ef071c006867d047e010c00481c90806397c74e80610cb209dc9c888bf123612242298e9f098e3aac2008ea90e920cc2244c659221210969ac871306623aa213bce9d0fa61f4475782770ac219d420b86250f6a10b441b4403801a19f411f862b089a0d0492d891d0d0e1a0caad87130ca64cc41988e6b1cd2131c3938e62868318ac226938c855b195413cc3410d0509de3ea85a3073a16742cb8eaf1d3a07ce1f992ce838f010c0e381f30806002413c810b084a09dc156862902d63b6a156c4412ab6248c0b59337252e0ab403c8dfa880714d413c4277801a19f411f8403119a1f3c31386291bc63bac13b84b1249d100e02181c703e610942208b452ab50cce0b38e0a84f305ac0b28e1483e7071c006867d047e010c6d5800d119a371421e936b1ba219bc6e684bd1851071e006867d038e0ccc6dc41c7919a003433e823f00861f3c0e381f30806398475d806104f20cc4927874909623ac46ec845301f600cc98744038cfa0cce32683f10faa168c1ce859d0b2e072496787c683e7010c006867d047e071c19988cd0b3a19340e483f10b2e1f542d1839d259e189c328840303e610960b58e64880705ac76f433380860a5e0b58eb483e74d049c841c7919a0fe43898331038e398475d80610c4e1c5475e866f03e63b020e3c8cd0c9a0fc43ea85a3073a16742cb81c9259e19c40e38ef30e2a00420e3c8cd0ce20fe40e38ee91cd6189c03081f39c9e115431741c78e2a05ac76b4043801200341c98397039236c472e806100863a2446681c71d1607cc335867106aa08fc7488e950806)) (q (ReplayFast.packedGroup 6 0x7d40b5955483eb0fc41f98135055a0c5407b87bb06820e742b9833103e90e76406856f062d0d0630d86150c1e187c2ba8ad2862b0fc41f981350d2a0ab6a2a843f08aa112c8db4135826a0ab409a869507e60fc418a8333886210f47aa43318efe0cc2156c6950665035606a82ac86670fcc1f8945e826b03dc09a829706330c64574880b150d0c664068807151904d63bf813483eb186c30a860f07e6187c1fb8ad315822b742b187fb0bc22b8a09ac31901ee186c30a860f07e6187c0fa8333086215bc569813506622ac436b8add0d5a3d8a199c135085a0ab407b851886630fc41fb95248643200454941f58c1e0ccc1f880f70c360fdc09a85370b2216fc36b8f75064207d4aa3833086670c6430d860f07e60fc41fb8431066604d429b85bf0dae0c847b143338c1e0fcc18c84311ece03dc30d83f107ee04d429b85910b7e07d436b8f630fb20cc65748add10022bd2190caad158e1ab4566431981ee0a5c1f885751ea50c5e5438a7b10022a4c15bc5e503e90a5e04e898681ef0fc41f980f7052e035415b8431087e36cc13c43159e9e0b762248f60856f0a5c06a83f107e603dc15b8db704f10ade14b80d507e20fcc07b8e9b04f109f6256827d01850a5e1f883f301ee0a5c156827987ea0fdc13c42ad87e60fc41568f531ebe10bc7b542ad87e60fc4156843b088e46d2156c3f307e246fc21a91d6852f0fcc1f88e9b1b810a562ec92bc84f317d413bc5f30b4909d691286ec81ab03541f983f104ea3d3c21b8f5084eb110c2188f5c81ab112c06a420f83de52ca0fac3f307ee4b420f7c0a9105504d62de916481ff239424840f3930e01ec51e40d98fa2176c91c40d587e60fc4228843f236502c68c4854f215102be30486130db500de031803710d9025683c808d82ca46aa02fc5391c7614ea02cc6332ac9010e3d38562806b37446e285451b7100366be8d7f10123532004c1c516d500060068001042a00d40048679119a010c0f7844d08923712021cdb51d4e11547514009806a00240008215001a36e475c84551d6900d601a80010012072402f864b0086016202fc00100be19e446685970b4214da02fc0350012000402cc211052e3a2a021c7d50fa60fcc9f84035801200041078215001a1f543e981c91b9236bc6dc83f30cf223343118db50c4a191c6e587290d0e247448d925b125200d46e684c7008500d66d78dc91b961ca46da86530d3600d4021c4b71b7900d626486e91b4d0026000820f042a00340048dc91b5e195c01a8dc50086246c96580591b6a233433b8dd10a8a4b3202cc001042a084402c864b0f910166006800900020854108841107f211cc01a820f039236c46d787d50fa60f9453894350c45010e98d955d0d0e18940588db4806b000410a800d026a00260048001042a08442018e908013000410787d50fa6195c220800907e2193496d83310faa1f3c9ac86870e2600d402192ab1d9a4cf477440438faa1f3c740933d1cf100d6399871d1d050026000821100120ddc744400980c640e40b58ea28003003400482230086000472d8dab006a397c22680591cc2023448e925b00bd0236315931a80bf0004021800d1b5600d41a08e5e80b339941f9844d0faa168c1ce859d0b2e072402c8e6f259e191c3258e691cda1ca406c937c80b3113431582ac80a3247492d8340806b00340008dab0012088c72d804307360e2c32680351cc2014473193070cba0a1c1b88fac80a3399407f8453119a19c4735805925562474418816102ce388c705810b01020c5c09892931f5a061c0c9809504ae374c01980ae806b016400680011b5600241118e5b008608ac2088063006a11d4731873301fe149a01ac0010012010c1118e5b001a36ac732844108222334328839b0726014401a8e0b0a6a39b4314893d12364b2c94490050bf6150c7378e230cde0d2415d82751ca1014600080090446396c0068dab1cca014407c80f31ba637bc25493450665014600080090086088c72d800d1b5639942208063119a4a640468e6f266e19bc49192ab1cd50006021800d00a200046dc879900a20034021805f123600046dc806f05b90006028800d0012088c6d7804300be246c45f93991b4e135c00680430cb2014400482231b5e017c48d88bf2732369c0fa832d0fa61f446e68e5900d636a400085331ba10006028800d1b9a00241118daf00be246c45f8e5900020a54021871f07360e4c15d82771252196411587d10fd61b9c66b80d51b961d549838db484ef01440068009044636bc021805f123622fc9cc8da7125210b426b8dcd0e3e0a5472c806b1b52105c6e887eb0dd507d60fa904d052a10946dc40b18faa1f3c38987330e5236f499e8dca80bf0144006805f1b6a193400482231b5e010c32c87d50f9e02c49ac86871b961c4c39986d7094e36f2058c051001a017c6da8009044636bc0218659085a02c433f86271b964c040fbcdbd089e3712058c7330e5236f49808dca80bf0034004822300a236bc02186590c565574341867f1b72111438f805f1b790146021805101621104030856a8163014445f891b10f2496c02186590012088c058831507f209e40fb82771d8a18bc22992aa84f3233413c8629056e3a14229900c816302c418ac3411ce63a8c13bc45521d102c627380b10c4e0adc0fb87310d0e10b422a93011dad) (q (ReplayFast.packedGroup 6 0x166c92e83870d4d23ee1c1838f24ba165435348f78c824a923d7c7af106d03c60788efd1dea3c1c07c8f8e919b02ac0548baa9193557c5938b2b0d5a2cb2460c07b16dd20c61998f4e8ca30afc94886509057007400980c088f70d5c918432784a611ea0f2c1e51a6e34744058326904b202c69e41e583ca0c9e8778d3c83cb347441281b5182e07944158d3283cb176c68e81e519be0d9c1d481b5182e0f245ac8327058248741f088b5194a0b341f341e5836a305c68e81e51a6620ac09d88311a7d0c9e1e495391a661e8c87187f1194a2304067813303450096012801f064d230e9438017258d23062ec85690ace131c2c985f6914b09a4a8448958b9e06a2448c4212a6d21f63d187750e1220da43bc24b016a0384841486d8a764a3429b485f8a3a4c8a41bc5e10fe11d8e2e38fef21da1eb43b148358a164eda419c5b90bae17dc47a877f2a860b6c6f58057261520c641887ff1a7920c62ea83d7034e487445a890328d2337c1d083bf06ce31841f382d316b120ae2ed81a10a86054409d85b50bee142c9338d2716b232940458573019e3c84413c34d1ff1003e2ed85b90fea003c93f48258ffe34fa384c7090e0615923fcc09d13051eb61df8b1d29e2497435f8564801f19bc92e869d001d04263d281088f331a7433885648f2f1a543aa47778dc64f123a5c5d710690bce2e791eb0be1006e00d82f28e93006ca42432780360c9a3a1c01b25b91cce00d90268e5b006c460472780361dda391c01b209d126e00d849a8e3b006c8af46f580364432376c01b22891bae00d94048dd3006c9cd46e78036404a35dc01b28d51a0e00d94b88cf7006c9eb46638036492a328c01b28b10cd600d833481af006c06b464d80364dca325c01b246d190600d87ac8c5f006c9c1462580364f3a311c01b0d75082600d82088c3f006c37a461b8036503a30ac01b2239183e00d91408bfb006c88a45fb8036474a2b6c01b24dd15ae00d92e8801f006c00745658036188a017c01b005d157e2f08ff48a674d54207452783560d3225dc10b27bd12de25b84bb18ae1ab462c44bb8d661abc67d44b799fa316c3588d0e89631f543e7863b0dad128e0498049033d07de0fb845308aa3b12244c047278d035607780d485b7147429b425f833e14e429d80530c92128c20741f58dfa1fe206ac25f05b5008e00b93248037035400d802303ea109687781c08807176c3f843f587360fd21fbd43d2a7107d60fa8af510162a4a0fac80503e90fd6000828287e70ec4452431982ca40fa13cc2d90209008e01183f30bd217ac0e0827906310fc62d683f087e717943e885eb03724adc2e09238865315c4194953881d70efc92e402987c60b02011c3f300460fd401485e50dfa1394810926701d50fc62f888f722450ca642f85f0852f0f4c65c410d823e05c2079c3d32a4100b63648fee803700b4877898701e600b414b810d07ea0fc44d983ad15020ca41b3801b116e210c0c5938b014212ec558439d877e1b2c3f04331877e25f2194c329052d006e54083e7058a2a0401682970c361854307801b0c3e00a44c382cd2792287c4ff824b0daa0efc36580c1050d00b60798add15020ea414b810d07e20fdc198832906ce0f9c01688b71086226491889b30b8214dc3b4830b25fe0bac3058a5a805b278c14b8a8115ba0ca41d483e7116a487495a8ac125fe0fcc016802307ee0da42f087a3029a15b2198c29715022b744c382cd143e06fc9d792fe86530f1c1e583c9143e2b8c9d789e2821b0ca408c810c865326cc08f80f2821b0fc41fb810c862f0f040cf42958b8647e213cc7cf02fe171c91c40d986e2077419440d584f20364349829501b209e406a801b07ea0fdc01483170e9617cc3a28515242625ec54b85a50f9e0e2c1cd8001154a0a0c4fb80c30d6602ac6ef4317a76e0a5606c80d50b722a942fa82950dfa2aa43ff8a7081b3036434b827881b3035418b85f506622a84552921301b2122218bc0d512f62a849d18a9709e6176430d860f003600a42fb85b90b762a9436b89a901820c5a1a0c5b927c50c5e35680a91fb509e61f983f104f2142c23743158bb24f5213cc0d514e2035418a85f5068209e40c089d512f6033c50b92670a1e0c5a1a0c0d5062a0d040bf839d12f509e613c80d90f9e2aa43ff8aa4873b26a41d384e70a1e141c5508a9705b248649c5434184f21f3c2878aa510122a8218ac5d9062a0c862dd85f6862f2a844018aa8862b03541f983f50bb213744d4897b074e032c14a86e30046006c04981b703564d7450b82cd062a4e2c9d18a96862b0f1c4298843111622dc15382a507ce09140f6835f06ce27dca368a34816302c48b942b78bae15920fac7fd1519055e1309566826b489496040d5803610b4011809301a903de12f8fde81ab0fc41f98135055a1a5418a80d5005a008c07b880d06420c5c15b941f073a055c06483e302a6536a0abc02d0046055c4e7814103e903de07b8341062a2a1c4028aef06ca507c53040f7862a03dc1908a87100a2bba190c80d06410e76526880d14c103de1f983f1026a0ab41b787bd0f760c540168023056e48bc0a980f721da07d41ce8a67100e29821cec139027a27720fac1f5026a0fcc1f890c9086a430a07bc0f703750d060fa813507e60fc48d0843523350c5607b829683eb04d41f883f3087e) (ReplayFast.packedGroup 6 0x1e8c42f47b3937206dc3ff902113790d7616383e6832b06044be40c386ba0dc4061819506ba25d43dc8289130606fc917880513211b661ed81cb039e052c3d942ff858e4f720ccc5d70bed06561ae83710512030c4ba81c1130643b4405898c81870d749098371051207040df80c314fa06640ca90ed151106561b88a2f06de0a2453e81bf0382170417f819512fa1ff454742ff9492008401581c9244229dc0a9813d0ae2097681f90d5060e424a0ccc7b9245e2a3c3bf81558ffa2a22061c35d06e20a240df81c10032009c4ce81550f7248bc0cc83c10b8e067c061949105fe20344028aea833348bc4944155933a0d741b88289037e07041b7921306be26240aa89ad12fa0f8c0cc89c712ca408412e8a5d1012298a12ec61d0c221b6449281c9078a0bac1f388b504ba257a4b2c80b1485257e4058a0484bb257c4b283071c8638fc7d2825d21f9271e51c89fb05a60b0452b8021005607240a98abd027a40ec8448307216126b64c4835d06e20a244d68989136b202c4028af0935b4dfc56c499da4260d741b88289037e07040ca897d133a1dfc494499da4260d741b88289037e07040ca897d131224a64948adf10162bc24c4c35d06e20a24a60447188e208d42374981877255124bec7d107c649024bdc85b04b1257e4af919492cb41147cb826520bd0c5e2e38316924b25ec492896505aa26224bdc97515060b5c4f94971900e2a0a4b6c5132865258e053898c92bf257c13282632201257e7db82611f91078e0e580210056073c0a781e302a514e64e1853915e124f65448a830ff62a3a492c2d305b22802441c5b50a3a48843dc85668cbb20244da453990062b9225cc1a1036d0d760e580190042072444194de851f16d441a428992fa0a3c2eb835d145e16d425c8289036d12e6517897d13aa290a1aec28f12fa0064015892507460d9c25c81b506ba04c401485b524421da429c89bd15e249a453445398b6a0d9c2eb87ff137226742fb44b9836e4a0c492828f0bae25f4144c65d0bee14740bf84b90a72064c0ca850f0c3a18440e581cd03924e8c26484c7097e1b5c0fd82890fa20e4c16189c3144a27c417389e9131a033c6f84925851e175c4be802115120ebc2da851d0bee24944e5865d097214e416d8769127a159c099927702122a3c15588611292143c54194e1274629ca49ec78d0f461eac5478a49125f0f44a5f94ac8cbb175c010802b1bd6555c3a544b98c220064985845b0cba12e42074925851e14742da897d15120ebc00c802b036a0d7409889a1149214ec08f893d05d61da49299230851f257c0da897d124a0a3c4b6892f145d0a3e4be895f036a24942dd8963051e2a3c3fd89b3150525a63c98914851f258c53b895f036a272c09d817912ea25f449283af0f9600ac010814f0b76176c08485f7149225ec273893d05d60f3c430886510c63bb444c880f1082228c3c6833b0fea0f84a7d8a11019e0a3c7f98ff9020a3fc411881670f7e1da4185496392fa257c0da8925075e1f2c4d685db0212258c40481090bb60d9c0158021029e25a44ec8ac314aa423c09c89cf143525a608485db0b760064010896913ca271c09e85f70a2e27440498573199d25a61b383c9256a487445a83e7059a499c16281090bb616ec51089f1141a0ef447d85f728ee1e3439d87f092c70d9c1d787cb1302258c4b8817907924ad409d82eb10122184431921d101e262445188b5211e0cec1f3828f12d126b64be895f036a24944d687ff132126b64af81b512fa24943ff89ac9367176453649ad93660d9c1d789ed159e54e490e8809116a0f9c9e482c5059a26b24d9c3c9079627b24d6c3af0ffe00ac010814f0c2e073431081cf13da2b3c5038a2915d64ad41de8695261a543443094770f6a2ae44a486a90f7e16bca744925805600840a781cf1486249454489e9131a2b241d183c92a72487445a83e7059a0b645128ae5261a298c47d878d0f264e24578495f92fa06dc2ee895f148624944dc8a89131a2b241d385b50bee2674578860b245e298c3c69021078a04f44f18ae4933b0e9c4c681cb003200840e483cb133a0f9c40182c515ca145c34a80930475267645b8843291e141c55a495f936627744d689a1075e06dc4af87ff1379257e4af860b245e26743c69021078a04f44da89e385b244f24eec9b3036e1774015802113c616d44fb827113b927de2da81b70bba2a3c2fb850f0ff62a0a4f1c5dd13c616d453689c293c7182c917902113c6202456149e38f1a16cc4888853113e2024aa88a5c936706dc2ee802b004228bc2da89b302a61ffc52289dda6c2032426585f69367182c4d949d58ffe00a4522435d8396073c1ed814b0f560d723e2c6970f89273e166829a93871ffc4048aea925f26cc517897d14860ea44e185db021228b409c893d125e423c4e7492f93860f24505892f059a487a4e7c809147d26ce3ff8a4492fb43bc015801902624e8c2dc861100321dfc29d897d0a7a166420785170bed26a647a877f094e14f24c3c2d907cd25f630e861128d223d41df86da92f74ce45244953901e4b4a4a0c5e129f124f61b18365145d24ee0e781c912671e1c192492f9386033c505492d8bb6423a494c8050ffe2b62492ca4306ce2a2248cc38306a5245617594ba91ff1e843cd85fd11e923ee1b095268b371adc47d927f0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f323b1c2df09b107a634581dd243607a447e824f0ef2031a3a4c3a90f960f241b282a128411cce05582450592207c387472d8a92151485a4727918233ca391d0b5217e151485c46038d3a180a38ec3070ee6076a206c6430d3e031a00cc0190819037600c80dc8e130064462432780320c9a37ac01911ed1bb600c87988dd7006438446e980321eb2373c0190ec51b7e00c887c801f006400746bb803223fa00dc01900351a0e00c8748838f00640e3467b80321cca331c0192871162e00c858a8c9b0064396464b80321c9a0f9c01903e518be00c87228937006424d462580321c72311c0190de9188600c86ec8c3f0064375461d80321ba230dc0190dcd185e00c86ba8c2b00643414611803219ea307c0190cc517f600c864c8bf700643254581803218ba2b6c0190c49159600c86228413006410443538032187a19bc0190c350ac600c86148513006430741cf803217f20e6c0190bf5065600c856c818f00642b2402f803200ba035c06b26f5030e15981be804305740b490a0803300640e681c08033031c00c80c3077a07340df81950041073600c80c3039e0a240e687871bd9072e1d182b08393518c0aac38328d1009e05694652799006600c82e3004e499c00c4027818e0d4a00cc155004e006406381cf03920cdc14483b71265055601380c70ff20554405897082ab2a244068ae4805704e41b2921e804f0b9400c402182aa534a00cc975018e0b1417380191512289450282450042271ca054021944a2a241e3861d0c2e1844310815515e22b6401589b50b0227a443280cf111a0a9c37193a680330b9c4ba80c7058a00640aa93c100420a241b8802713e62a3c12281cb036a2684882885912ca221c3878a7283970f54122861d0c2e184431085811396033ca21886110ca2214446870f054e1ddc53940278512073ca728026804328443ff8a2880330b9c0638983131a072c00c802103921a541448371047a024c28b86fd0dbd26364c6880b2042272a4c6d02113bd260e0d089c3037d1b7e2ed861d0c221d349e586de92eb031c4c682e712ea202c3ff89831322271e4e389c38c42184430e86170b02270a4e3c1b5004d00ae01581b515b1270e37e93a6937b17649fd49b5931a2894a2189e88cbb0f7c32e4155936a055454749b983c25312206c7270819010e28e85df084e010a4d6c5b5136506f62e081bc933b07fc07382bc82870b8c34a87010eaa143c0a181be881b17042b6922085eb20145c841438e020f7c9ae80e9227e1dc40a481450d2a0b8c0618143057e446c017820104a61c9c3df87270bbe105c3ce84e50aca1034aa740e38eaa1a743ab40dd81c60374017872305e9012e34a82e3047e012c11c434f869e0d2c1cf48c58b7e1dfc47a86c30d6e1f8c3df83850d1223142b249898a3e4a3a4bec69127b125b694189b292cb4f2c2ee81b68c7b18f431d87de92c7005c0098152897b0a7c25e932b0c69257e83181591e911c761b6871c83eb06040fa493d8b7a25b249dc46309110cce21f83328803194c20041998b6a0662012c01700490b6e2da82da8977013c25d47898b861e22494c1e5177d0fd61c583f4924b00047224269875609a20f8c1c503e11aee05c86ba85430f34150458b8f9e162a1ccc399287d0dce1b9935e84130f64104489d992e44ea38ec3d90e3907d628481f48e671bac39948398e56463a3d9c3a32a691c3e1d98d008c970db432541e98c7607a236cc3bf11391a0e1ee86828c831474448432790721c3c19386408cbb1f3ca80453987c20e7a1a9c53912790cde19b83531512201c0e68a7c86a72024406837105122b6219bc61d0c2e18443108ae51506202c0e68ad285630f24a81936e84e30d849ee40bf815202fa063c0c7084901b62e7806c84c30eb49c541e3819e06262799219291d031e4818288817f2254067923c80572b64013c1cd0056175c32e80190392009c144893b07060edc0c480bf140a0b04578880315ca4f2c55a80c7260602b40f18a6306ca3f349ee82611f4d078e0e581cf0f560d520c4c289039a24ec1db838300560b040c487ff140d062614481cd12760e0c01585d70cba1ffc40482c103122baa0e6c371051102fe1e483cb078a27a457886d914c500ae0db80bf204202fc1f1862105121f443088617039e06043a180c9004200ac13893610562030a05fc01900420a2405f835f039a078c4018ae50d2a4cfc04987872919078e3ff81cd851202fc1af893b076e0e0c32e81cb004200ac0e78af1140e0d945348353029e17744e181898d2a537c1718a291322519c35993cb157102fe144865d074e185c0e58021005618840e781e30f1a1ed41b6893b07060edc1a9814f0bba02fc5788a07039a3fdc42c88431322221c45b82d3279206ac4e18379078e34045148189157107360538990817f00ac010814f051224ec1db87ff15921744502865d05121ffc1e5893b076e0e0c0e58019039a009c4b180bf131a3eec9e481ab116a3e344a887ed0dc60a7c1618a2483c70a241b881e2840f0f14103910483c700ac010828903c6054c32e893b076e0cdc56487ff159d0cde1d381cb03921ecc5788a69140e1f2c2d983c5027a42fc845909b066e24941f382c5018524960bb88b5116e1504421825b03211ece3ff8a630f2604f485f41e383960db40f183588cbb26e43d9865c90bf) (ReplayFast.packedGroup 6 0x2a12417c327105e1d7a474ca3b205227f23c5c7ff15b50c9e3af832701fe43bc4748933151629fc53c88070f1524ce07f893315b62b2c872880d15cd23de47b8abe92cf202456a48f7901223da499c0ff1266202c55f4933901203fc40588f7a1ca2b52474c75f21de2bcc07f8ae110db202c54848698a4a051409193fe8ebf0c9c4d789a301fe26c4402880d137e43944db45538ffe2b82193c32701fe0702193c8e9064e04f435d8553149643bc54587fd0c162a422a9c13d0aa62034405875f21de182c3c4475f94a6297c0168a648aa716a42e583e907de0fac1f6855309e217c4483890911e223842a884910f1a1aa49178fef0f121d7c3fe8a908f13202c4028af28d7703fc0df432791d20c9c07f81bf0d76202c406880521de2b9c8108af286e70dcc19e46bba1de2a2c3fe8807152240845424553a1de263c4058976864f0c9c4d18553100a26fa2a9c9a3101626ec4ca880d245e1aec4db432787d60fbc2e5855311f221a40bc8961034e4dbc1bd886d0b5216ac4d181a707a624cc5458a4b142629d41e08789064d23a607f89b1105e2b8407f88e913c223ce4c280ff20420272474c0ff0ba623dc47c8869130a509c9338a1c905f03fc8778adb01fe1ffc53f475f9fde2a2a107c805151507d6478878d0aa103fe07f88e9139a03fc4bb85b5041e2a441478a6f0ebe13b427c8a7503ea2a123afc0ff051e29bc4178a790ae625dc1078a910b6a1d7c53a850727c523a641780ff14f2174c1078a91051e29bc2b988e391ee23e443492b507a6499c50944d587de0fac26a48db8852024a417c0ff12ee20bc1078a91051e29bc04585b527c6143c1b49267150a292c50982d100ca217601489cc80cb0f3409c80cf00c920be07f85d709ce20bc7ca8a74905f03fc1078a91051e29bc275878ba1ca2a12107c0ff051e29bc9d18a75041e13b44bb420f81fe25dc07f93a314ea1f3410789a3036a27340bc85d50b7603fc4d990ef150a20bc545420f81fe0fa41f685b1041e02a454584930b7223a442e89b30f151d7e07f828f14de0fa41f681b5134616c4054875f11c6124a417c3e907de0fb42d7882e841f0fa41f6820e905f1ab4417486d87de0fac47946c98bae4d2a18ac6c928f639343a9877506a503fe4d680fe84f320cc0f7c77f10d903fe0f78279062a03fc9d189d6862b03fc9d18967101243bc55b427983de0c549d180ff051e2a5413c8573155600a44018aba84f303fc1478a95011613e416c827911b606d42fa89ab014e27e4401880915761b6455b48db87d20fac4bc431583de25bc07f93a512fd07be07f93a3156503fe14780ff062a176c46d8a9f03de2634273898b108a06d49338a5f13ce288c3fc81390116033c166806580ca04124c6c5bb27c525e67b591d7282246fa0f7c0ff11b60a3c0f78a9e91b70c5487288da92e7103c16d48db862a0a3c2fcc5db0dfa22ac287939d0bee3e2c33a90de862b16d49db80ff062a143c576431591b60c522ccc5b50bee16643bf88f52a9617e429d48db8a1e236c27387cd12e603fc1f783ed0a1e279c0bc85d528d243bc47a83bf136e1aa450185b1015a41224b9c5b501fe17645368aed0ffe2b9a46dc28f01fe2a7c0da81ee907f1c049d347f9878e0f244e044d58ff213520f7c9b7131613b40f7475f87d20fac04584568c872b2c4b089ea84f3022c1f483eb020e115c46d883e81ff200c07f89731012190c3af8af30bb6211453283c90272499c513898f0116033c032827891c7236c471475fa1de1d7a321c8090ebe16ec07f828f154e2a8c1e090ed11fa272c92e8643149e285416794a30dbe28cc0e58a9a92e70a3c4bc49618ba623dc40d95388ebf12e407fc28f07d203fc4b9898d0b7206d44d3896112f20b640458803137e1b644cb86b101561d7a4bcc4eb09e625e24c6c80912e603fc4d04973938e03fc877899481ff263407f896f9006264a07fc98d133e25bc1f180fe92df20244cc89ea81ff176c3fa8809131a263c2dc87a523f225cc07f896e933f0a3c275897893330a3c4e984eb120604244e289c901ff0f1407f49679012200c4b38ab71576176c4818109146e294c4cc8aab133705541604999839623ec167878d224e28624b3c80307920a3c4b38af3137e2a9c275890301fe291a4b3c28f1332259c55184eb03de263a4b3c5b9139e07bc4b340ff8b620fa41f6891112d6216439580fe92d70e9c1b393ef1221259e93388d112d61ba41f9896693330f244dd85b9120604244cd899f07460d844b082d924ce23441f389990dd222dc4cb888501561ac480149cf89ce4eda4e5c3e1001d271e40489ea93871e344dac13d0f6526860da89ba932316e42fb498d89e607ba4c1c6a90e990cbe177832e8643175c19048f38ff223cc2a9497191ca12623c5c1770f9a25c40c682610ba204645188a790f16550a4bac3c1001d07be1f483ed291e16c40f7497187d20fbc1f685b1015222c442988df291e124c2798a8492cb16ec41a495382f20fbc1f6858f10d2069a499c2ab034e0f2454848ff8f464c8a47ec3dd001d23de1f783eb0276154a462c5e31bd5230603d8b88915f52c4083487d87961f3412283a512a5083617281dd0419207e488944712291fe61f683ef115d1f9e28392848f5b1af406347998d26144c23b407d80fa44aa3bbc5b90fcd1dce5e48bcb0ff6)) (q (ReplayFast.packedGroup 6 0x8163fe880b1abd07d6366857c83d707ac2488b610b0e081416281f516760c5424881eb02122d5c5b083c516520b9c1d2824505122e0c3e5838116920bac1b083e7116a0dec2a04381892207ac18a820503ea0b9c1448b8316762ca41228b61074a0b140848b57078a0dc41c08151162e0d9409c874907ce22d444f86fd115642f43c6829f067d0a267f782890e7a1e842014205892207ac0fa8b3b040a2ca42c38b60841b2184431880f1146545a0fac31516c212440f585db03ea0f844ba8b82840b2d8424881eb02122d5c1028b4906c20bac1d18315078a0b1c1f388b7110a22641068b830f96543c1bdc17906f508361d190ed1fde1da4354830b0aa643aa102c31516c212440f581090bb6528c5c181f510122cec5c08683058e2ca4a38869506e24fdc106820508051a0e18a849103d604245ab8b61036a2c5c09c815106ca0dc4850461d877e003a18acb61092207ac18a85878b0e2e044048b830b720cc228ac20d0f8d0c565b08b03092207ac0848b57078a176c5948315058a14545a4836127ba2ddc9e58b8105ce20241f090950e0a2e0c3fa947b0b011456594831516c212440f585db12062e0c0fa82e7036e0e0681081ea862b2c0c24881eb02122d5c5b083c50bb60c545a4836107022cec0fa83e1125a42543828b830fea2e042c082d528f64f745bb438196c212440f5810916ae0d8417583a702ee0f14163824527ba0f9c5bb88b5116e150442187cb0afe54ac5c1811913520d0218acb03036e2d840f584910bb6240c5c181f516760b1c4048b8102122d5c1e283e3019217f4a2986f70d1a0d949ee8b770a2a07343ab41eb970a18745c1849103d638f45c0880316c107ae5c2861d170612445948b6110062e043418b030f162cec1c08b170baa0b8c18a81eb16ee2d5c39793cc83d707ac24843158a2a0c521c0c1770c3a2e0c24889031692200c5c083cb16520e943e68789058a0f940f58b5705d655045bb85b1279a25ec97641eb8d2a240c0fe836f04720e040258e4d0d8607aa3c5cb030c3a2e0c2488b6112062d244018b8107960b1c0db8789892217741b393dd27962dda341cb850c3a43bc5c1461d8ff62e042c3c9ad09232dfc2488b830b0e18745c24643a9e20fae2f283ea8c3b2d8440681c91701161e5bf880516c112465bf880b16c10fbe2c3877a87db0de4a04885487d71fd43cd861c86f706d458b434b87be49b2088c2c30696044403f815286632344374432791561bf43cd88d10aca19ec346874c841f15ac8414129824a04a20fac809211e2e0207fc32703ea083c07f85ad02ee0fbc1f68a910f9a17343fe886d11622a2c429820f0b7e55041988a75279a27d2193c1f501fe083c193880706f60b042af87a315160e341f08a1311a2193453a83f313ea53c437483e98dbe3034375437b81fe0c9c40381f507d20dec53c89cd11c60fac53c43e9841e03fc2d683e907da2a2c32185bf11ea1a0c36c86a914ea27d4ab084908c8703fc277864d14e90fae2b880fe86f703fc2e585cf10ba29e2193c3eb06f607d481090e5115629e44e6878d064d0fae0fa8a84864f03fc2e583ef07d60c9a1bdd41f06f5135632587c10d1a505c063437b949607d607f880b100a20340fa83c9078a0dec3c489eb0c1629921bdc3c5078e0f241bd84d50c86297c30589e68c870f141e383c90c8627249d78a0e8c87182c3d293890ff1135610780ff0b5a05dc1f483ef07da2bb44f78a2b14d6547c56885cb0b7e23d4aa088b106621aa455d88df11ee28220fac0ff101a201440581f486ff1f8c2c988fe83eb03fc3c584d503ea0dfc56583650ae22994305864289ab083c07f85ad07d20fb45798aed0b7e23d4903954106621aa45238abb1412448c056897110b10dfe10780ff0b5a05dc1f783eb03ea2b2c2b885cb0c8648bc305878d14ca154426a813d11f20dfc454833c83eb03fc10783ef07d607249038ac5148215c44b0912313ce214c0fa922e8f171e2c160838328d24394573478b95e62bb435dc8f50e121b0c35b84998f4e1e7406340ff81fe29fc35d8ae109321e2a128c2510c5d126607f8499155e29fc35d8ae11006550456a449981fe29fc35d8ae10932200c56a449981fe29fc35d8ae10f16083c2d880ff07d20fb4474885911ca259c4fe80ad11e612624b3c3bf28d123a610785b101fe24449e688e891ef02b424c48f38d5223d235dc0ff0d762b6c0e48ad514fe51a41df89fd05aa16fc8fc8a3b11ee2afc47989e1039625da479c0ff11e5254e23c942491ef03fc3d185e10fea0e0c35d946915b5206e378859a8d771aec07f8a7f2042259a35dc0ff13c229fc35d85d311ed1aee07f8a7f0792083c2d987cb12a62024a0f8ad514b243940a08abe8aa7028408c8316841f083c07f881b15b61aec4f08a7f10122b544bc80c90aa525e607f86fd0aa525dea0f8a5892df15248de49338bc60ac40d9481b81fe083c87789b0864f05049b7881b0aad083e10783270aea15c44d389af0a3a24cc47f89be9267083c40289a290db2014499482f816e02ec017475f885254da107c75f064e083c8778af30aea15c4551885f1595083e3af90ef041d1d7e3fe83270d7615d42b8875f13de274c42f89da8ebf1ff443683270aea15c48108807153e217c56246bb83421aea193c327105e1ff4193882f041e43bc3af49339002) (q (ReplayFast.packedGroup 6 0x13ec2788d528aa7171c3d386e8865f0db4197449b8d4e031a248c6d30d82031a23ec47d0329100e12582df05010f76000944c87030e341b8947e86fb0f2c1bac3d520590c4e2918566861b0d941b38ce0832f092c16f819685eb012418b4197877a065a05cce0f2a6d02d605a80b8854301dc8b04271984e1ff4612426185020a1431d8604841f1fa4400820b29322d920a4c60f02920ac42b585528417082c40582f484172da43fe8b6683cf171c18941e3824a083c0ca40898da226b404441d586ce047ca57408981124e8c368408981121b4401581eb03aa078c6c092671b360f2c4818d0321de2f842d8896b12ce100a0f1c02b0da202240ea90ef03d600ac93385b9106a0b640f38d850796078a0f3c2d910062f946ba80a90b0e523a0eac0890da200ac0f583dd03aa360466490ef17c216c41e3890312d6340a0eac1d500561b440f5808907ba330c1e3849b03c7240c67c8bd9074e047c1b383e7116e1dfc4218eef0702062a0eac089100607ac04483dd093613cc0f381d517ca33340f18c3c83ab02243c5802b0da2240c0f583dd093616e4084833105ce03141c08dd5041607545d78c95189e09c465041d583aa033c0c48bb717460a845de420b8e922e5a0f3c02b0da2240c0f583dd0112082c0f38be51a0e16c44b5420b80561b440f583dd0b7203241f186d902120fac17380c507021df43488fc11c9a3f1428594db098e43dc4b192c71f7e3ef41bb8efa811300ac04480eba1de06da044c0891a9e1b4401581eb01d20f7c0da8bc50152356c2dc890319ce098442c88410922100c93a870d0dd102260f58d5b1a9e13cc01586d10b720f746578591184202245e285b107e61dec63486a901d502266ad8d4f1842033c1e984f30b720f042be8d5f0baa510c372904704164ea4430886510ce0dd41be80a101122264446881d12b649743f18903062e0a943f686a90ed2339c08c873706160c34316808b1c9d15f62dc8d5b1a9e30841e088fd0afa34622c8cd5b00561b446a781eb07ba16445e280a91206339c1308859108212462dc8683092116460da86d085db2214a6390ea82f705ec176887c87331bfc2cd908f0b224e243d0879b0732073e0e787e48e8753c42c046d18382126e877802a873316043f940b9817200ba0eac3a707462eda0e9c1d303aa0e62189c74307c20f040bf87cf2946126c8768fef0eea1df4057862101ae4c7c18982fb293e0c5a24dc3c121da51ec24d87750da11d0ea7886e9163a1b4631087a10fe518963cd86208253148409442538586094c36d46078da21afc0634289851220344028d9a8807100c16982d71ab5100e63482d919050f761ee8caf05b233221eec2cd05a2356a05fc4f1017d0a8612280cf078e0d84150943083cf0f2c0f343998f32181a1c0c381015602a45d1438198fa029c5ec4373900e0272032c0cb036500ae3fc802b024607ac6ae8065058a0b641668d990e7a332a032c02b1aba048c0328ccb24ce367440189ad1b3101960158065187607ac6ae812306e63674401896d1b310dce06783c906e60f7469a83650272038e07181a30f1a219490e8403111a22d4371838086e7033c2ff878d01c6042469a40e387920d9409c81a310ca218c90e888d114622d41b94065805607ac6ae8d83024601941cc8be3074e523c05485b110b2210c42088b70d6a35cc9338d9d0796200c4b583e71b3234141af83650a2e1a4ca2b8d350c4a0b8c0714065824617740c0802b03d635746c18ccb078e0e645f183a7291e02a42d88859108625ac42088b71a0a1ad41f38d7306be0d942858d350d2e0f6c08482ef0bee52343e38a991b3a165c3c287a910061d0c0638d99190a1bcc4c18026805700ac032812324ce26b43cb48138fa64a72015c02b0ff34e8c09141f1830e06da07fc0ff03e1181e07f86068f8303fc9c9479981fe20523c4c0ff102500ae09189ad00550936126862e805701940f581230f1200aa3cbc8090ffe366a3c5c3c9078e300a3c4c80907523604664948f078e0b3442187ff116e366c1f3810906ca34ca015c78910120ea461c8cc907a6033c3ff82cd1b36042401589288f1306d44048be08ef702a40d4473d8a1e1cf23a4cc0318720fcc5fa466d8d5a19b239ec7010f2d019609189ad00c91cbe16482450e1d1ad604595128b0f2164420868280cb048c032858717891a0e04594ce8b0f356c0f585872746353a2c3c5b3296602a427986ad10a621643fd921d108223946af8497092a04242c183f91a32499c3bd8caf18420b44064922f020e1c0c2c0808701161a446a2850b08ed082e91e820a80cb048c4d683990246356c03287fb24ce357a032cd5b03d630842dd8caf0ff6357c2ed81091a3215f46a780651a8a14442fb406585a2022c27c80648afb0b4427980650116124641a8d448353033c081883b107a487447088cf03510e660da812286a7101c3cc4123824636540f581bf013a35643ff90211b2d0bc61ed8fb9073218bc2d1839b2969079e1e38ccc824712440df820520420c5208bc2e104960ef41ef81810d6a40dc0f38353057e1944091946f05e2168408b4491837e3574248880d1b310e6631783990aa71204a5a449381420fe424944919aba20148108d9c870352ac153437b859a0f1c122940727910c56403880b1ab50a266af88011ab5040608382990201) (ReplayFast.packedGroup 6 0x1e0e5e587fd17990dfe09c83cf06fd1dee3598da48ec74f3405694dc806f18b422080368e931ab43588bf88e7b1ab43588c628d771dd406342ed960a4f3459541bb919a2c240568b2e80db01b40dd82ed101a20144058d8d21ca36422bec80d0af90bb635d82ec813f15ac04f466d8b5e19b20f4c37103d11c0e2eb888284bf167c12f406d890601b237ec95b12e107d617281f487bb05fca8c4399875a1e0a18ec31d07b9079e1cc81e68df70b8c39e46e78fa62622274c3d109d11b7e1c08da086e71c4c1b94651817e022230bc45f2821162e125876285370d8414d425f8b2a097a13fc27f0c2d13a609e896889330f7c32843298ba60ca21f4c5ad0be10bb603681bb100a20344cd8d8e80db01b427784f109d206ec402880b09320bb4872944085db32f46be8d7b078e0fa41b482ed18ee349c87682c706ca4f745e94499893206ec036885f100a13ee27888e289eb0f1c1e583c9180d06ee03681bb09f6162c6a184f51aa6439417c458b80da13ec0dd84e909de352c6a490e50ffa353227dc5eb037e01b424c80290b150dfe08f938083771aec0dd897b00da13ec1bf458b89f625ec1bfc4ef16c906ee01481bb00da0b041c1858b1aa613a41bf8d488b170b041c184f509de350c1bfc2ed06fd126628e85df0842143434993232a3611bc20484990c3e4852036c06d272d0bb63be86de837717ac37e881b0bc220dca9987af0706162c0dd406d89c202fc014820b05da0cb40a593ad0f56032c37d806d100a202c1978d7f19b232441b3808b078e0b3445e93c880db138401484df09c200a417c820b05da4eb40658381017e01b43fe873318e101b66b58c6f0b9a0b2403646d39aaa2d9c6378d4b059202ac35a46418bd6392a2e3c0ad164516361ba8cee865f344c1978d4089bf32d43fe8cb686eb200467542ed86ea0bb405f85eb21ca137c4b087fd0b1a0b242128cb48b1b02fc1ba82ed21ca137c4b087fd0bd6163226fc37505da17ac2e386e70b9a1ff43a4842500db02ac2d485df196a01b46128703108224342f885751a96108428686930c82546c23786d3028a1024307861f09bd1c0e08386b5010e1c0c6a5474985da0dd42f581c121ca43bc17c46e7a1ca32dc6ab824501561b9c41e8843110a443c3978bcd1ad6528c7f78cef0d520eac13646e7a1ca041c35a80870e0635322e3d0e5017e17ac63887fd0b1b1094637437585da02fc8729011100a202c1ba84e18bd610921bad0e51b2232446a082d3074a02ac1b283e71176210408386b50e910bb605f82ed12e217ac2cd897912f616a427087cd10020dd46368cb31a3a02ac12281c11fde43b4354878119d60bac1d5858c89c31f3c05f92130bbe17ac6b48cb718e20fcc0368bcd184e3fbc87683c10b8e02bc3c087750dce1034350869d09c21dec2d2497b9aa620046ab49798bd6166c1c040c381860702176c0bf12b617ac2cd9011070220344028c8f1b1e335c69f80ab06ca4f249ee88b705da2faa3bdc1b10ef525de64786ad192125c64b88cb305ae31224b8c2d1059231b24b0d4d9196d256e16c92a905a6314a17ad3c7008e0bd211cc2391f3a08fa47fc31b2a6e0c6c97a48f78faa4982479c0b503264232474c28b27a60a0a471cb8f09de2df246fc7d919a9236e1279448919f023c0ca45bf8f9e16fc0fd41df83be459a455c51d244e024c03980771bd5224611d850324f121f6254828490db02a45f4485d8fa612441fa48559c1a367c0b581691e19191e3228646902b18247fd47f99e76058c78d47f3a8b648ea3f2c82b0e8d1e9e82e915d02b642a2323c6030dad0a1e143864705011dee2d094f3073d027e01780b5013d052644888db2a6d02fe2f580bf0ef605249cb478385d6047ca8341498292243a33dccef0ffa33b20a4c149017d0be66aa87fd1aad05269e887830cf61e7493582f9071a05223c1c5c10a3a1b1c3c1853b0a6e064c204828b294d1e2e22a84491ea11dee7cf81c08abf0f242af474fa91e210c45b8fb08e9335fc0438703884252922afc2cd0e9102fe05f86710abe2d9440083e916d1157e4068805171e0fa6160838d0abe1e8c1f446718ce22d944038b668ce320344058b8c87031dec40688051016369205fc0bf0daa17ac1c0859b0ef50e0605f86d5101a20144058da506d200a487182c11a7a310c66a83c3059a22541c0921d1a1e22d41d194f6817f02fc28e85eb12ce1dec2f080290f460b042af8563071a0e44338926b0e06031c0de86a28e071e0c34887be817f202c402880d12ce369401487030e9e02fa381c0290e0602fa3bdc77b0ffa20046b3477b9ad2201c6b5474f9016201440683812946369205fd2670f460b042af838d017e0fa6a7883e9066102fe5f48cd51b1a310c16680be8e9350f444a470386d2499c46882c10abe07941e187030dce33546878c43059a22541d195028dff051417d46e5979a35aca1d8ff68c37186c6a646d388de013423a43818bbe513c3d188370fea0e0437546d185ca5322365c3c5078e2cca360c0730ad11a9e34887c88cf7010c33d46898a3a4552341c69129fd1976125865c89b711e428484da873b1b2ca78839d0eea19ec30f868905ca1d3a30dc7fd1a95181606483e329b514e63e8824b0a7101e603c92768b3700a40df41498292186a2c8c2d9059a30122c3c0cf195915f64058d8c89f7)))) (q (q (ReplayFast.packedGroup 6 0x15fc132825b04d109264479318815b05dc1d2811f015909062408932832322d42c286a4815b16c4056819110ae226c42d836105d60c2412c93dc83c31a440f08240823b093ca4d40ff876a1f2c175811d0ed60c143b6880f0676092407f43bf85aa4f72198d4f1077e23443218331071a12ac95886bb0fc112ae2c986bf0c0e1f743a1876689330eec00742f787b207f41b7833705ed125e2da853a89271a343638756878712fc2ae4183830612621dcd1c123de112c7b643b389920af21d5d52f055a20c21cec17f077a14e206bc3b701ad009608680250771043610780dc80db0374012806d073a0eac2b883b30b5a507c1dc83c3101a34bc09e810d240e33ea1e1c5ad0ae2345c09e810d240e33921dcc57d1aaa201c6a943b3978620345ed43ab9a9e20346c0439d9cae408406e410d9222215c4258395021a345a1cac36304cf099c48843578af648b217cc6370e390a2609e813b1829081630486f70de9037648790ef004a03746c8880b1aad037648790ef100a0be4012c06d0b520094405880d01ba0a244879397245e0acc3c68d990c16172c2b881e506ca04f41ab85f1120e2424485889f11e2238442589010aaa05c468785890a3604641dc820486af0acc1ab42898bd60a2436f90ef0bd61b7c406880517d60e549038d10872b20142b885cb09f60fc21aec36707460f9a06ec4e1041e0372194c36505e50c561b894e485e70e941e3835c81bb0e540128805101603740368d9d05e6311c2b885cb0b5217c448988210652233418a8cd90096238c1054315804a01b406e8805101636741798c47065223341d285710b52172c2f8891310420f1c163831507cd0ca6402880b1b3a15c42d485cb0be2244c410890b10960c543b88cd9078e02fc6a0813d04160b34a4b83e71afe0e8c172850d1a260dc48ad431586ce0d9468992a71a810bce2d4839506510376012806d01ba408472b40dd9016201406e8d9c821b0d9c08640dd900a217c1ca83a70ae2172c2d485f11212210c9c5820a804b243c877806d004a0c542f586df05e6182c06e88071a3e04f44878357245e1e342b885cb019217a40c085a90be2241c44f88f10aaa146c2e086a30b02499c65a83cd122a33b41b6c12d0335037601282f3121e0d5c036831501ba31b46b386b3030e17ac36f860b125204f4917878d0ae2172c2d485f1120e242447888e10aaa162424b80ab0ce103760368025062a243c0c385eb0dbe0bcc3058929027a0324917866f0f1a15c42e585e90fa206042d483bd0ce213c42f889071212242c47888e1109615542c4851b0b82169435184d10b02192c9b0869103c2037408c894326a605c41af823c863b2f244038bca85e7395c877831d004a16a40368315064a15c409d836d09de201c17983d324ce32d21b6c025063a0c940368315027615c42d4941f1a3a0f3c179835789e219c219fd26719310c96611880718490c5618a8d5c863b00941c082bfa1de395a133c11f06ad0096012820fa0424e5a102c78701b9054e32587be822f04f409d8c10804b16a40368117121e4e5c8898267294623341028571041613c405585f1120e2424478888511c225241b892a7057e35ac1d986b30fb6083c3b4935d0e020b8c012899d02a50afe2b883b90b521ff468f813d0f2615542c4851b0f0e04b406e426780da045c487911304ce022487785710b52233433d820b075613c405585f1120e2424485889f110a212c15f8d6b1a421acc09e8363041e525c38082e326c6353215fc7fd09d2347a133c90f21de01b408b9397011215c488985a9119a19ec1d5820b09e202ac2f8890712122434445888510821a541b7804b04ce35ac359820e84cf082c46684f101561ff465a86d307aa0b24122850d04ce041c13681d1010e1aa411e894d0e99083e65b89612139045e4b382bf00da444c102820f063a0c9408b8cee864b15c42d4820b09e217c4485884b017e348409e8363292e05cc6a6808705ca4d8c28694a509ae3fa218ec20f00da08142b891130f061b94105884309e224241f4420f80da0afc10291130ffa0c741078ced022f045c953869506e21452107c20f0ffa15c42d484f10be2241c44f84e9017e347a18ec7fd0ae21e0c19f8ced16ce13c41f48909108606343c382ef82320362048c3b703020f6c1b682ef1f0e12ac192948128fe0c7419b8090867f15c41ca83f0840b08146ae42e1827a207a15fc39d00da16a42f582bf024615c41388d6b02760f5c24942bf80da54ec2d485eb0ffa048c2b8827109b20f0c1e98cb704960b843808b69067e0afa26cc13b0ae216a4249c2f3072b13c4105433f819613c47ff85f085e30d9419f42cb859e0b345c642518dfa0b2a126c2cf174d050e09e813b161d03762e0819f092614fa06bc1dd08050246126809080970dbc17181fd0096037426c8251072902fe9e885c105e206ac07280df0c1e065471040af91ea1c2436186b7066d01b60a1806d272e0f7c0c085eb017e25c43e7935d2a3e07040a290ed1fde0f043be87810eea02bc0fc80d692e300a436f49698ac21efa4adc2e32911050e0a1806c91c735041b290e6919b2334638880b1921233640287fd18dd22f6021864a9107180c36d485f8f06202c5f6483da93a031a41bc805101a2e3a40dcbf70d66310a400c1fd04791ebe0ca819e84e309c4402880b188d) (ReplayFast.packedGroup 6 0x48c0bc83d50b9a0374164817f041e0eac27b808b0aea03cc13885090bce0c5437394d1253e1d040e680cb0822010c08280891076210444588f1121a4c642f887eb0af615420bcc90f024607d41648d6b02f209c46b585ab01ba05fc10783ab09ee022c28485e7062a1b9c88394d1039a032c021810501122104486820a841f1a4c2898353080e04a42378077105e4ae423e941482f316ac09180dd048a0b240bc85cf0b7a22541248861243a1b8c27789070d52534427385130be215d41d5420da95a04e48b1420b8b9613dc2b785f083eb048c06e83290416048e09185eb03ea0afa091d2670bd6083c9cb8971011248bc3c6860b0ce2048c106880d059a26d4192420d841e048c2f5939712e202242b885cb245e1e343058181004a0bf414b820d0b8a0acc4038d1f06e604f41e6851b0d0a2452159c5eb041e4e5c4b880890ae2172c917878d0c1600943388d671a3a16ac09e8363079a245445388e7109e17c40b9949709ce021c9a485ec8247048c1594249912a033c1e982488b5301cc0a7458d82f216a21f8c5710b960fc2132c2eb079e0992278c3a309e1157e16689b489e30d9c2af44df8a12137a0d7c3a3035d12ce19984b287770eec06e4325904a347218ec82312290a5e19285710b5a17ac65a858d072a0a5c18e8d1e864b15c42d685eb100e202c6598ceb072a0a5c68e831d89e20c92106c31d101a202c5f440d981b219ea0e5d36f028205e41d181cb06c20bac1064395827a0e522f6cd49100e352a2c6cced100e33aa1ddc3bb0b190df61be8cb7079a348218ac50906291666aa0859885ef183417b418985b206222dec3c90b7908163098204824f060432e4115822a049a106c3cd041905ee163817a83c74f440f1426380820be207bc0f71e66098c7d740f7a26603dc8c145e9a28e471c72490c28bcb1abc6c845c3905e254a2dec3d707a632da2d4c2eb11664dba17dc1bb16f9093612682fa8b0b25dc640457fa73e19cca5b440b8ef215fa199c5eb066606fa1d5c61b101620146bf4333a40e009417e802d290e0eec06482fd005a0f7ca29862108161e1c2f5940d0a790b7642f88050f050ab6a9783ab055a0ccc16e457f8f0a1884064457d887647722aacf7b1e42153c7af453f80fe08ea291c9270a461c6438f91fa8a47480c39491fc8a2b47342a790c289c7183430487b486330c6479043738fa21794271432586e6203419244fb85924c6226fc1cd0e990dd604c802e86e70c944058c42805b00b49cb432f865e137a17dcb9905aa2ec2159ccb5100e32ca093c76505f501b605480a718ad00b6093806d005a243c2f582b3168633b4810837319d50db636a80dc805b049c0368cef06ea17ac0e080dd005a19ea093c1270bd607041f1836d07d50fa6187823c87770e042e183e8824f037409383bb0b8652441f4412781ba01b4320818107021e0c6eb85e70a120c54a6684fb0356049a27dc60f299913762848479062a24f488384db00fa1d42259c80d1101048e406812287d347e41c0432f900a202c66c43158df211e4373861f039a102c259424d858e093214ac3a5058e535a0fac2b3038105c601680dc8247202c66a410d8f3e505a06cc8051016344a036c80d00d9030e3c3812d01b101b603680c3021a182c41b410d8c160434402820b052a2d3a061c06d101617ac06184f1100a182c688829501b9030e2f5810d0a2a182c1968805065e344c30588050bd6048c0b889091086030a0b8c5710b96201408684790a12179c3058181254e14fc5f68d7f09ee0fa2061d2a70f0e2fb4048910f119901b640580c302e22e345a583bb0f0220dc876890500d905c626e810d0d9617ac59f8b5b169a0d941058029245e048c0e0878d0ae204f40fa8847116a05c4179811928962cb20fac89f067a0ba418a40c3901617ac0fa84fb1a1e20140618d1089f713ec3c091f921da170c03644fb830217ac0128d3d19aa0f1416686df12e248bc3e885e902461e342e585710aaa146c94741f583ea201427d84dd193513ee0868295204233620fac80503ea148c26ec10d065317ac28a41f5878e043414a84dd1216244c4258821065240842b888051a820d9409e93c9292e23340fa8d7e865320140448651005223341948d4089bb043416683c709ba408427d455586ca04f42aa88f9104222a492144fb8ae20a5440282cd1a820d9409e857d0b5a17b442f84fb285e022ca4b80a1115d15f62b885cb052a20140c085f109ce13dc2f384791afe14fe34987870b7a101ca2e87bf08de1ae436281f289bb0a5440280890ca2513c2f18029119a35041d2836507ce22dc421910f10be21a46eb85090c1e1374883931d0d8a1bb2291d0211a25145601681c089f735fca0c8bec89bb17142f184790c1e4e3c26e8429105d0a460bc8139041a068c1498291201513c630586de89df0ebc3e5894911490fde1e483f689b313646a343b189a20ec226ccd790ffe35da268c4d10f160ee2268c443089e11447aa44ab9eda48ac21e8f5c87633f2c7b5435780ae103a1a1c34306ae05a40b58f1486af41ec0b28f76868746b483281671e990c2e4b186e08263004c0984309870a2462182c3b10ec50b863c682e084d3047c0b8826706ae211a132c14106864dba12cc3c5074a0f9c12c88b684b7148c311425982ee047c17588991086063c0c583090616)) (q (ReplayFast.packedGroup 6 0x2d643ff840a852304b41b383c905e22e341d787cb05d61ffc5c790e3167a0a440c8440b86d22e3a178c1a101d504b6096833e849b4e8c5bc412d8d7e240c5c68b65034206dc94187ff285e04b43c38b8f0a7a4f8c82193f283df042435f411b96e232f41668d4881fb451c8e5829f203903e67bb8f31053e3c22051c5111321002664184b917ee002430d8c6d03de186c0da861b18da0cfc1b38109191e003c3ff811f191a2caca34877f070a0dbc61f948d18ee15cc045803ba0c64eac7a4400989722fdc30d824d18da12e45fb8c830012214c421889f116e318430683c5074e186c09e8365122a0f9c19f8251120632341b887ff191e0ec420586a6801331841e283a70c3612e45fb8c8300123234481833f0c1a04f41b2811f122a26d40c588a7165603e4427816c801348c4004811f067d00269188ff70076046463083c5074e12e45fb8c830ab231fc3c394130a7a31dc1fc8b2b027a0d9408d85730116028ca4b8847109a212c44f88dd11720f9c95480fd0c1a115c00482f08c1b1e343c9922f191d15660c394b305d912e614d84b883df240c0f78c8c853731b4595861b0a2e323c0848c6101c60a6a28bd0ef0ffe323214dd26718a509360da800e83df0424911417986de1f0a007cb9f001e2eac369860d049a2e4c2ee85b50bee1b540078bab03de2e8c57b829b015e145c5ce8ba10ae605e214dcb9f001e0a6c5d542fd8d92156446241ef8cde2ea428e86df0c1a16e436a82fd03dd1b7e419860c8cdf19bc5cf46d58c1a2e7c0078bab1736240c369466f801e1ffc5d5400f973e09345c983e3001e2ea440486d4801f18340848b9d078a09345c98029174604f4917878d07c616e4481800f17360e8448a88a31172073c5d38af70bfb0f141b28986839f48bc3cd80c90cde073c2fe46d5a8c62e9a1ebc1150b4909361268b9e834f17541eb9163034d093636f8ba7049a200c5d5429b90062e9a126c6df174e18342ed88450daa2e745d190e3173209340c88b9b120620245d44191827205c40c8829a8dbf26b430646d5974e18342ed8845173a0f3c2e99539243a22d44048ba912062e6c1f7835d0f1a0ee412646d38ffe2ea2368c107242e062a366c4f32a450c66366831902d605a478546cd9e3a42e40b3903c8bcb06ec0538bde8b0b161436686b10bc91b363bd8d8e8d6b1d245f986af186d190e40d8c348c1704ec09e8c16817f02fc0e0439d9c963e7c305433f99d60e746078643169606d45dc86d119f6523c42c884101520cfc68785b912ce316416986b5106a33d219fcceb16961b3466f839d181e190c1d483c506ca06d45dc86d119f6523c3ff88431a2222dc1f382cd067d1b469d186428d9b190c0848d110ffe33aa1cec39d0971009601287268d970094a8846c7804a5252252c02509491b16012925e8d87009466844ff804a13fa35fc025170d1aee0128d888d7300945f346b7804a2d8a2bbc0250aed1ace0128cdc8d4b009469246a3804a346a349c0251a711a3e0128d3a8d1b00946ac4685804a3652341c025185519ee0128d628ce300946a8465d804a351a328c02519d1190e0128d088c8300946854625804a3432310c0251911187e0128c6a8c370094643460d804a2e92305c025178d181e0128bd089fb009427e45f1804a2e222f6c025196117ae0128d868b9f009462045cd804a35922e5c0251b1516b60128da28b5700945c5457b804a334a2bac0251af115c60128b6e8adf009467943c186da48821cec39d1a2233ac3ff90ef1a1d0e760128d0919d60e741e089cb11fa326466f8b4b01c70d9409c83c9059a033c071439d873a2d2a2b5c78d07710e760128d0919d6042466f83651a1e0ea42dd856b1a060fdc13882d3193231641ce83b1077a04548cb89b88ad7009468485518bb616ec2fb87d102fe1e8c4a0928b0e95144e5e580a91aa913c627883d9077a092c0bf881305be491c0fe836f0d06188a27bcd7b2aa63522278c58b09df03a40db44e1849653f491f44d98c764a82268cc250ff6308a259cd5d0ff6356a23ec7d30faa031a203c8350d1e0fac1f1928287e32b5ca5943b187620ee21ddc5b90dd10ee61f085fe8763189484a43ab804a1ffc8108b8a870301dc2154373804a4bda1b6c8f711790d8601294e686a70ec426883530772111c8e3435388a6520a04ec02501390cce0128c50865f224c1794329804a351c5b782cd19750c961de856b016a0a0214bc02509b1027604e802516c60a5c5c442cb85962cfa16ec2df28550b262ec85a4857f0094460407b804a01ea14bc025052d0ace40487ff18890a5e4048b8684e30b341e3943d284d0926012809c8417009404e8b6283eb1dc46be412388f24db207fc7ab299503761ee808881b3405c588402d879a03fa012c02501b200b4259802501b200b41dd40d9805a0374aa0802d004a0ccc06c402d804a499c0164025804a048c2708380839b42646334025804a048c06e82e30d2a522a0d7c70127f105e61b184e9027a229c4279496804b0094091836d004a048c06e81791f3e0b720bcc02502460374366865107e2139c368417186c206ba012c123004a0cbcaa080dc804b048c487802502e22332012c90f024605e40b883c703ea0b24091802506ba13c445d8271108205fc10783ab09ee022c08280cb137a0c54a664179921e048c0b881f5121e) (q (ReplayFast.packedGroup 6 0xf2410b834700fe49e410e82f7035e07b4099855f001a06d49d182ab075e4e8c0748b5d01e203143b88d490ff6102c6a543af868e01fc93c80e9107e0bdc0d783af081613da1d7c34705ee087403f9279042e06d49d18803055703a46958d4d16ea2f5c6b780f1074e523c06288430ee222dc2fe8d7c801b04cc0f68347035e0bdc03f83c924f2157c15586fb08160032155c55f12621bec20583710556345419dc8031a4d0aae1af856f0676229c451886711720aac5898c2d185e302c60e83af0bf915be175856599c6200c19f455f86be049434185750d4a1b2c155886306e2228c843856e879306bc33c86770afd0c6e1e283cb1a550bde0d783470052178403f814d0226438c47f41af868e0f2418d92670792020c14781ae8417138c3df41af8792020c1a3831b042e087c0d7824905ee16ac401820a8793087c2af821d08ea0f2438985cf209617740da83c90abe087c10e84750aca0d1c1af85e50c1e2dd45eb8d4d078a0e9c16c83e7116e210c9c58f951add183e2ee88030ff626446a545e58bba34ac3fd89911a51173e12485708acb0d1c0a8926712890f2610e83c90aca0bdc2ed93d48acb087c1a3807f0422085c3aa87b111210f2610f821d08ea157c1a385650792060a2b2c34702a217749ea455f843e0874176447ba68239221e4c47b0cb9060e212818285fb029c0bc42bf9236019c45f81b08307106c349867b0b9e17c415f864105fa0bdc0c185ad245e4ebc3c6855f0d85060e175836505ee1e4c2748957136a228437182c5059a0b4c42186c30c420f7c4ad93b504961b140c186bb291e1ae217ec1250d090bde12480a285db0bb417e82f707923d7a144c72121b507be0f782891a590b262db84790591060e1ef83bd032e060c2b242fb84ae179417d45e38bc6059c0ae8ef88bc73e4c0b08ef6856304940c085b506da1b4c16d90090f7d090636989728363197c9f541ad8146037e353880910062e4205cc0df036206b405c41b18362037e36a824101be183c15885252a6d090636a85e304821392010c7a7004240ec0b190568dbf14440e6c1cd014e2f0a36ac1250da616d40c0836c8da70b6c02b95428d9f2f245f587ff17d11afe3ff8b7c8d7b1ffc5eb46b38e4a1c6c7c146a796ce1fec5b4466f8b6a07ea30dc74716d91836306861b21160584792461b82c605ac78b460da126442c0af8f288bd717ac86491a102be3d7a2f5c5eb216a05847a345eb82c605ac78f457d8ca6195c32c914a8297052c37f457986ca0d9c3594125824a15662e081c087ab15642f683d50b9915661e583c70af504960928181078104ae1de9504824b07042f181810a3a170409581250326183c2ac89330902547484145598256049430781930a3a0e3c0d690830ebe0652288c0a90156003a25cc7cd0f9616b20c4cd271a462eec0c48b5289571b3c3d6436186c2187a23dc7ff0ae9115e38982488817175c4c843d19006311a1e4c2fd08723dca17ec2ed05ee113c21b8f6085ef114c228857c85db12ac9158455087e476214dc80317d90a468a491510a9e427a13cc72d234909362a2854721b908261c1949283df0a2409c8c3283ab0acc621412d8c921dda056cd5303de0cfc2f589031b1a02b40968cc503aa2f6c05185eb036a04241048c3483df028c0968cc503de36042f581d517b60d9c1d1827124c504b6126812d1b1d09360f78d8103aa2f6c0bf80a30bd61f441f089751b1a0ea41dc878d021206d46978c3506ca3bb447d83f705d20cfc1699233053507be09681ef1b1d08260718d2e825b07545ed90ef025907be2f581d517b606d461a80a30212438c69780e3198907562f5818703aa07bc6c68207920616e428e827883df061c0db81d5005202b20eac187036e07546c783cb025a028c2f58903067e259c63f80a705a605e20eacd81014617ac084922f1a5e1e341e2813d0b6a075419f881f0f6616cc1698d8d0db231fa0eac5eb021234bc6c092071b1a07542b9828f1ad907560518365040e31fc6c0813d0f0e0bbc23d4179874e0752096c7ff1b1902b63ff8d8e8147028c14889671719028e0f78b8f05222e345b283cb014602b40f585d10efe23d4a348385041204b43f6878d02f104b635f8291171a04b458c8b65036a2c1447a86a916561b8c1768b3d004e0932176c6bf025a2c641488b8d01460f6c0da8b0516ca07bc5c78903067e0d9ca348387070a23d459583cb05da4f745bc947b0d7a0cdca9f42ed825a2c641ed82c5200d082635f812d16320a445c681b512060cfc1b38b2b12aa2574421882105da0bcc5bc8b3d28f61af417b836f041102b635f812d16320a445c685b90f9e06049d6814b05f9028e0968b1905222e343e78181015a028c9aa81ea81472d6435f812d16320a445c68b6506ca02b40f78b8f0bba04f43c98903036a028c19f8b0516e215cc13340ad96b22cac35f812d16322d945bc81b5160a07bc5c783d10f9a0a445c69207015a0cfa0f7c6bf05222e342dc812d16320f8c36c849916ca06d4595833f160a0d9c0f78b5904b209a6933825084cf09a42bc826685231afc0968b190bba2d943ff8b8f07c61fd43c681b5160a16cc01481eb02122d6409e83c5103e0cfc0e5c3eb06e225f2096c12d0d7e0bc45c687cb052207ac5b287ff171e04245ac88fb03961e341dc8b3c85232d941788b8d0522) (ReplayFast.packedGroup 6 0x46c6a680c9245e1b8c3c68185004a046c6a6817901c6048c0538d4b076a4e2c054885310b223c442088e5103a04146a484f30d5a19b424a85830b12499c65582d120361b3439b80cb26c204cc1bb8556820b009408d81051a9906160128b5c82f300946a180250cba141c2db811b27c6353208dc0250236029c6a5411b8ff6009408d865c814f0094053865c820753b4a7a40e3804a19749d18103004a038c08dc9ad1a91041601281888207009432e40e381c61c4c2e740eb8a3a4e12071c0251a86038c35486ad1fde352a071d0ef004a2d746a184f3036a30740bf8d4b0b5e038c65582d10ff6033c1e981a91a9a1ccc05085d90fa2169c0818c6524fe1fd443283bd0dc62104446881d2a8a041415382a50e6e021c12181ed0cfa0e7c084879b06220fa482840e3804a038c9338d4c81c700943fd8d4a804b0094075818b023620246bf817916ea038c61881b5040d03ae08d80eb0e26009413681c881d703ac08d80251012029c65f411b804a061408d90e50bf1046e0d781a302460e9c0758025030a0424914807f02362dc43a780ac835f4e8c01241a38346061401281b5135a073a0d1c0250b7603ac4d98cbc830b062c0128d7d0a1e062c0578d7f075200940bc85d7279635bc5ba80eb19820b341e383410bee16ec091948f108622dc1f381b722aa0612075d26701d6062c0d18d7d01c62dd20d1c18b034602bc6bf41a3831620240d18d7c81d7062c0129267186203ac933818b035e35fc0bc8c3103722dd40e883652a3e01fa0e8d105108622dc42c888705a600940c581790bae095c1b4880906f235f438783ac837b4f741bc8304835f06e40c59267004a30c45ba81b5024605e44818cf72a3e06ba0dcc18b004a06e40de8c31125a0f840e841bd837a062c93381f501c635f20fac1b912da00920dec18b16ea06e401285db125a0f843fa878d03a206f463b880918f2240c871810918aa07d463a41bd804a24b40de802507c218745b941f591f601fa0e8c02517e230b430e81f6837306e40c5945103a235fc40481f483a33cbc01241b98316499c63d418b8ffe062c4018d7b135a00920d1c6fb0049062e0538024830b0d9403f40258316061403f8571004a092420d868300524ebc91780890652270a0c2c571030a09220c5c297015e173a0c2c2050f4a4c7c378836f09a9040e06783d3284e068c0158139030903ae0da8122814f240c05790ef0372081c0bc856501d63cbc057890311ea1dfc87781230372081c0bc827105fa31946a28d4928d20e1c1d083830d5217745ae8991014e0b5c273818b0da2214c42c8087113e210444384e9020609ac801807f01960744655836f100207f416187c30d221a7419b42fda1de06e4103817902463cbc05783cb073200240518b2505f90e6687781b9040e200c0bc4271823e15920bcc57502f2048c1cc857502f2048c8778d7f04e235321d6d3cb1add05e61d78d7f015e35f42ba890319ee0eb408f8f2f11ea353463d86a905aa2dd4053818b07da05e21d7cd4d101235f44d68574873306d46184369a7921ffc63d427190120ea43eb802b06d20e6413887ff09ee1bec660439986ca0d9c03f87ff254e33da1b4c7ff16e90d1e6a183f118390d062c9954886772be42888bb480db01b497842f78b72393492e8775070e126a057c7d70e2602bc17b81828637178c7cc42ff82c2410217bc5b913650bc67f78e4d0381038e1788457101206844018d7f01c6499c65f42ab9fe642d485d84a5216d09b6877826d24ce32fc4048cbc84db06d40e780e3821201fc0fb80e310122dca0fbc809185d073e084807f185a038c05141c9836e042403f83c70052032491781b50f1a1e6c09181b9246a4e8c9b3802b1f6226d437588b7108625f40e4837119e107269c58b73037b202405141b982460d040dc83310a0e06f4084807f079a240c1b281cf03920b3c12c896b0b6231ca0e7cc5505fe33c20e4c5b9021201fc3bf8e4d0fc60e0c3fb85ff05821cec3c68d7100120b1c4da41bd837a0cc463241bd821201fc4818ce305d60f342dc8245112e0e643b48e4d0fc60e141c187f7255e17fc39d87a11a9212ac1f98d42837306e49338caa8373240c2dc8109024606dc93386d919262cdc0d78c4a824706dc5e081b917a6048c4018bd68247181c0918bd517822bfc0dc8bd305b2240c5d98029021248bc5e789c300fd06e6303812317aa06e45e7850f081506e60918bd50c0e240c5d98bc115fe38f400782d30b72073c5eb83cb06ba22d444f84e9015e01fa0c4c5a728c5048e0918bc0830b0da403f41238d7a2bfc3038123125a2eb4084807f01c640845ca412390122f4a03fcd1500fe34a409189ad0d49048e4048d2680ff0614695812300fd06160e481850372304c5a980cf21de19340c441b98d4a240c66d8b53036a2eec0d78c5d1c7a0cc469388031a5506be08f83a305a6029c0c5817910b20de4914831b110e09b41d886a90efa39320c2d267193d048e352850f067501fe35288030ffe349c2cc8d28801b08740d7821f29c60d1c03f821d035e087c00682ed06a6156c1558125264e49dc0c281f70246103c32481bd0a75048e09281230b8a06e20fbc1f71d923b542288dc88557087410f800d035e0d4c1a3807f05564c9c93b93a30563558c20742ab843a087c00682ed035e15849d182b0801b))))) (q (q (q (ReplayFast.packedGroup 6 0x4404314806102d643c2030c09921ea02040028f2321f20b4c22d800d21c2018432c836b1236248445f927d27ca059c1969045252a150c1f6410f836a01fa04cc0051e4643e416980630cae111c1b540058166001422f90f508d643ec32b840b000e0c7c0c44005a1e6026405990f9021e3e9400290f5025e06240cec8d524fa0fb20c4c099079e02ca097c0b3081643cc0878fa5000a11bc87a866504424382002c40b016604bc2108004825f02cc23290fb088a18ac05990f9126a4afc822891d268a496c24183fa821f43cc20580070166043c7fe812f08ca43ec729925b123a0f24a96933a825f43cc0878ffd0166026420590f508de11c411090f121c201bc33283e911b24f6c8268635122e0cb4146894b2111043e20580070916028404c80b3019626940878005084243d2087c069087a0f2a04cc18908160264878810f211200348708543000a067409790f50cbe110a0c4c10f211202cc04c90f10816150c002845f21ea06249b8412f8816150c0028007016643cc0978fa5033a43d423284d7089243ea0cec09921e2102c059841108e104be0879089013243c42058543000a43e48009045046a24d487d410f816643e42a390f508ca43ec22f90f30c560264878821d21c219642058543000e001426b933b07fe246c45f813d065502662058543000a01c400380b321f22494720834121ea119422f84d721f643cc87f933b0c5605a4329812f07fe41147d2891f00920264477802f021e3fac1e3819d090652821a0c0b321f215142a39103211210fc1a8834121c221fc0378665086110fe87c85472112102c2a193710009102e05990f908da118c87a843f21e205a482284410a8a151c2059103262a4222220d0f9016611b487d846921e6118c87a8657257e02cc23690fb08c643d432b8441123510fe22690450166118c87a843f081602cc23190f5043a4384037846d21f6195c1f488d7124611a487992bf21f1102e87c85430a8e102a226c0b308da43ec23190f50cae11a4879893521f110fe059846321ea0624196846d21f6195c10e90e100de4cbc1f4440ba6a642220c4d0f90a8a151c2269102816743e40c490f5066a43ec17e90f3225e0c4c0038509014e43e40c490f5066a43ec17e90f3225e0c4c003849d124a3904059840b011102ce2eb80b2881743e40c490f505fa43cc026840b087d062687c89251c8201dc227800708a2141c0c490f3075643ec11a90f1012643e402492e2831301340c44451889e001c263807708a610ac264845128fa029a228c45121f6113c00386950a31114603b845121f1114e03b90f90cd643ec228c3ab115a43ca0c4c40f0c120622227d0f9124a3904121820521e64d5c87d440b8a86102c87c4449a67604ba1a0c32d06a2112215bc341056d11361a490888897064c0814449a09a4382223d20f12351116329844389ae43fa220d2cb079d10fe9639088887b4b541fe443b898e43fa21cc695014d0d161a2830e886f306c3fd8c1884f31c8c13c91a10a9e46ba13cc54704f109ae21b84b3100609aa21bcd9d0f2e357a21ac3470aa907de21081f68867433c86183ad1e410a8e4a8888b05461502218c8d707a510be1d382d90d990ac602682b0885b013402fc5b500bd1096898912105fa446220ed19123120cd48bd4419a2de45d417e9180882b45b419a9168882714548da440b8a8e50741ad90f487ff10b434043fd885a13fa1fdc42d07f90fc621683fe87db10b42bb43e9885a10721e9c42d25c10f3e21692cc879710b420c43c9885a1a1a1e3c42d09f9009622c8024875f112c01243ad889a00921d5c44900490e66276802486fb13e40124379888e00921bbc44500490da61fd802486a7114401243478ae6009219dc44100490cde21f8024866b10f401243298876009218cc43900490c4e21b8024862310d401243058866009217ec43100490bee217802485db105401242d788260092169c45500490b462298024840b113c01241d1879e16320e4c20503a106ee0dd81c88583196423d42ad8a262d9a0dcc1b9229d081e87782068363019c0d842a78e721362152d01106f9027624c809c852f015c207852b251e4e8c053847d0df2136c0e3853508f21f5429881f30f7d0a2603381b110f624ac14f865f0d361bba0e9c1c303a509661b2825884e311f4331426d88fa0cd2135c7971b31095631f83568263007c09840298b36154401481b6849b028c5a188091699090e221802483eb1e7418940b183ea081439880b10a8e15148594205849a433c2a7920083eb074439881f483ef142c892883483eb4294058854922f5074686591dd0a9247a20e7c1cf03a21c5c12a8f7d01da3f8a0e8cf7f206603b47f241cf8d661c6c392903501da3f9a045c08b004906be35a8642831706bc0c5831883930bec640406d80da0cea0dcc2d3189906be18c895f02ba0584787415f8ff205ac0af90a883530d4c23b8024834713ac012418b82b6058c0af8f10825b4c5c096840e831301dc25f866f085506160c2873105110616857871b215505e629f8890824749cc9d5411b9222047c414410588ea0bb401240e3855a0092053c24900fd027603d807f837e1adc21285f107560272012c0250236353403f8d450b4e0b0203fc0250236353432e810902f2120c01280a71a96038c091807f020a0d1c5ae4105804a) (ReplayFast.packedGroup 6 0xabc12882e7016645b40e180451f86019405385110159029e89782e704a245b411680b3008a070c03285110376200c0e64065836a0d3411a8221202a45748a1809700ce012c1f4809327560e141c180170042053c07f814c8097450c039807721523c648b9904d0cca21e443f878911ae04dc20f400da85a029c05780bf00ca012c05d80cd06c20b1c00640cd8c420b1c36140bb814e02bc1b985ad0d121a142e880bf0c42012c361824500ca0e9408686bb07aa12e41ed81c1254e01fc34a836f017619049e480ab02f622d445b88bb065e254444288410d521aac14a810105461fb41bd817d0f221e3c06681d282031b8c3a684e70a1a022c080437380fe019403d837300ca043402583d5014e02fc057835d116e2214199c3610ffe15ec39785ca8097012c053410d814e1a5408643158e8e128a086c0a703020e742f385090ada0c543a640bb81761ffc1b3864080cb070405f861f014e02bc33d807f06de1a5402583330bda0194338941b11110196053804b07aa173434a86890d1a1744086839d0f1a1ea42b68065111a25643f686e309bd0e7634a836f0f8d02ee1b38624816f20246a04065809617b42ac83db00fe0e7430f85e70a124e3ca6880bb016e1b8c317806509f510e60028f3a8863127498944218d461ffc34743998b6a024c455896283af08cc11082ba833b0e640ce81d7066a46e21ccd1c923f60c148ef437d86fa0e6405640f3811603ca20cd28b2a511056119822107ff0e1c1c182bb0996042a1fec38311d50fee8a483111e61008e01192c687e33d248cd831123410fb68ab915905fa45721f4d3ab0e8e55121ecc72b01450f4e26083dc831306248b943d1a4120bf48f643cf827a06821e5cc21027234621e4d07702b2433a1e3cec305a23b4a1d1c3a307ed0dae7ba832923bd0ace1d483f706ce202419f41d585660f440ea434989a2309a1a2c0e3262e0caa129c64521ee094a1a0d1cb23760cdc7ac432b86560d0419a833b1ee90d067b182d323bd0cae7be91fb066e479218fc1e50e7a34c43578c5e861f0c3c7ba8f5707563df2187c30f23920b4c8e7430f875a0ebc8fd42ad855a3d8c7ba82fd1ead0ab615691c9066e46e2156c3af0622477a0ecc37906a647220ebc19d239d06861a3808b02e506761d582fd23c904a609485c283133cec188916c82d70cdc17e8f34825f106420a8305075645ca085c383225103ee1ae83e70752190207ac5790d460d8c32840f18b821eba069c2cd0019026e1ec824b297902663e4922104aa0b6a03ec07d203a408c182902a80fb01f480c83ab204901f617e8335203d018e26092c30c45018602b8fdd1fb20bf47e9405780ae3f441828fd680af0cd41d58fce809f013c19a82fd23a1013e9008305239900e605482ad28761fec056400d8ffe15ea003cfe105fa3f52002c051000e0014264800d097e131c01c87bd009e029c16d93c50da64ff2027d3a7011601fa01ccf411e0236bc6d685bf0cde087c15e8f2d053e1b0c3de81d6800b003400380390c7e071c02b83531b5a0184027800480c3015c1a98dad007218fc0068061000d015e01c863f001a001c73b805700c344ac009840f2746029c3a984d309b9015e006800700ae00160cc80a7000a135c3a940579cee00e431f81c7009f014c299403980720d4c1218f3480733ce41d7916a801b000c003800d0cd61eec3de804f1e723d147a182431e6a00e49ca87590c6e18ec0e3921300ae066405380050e72133c7a085df0cb61fac98987951e1a24e41838816809f19ac1a983af22fe45ac9ca804f00ae066421c405780fa03c40f5404f8a861524a9490a6801b1eec3de800d009e01461a38088809f1d140278507014d013e1d7874502c2013c12a9543014d013e3a2863b038e484c85180a70bea4a2a006c66b1e8a003401cc5430a9254a478d400d8e8a029c2838f430eb2098c7868255014e0b6c04440078072003419b80070e8a1eec7a28545014e1d2c044400d80720cdc00382fd1e6a410c77d80031e7e1eec3de8f45001a3d0a01cc0071e6e1eec1d791690072499402b816720b500e68bd83af22d2410c7df800322ee1ef48bc800d8eb21f6431981d910e224dc3b74007800e3ce419b9170800f0c4c1a98f36800b03c403f4003800a3c8c001908902c243e2001c0051e4643e40b590f10006001c87a805121f643e42a280608007001c87a805121f6087c8708665000a3c8c03190f9000643cc1d7819d07d1001e87c80051e46000c87983af00a243ec4928e4101021184003816702d6411487880391f4a122c07d800c8073042c02784bb005e026c1878345225900360028f2321f2000c87983af00a243ec230800700720ff4476925b07e1000e02890fb000a3c8c87c8e410c7e000c1a98337000e43d426282970131000e00180051e46014487d8467000e43e407d80f51f4a3ff480080988007014487d845d21ea119c0028f2321f205ac878800d21c2199400180051e46018c1e94003800a3c8c87c816b21e204bc881834902ce4114085806311a6235446c932924fa20b41f692f90a86000c0a8893f0342034c7fe412fa1f2001479190050a8a0672030c7bb220501460028f2321f20184879812f00a24afa097c67d000a06a479190f905a611cc329843a80c3001479190f900c214d404cc167208901860028f2321f2)) (q (ReplayFast.packedGroup 6 0x53a0a9c4c9029d052600681b509e20544018801f21de0ef40bf818b02a602240a4813d0276045c60c87ff183505260a880890292053416e8695011606b20a9c00d0772414429c41499e420b741a34031801a007c8778031289605242f981530a160b7c1de824b11d2038c0b5c4c70765054e00682df032e0ef42dd817f0d2e1eec11586950d221a2c1dc94c50dae4a8423e869f057a169426486110a4a044c0d68089011610d20a4c00d0b764eda018c00d05be007c1de824b036a05fc01893a105020a1c1158105035221dc2ec829708464bca018c00d0a16003416f801f21de0ef412581b527420a0491f93010456038c0a48507006105264b6800c806313841d9401f801a43bc1de803106be065c16f86fb02a63c9c04982bd003e01dc38687e709c2052411682a7298905261de827f153202ea018c00d0b76065c0188073106a024a018c031032e14740a44031801a065c2ec85bb00620a842fb40bb937220f2018c00d036a13c40a8824b05be02ec0cb90ef077a00c411482350df6100ca6280bd02d64a847c4820a82d70af415d8611071a4d1470440bb87c25112018c00d032e13c487782df0176003404481b502a209e42ec83bd0b7605fc15482bd0fce138c383870d0e0200c49508271298a130411682ab027a04ec08b860b02bf202460c415392ca00320a7d54d001904b600683bd27a204b20a6c2df047d04a62b485eb01120d1c21a8311082504960ea834881670df4059804a81c711cc07140fb906a003207ac00d0b3a4f52069c00d0b7605fc24f8276811f0624047816b22d102be0af90a0811f06240b583af1e6d01fe895801327f90036006807e80f70b4c8ba400d837e003403d80f50492049404780fb015e521c38080e907be0b8c9ae8601133a070488d889d070e03c2057c2492042003436380af024a00ac389818301a6070445b88b9110a212c09483cf041e0cca094c2490e260034210818281f7092438981bf001a060c03d808f204202bc092802b0bce03d40c0877101f604f421040fb849202bc38981830d8e034c45c884b05ca06842868493049202bc06988b910960684286869501f61bcc37c864b02a607042e0827109021334a7788cf020903ee12493630342212c45c80d381a603ea047c249015e06fc092802b001a1a8c81085cd01ea194417584e912ae229c371884f011e187c1729363079d023e12480af037e049401590210b9a0034351865109d2229c42788a1110a03d417589570dc61c4c0c1813d0342070404793630ce20b8c39785ec821f022c1a38174811f14149a4808f025104261a38f20820304f421b860a80ab08dc11f8055212d03fe16582cd05b23352066cd551006364205fc7eb037502ce0d1837d0145029e05380b31d8e0b4c6dd40b386a608146e340a7878e370204ec4cb099202e2025cb5f019a2d1c0538b7d00962c0405f80a3019a2d1c90380b28097027458a807f01fe2df4084804b16a903fe0668b47014f481c05340cd82022dec05780a316be03344018b7c819b027458a8b5f02022dec066807f021200a45aa81eb01fe549c2b58b38821b200c0514101813a2c5403f810d16fa04240148b5503d6174c1bf810116bd04363ff8b5e819b2d7c1b380cc814f1ffc5bd409d96be02745be80a716f6200c05780a2814f1afc04ec07f07c64084051809d164e1874059409da042028c1f180a7168e0274059410180fe2c0408081b516290406580804b80fe04045bd83a9005202241b283f71012028c496804b064e06e2080c07f12ea0f8459c80ff005207aa07fc36500fe54e490e88b505e62c9c71e80a3059e0644066d207168d02fe81081f0816720245bd40a7821e2c0416a807f04b204245aa406982b23e82032c0730731012e287841a806316ec41a8003809644bc0018031046a0fb40b4816300ca4ddc85182fd2149019682d82fd20b1012e2dd85d900960d1c4558088809716ec2ec804b00ca17da025d2810165000e897916d006245cc17d917d0096095c11a8221045a45748a180030cca01bc0228639259221ac45f92cb10e6413420f90a9065a150c9d9403180ee00c49d581b501261d1c11a82212a8a00841c28383264e15841aa406580d201dc03283bd07d101a68c0850f202a176473d817f025e45cc92b865700d2029c9bb9313036a42a4aa684c1275602244ce852300ea04ec7e38c04814f01342078649230e0a2c001905d085a0ac42908089036a024c2d48075269e42a48a1886b027a403a032c50f055e0bd47e186dd23060194464404b814e45b41168003008a02fc02482a1009502fe82e822d0006143c1578fc313020c5c11a915d00ca0c04126404ba02a45cc034822d0006070c11082af27563f0c11a809700964572053c0a7009202ee4b28f26816745b48c0812f06ee13248be40a7a66a16ecaa281b5106a45b41a680a722fa132420a812e814f0e1c1c1837705f646048b984d703ad01962dd81b5136620d40458f3b00ca460405380ad016602ac28b8c6c80cb16ec41a808b1e7617642fb89b3036a08b48978691046a0884205916d22ba450c0e18045017601941a68615202a025c033804b01264eac9938020817708d48ae8221082a0fa402d80e70096025c80a40b3815a02ac0599267191d02ce5fb834d202a033c62940a78e4a1c6c8c1918510de1b72032d12f045a) (q (ReplayFast.packedGroup 6 0x7848f48165009d078619a83ab237a0596026809300e615a4044416382c63da419a8f8082c70cdc16991e880bb00bc1a3805d01160b4c0b383af02c207ac86e908123a214d44b4405d80a201740aec27900a1056625f80d280bb00bc02e8dd11b9e060c94581e080bb01748fb82d31ee1017610283531f0100be02e8159005e0b220acc14900bb001c037866b046644bc11a822100ee1a4402e87472756071c121921302b21324263815d1fda42148308f9b20aa197c40c415d82ba05a40b190be82b3469c0b4907480df05647bd806f02c905660ac829f23e60ad60e980b282b3001c0378158853f001c25f829f1dba3b7c10a429f8992022c33581eb010654a4263834722a2435c904902f053e04ec09e932c82cb3dec7ad834704863dc4044800703c2373c6e8866b02c702f420c4159868e022c1a983af02c207ac8e28eaf1d5a431c0abc0bd251501be00393fd0c7e095400981c7030644ac0f0806f02ce0d4c70d928b20e901be0c18dcf0781001e158800680bb467c0b18169218e4ddc8364007a3c6055c7bd8233225e08841169189239a454489b82fb00de19948f9800710d622fc9ba8e59205e132c15a400780ba4c440038257055d055e8f1831102ca0ca48e691af23e64ff431f904304aa005c0dd81571fc241f4904815921ae087c49f9151097a40ba0abc66708fa1cfc26084cb098e26f40c181bb01120d1c8f1902f1dba169428f80c70d3a0044175918902ae3dec04583d882af44bc1168221239a44dc0ab915085d708cc1188f7b235e05961888165239a095483e42e58cce4ec40fa82a6858f433418c90ce819b0334056407b80f60b1a165c2cb011d0b8e17582e305c90bce1a1872110a90bae17582e323150bae171872124150b96398871b23250b8e38b872b0e4a463216ec72b065501ee16e833700f50b7679b83351e790a6616382dd05c60cec815829923f90b8e78482991eed0b768f0829920450b6e2c09436859f1f3c29787de85971c8415b42b98d5a355a15bc2b706820bf415c42c9937a034a163d1811e760cec8b942c19ef6480419d91e285470944173812e851f0a3c15142bda192430c18290ce84c31b74116823304c10aee20982bb0a8a151c86342bb92de430213cc189030622aa006c27900190ae61888f76856f47841a083af1ec90ad61e891d4856306ec02842ab85b20b3c5864295852a41da147c28f23520bf48ce428f88220c1414741dbaab2076a151c2a323450aa68a691fd053e40aa151d19907564682143c0bd07850a06318828684ff1c94051427984fe081413c427f84fe0c4c12191b684ff09fc8e040cd8502033214bd06f20d20c1483b4295852a0bf41d59070852b41ac19a9066851f466c19a9198850f1c94160428190121fec6ab427f85fa476213cc00d066a0eac8d940eb831203aa13bc51d048903ae0c180ea84b7479c19b8f7e84b345cc8be82fb22d9003600691bf236a0c648e3400d801a475c18291ee801b0bec1bb91dc8007000c006406580ca0032124c2b70019017e02f800c8133026400642458bde00320fbc1f70019090624b800c847f1b4c00642378482003210ac66f0019084e17b800c841f4f540064207840e0032105c407001907fe4c8800c83fb0ec400641f5877600320f8d3e300190786364800c83a726b400641cda12a00320ccc19900190706147800c837f1c0c00641bb8e9600320dcc2db001906d6aa1800c83534e8c00641a39dde00320c8c7f7001906262eb800c830716d4006417d8bb600320bdc5dd0019054e0da800c829b143c00641498a0e0032069c5f7001902f62fa800c816b17cc00640798b760032018c5b9001900be2db800c803f3b5475c85451dcd0006000800b8df60032000c00d003e08040fe85bb02fe00bc000800b00621ed427186190bb209c2018c00d077a16ec0bf87d10bb60f5c29c400b801a06d400f81fd000205440178201077607fc1de8031017a02d403c89b907624e8400540bba742062a03cc69f24ce138c36b4031801a168c2cf801f04020eec16f83bd0496100c91f8287042a084c34f86d70942034c0d44001801a00bc00f820107760b7c1de824b0f3a00c400083dd00f248fc143849127d901e6006801f005e08041dd803100020f743ce83bd017a02ec006859f0bae16ec0bf9384800308040ff82df077a000423e840307ea217432284b1072e23cc2b080e2806300342eb81ff05be065c1de85bb02fe084c20194c5064a02f42929384805f003401885d7003e07fc16f8197049616ec0bf807910ee00bc29285670ac64a2c1c99270813f142c006407986420032018c00d00f200c40da801f03fa05441dc820103fe0b7c1de824b02a607840a6847d013e034ca11409f8316027c98286970291054e00680790772007c10081fd04424c120a6c00d036a07f40a8820103fe0b7c1de824b02fe078423e82c90316027c0d49255029344ac094409f91d214d43e24079801a00c400f820107760ef42dd817f0422100ca6280bd0bb24e12018c01f03fa07fc0cb83bd049605fc2cf85a1022a0e7c15a8521013d007e00681490bae00c400f84f1077a06d42dd817f0bee054c0a680790781053616f800d02fe007c01881490b76175c2fb824b057a0ae41c984c10b4a0534348825a82a700342eb824b03ea062c9d0815305be0a1c91f82bd0dda) (ReplayFast.packedGroup 6 0x1f4162819300c203bc051814316220aac16a809b161500fe07193ab27ea04c201ec94f036d0076006812f01c602240338225068e038c9d5807526ee08bc1478135007a007472485e9060a452201ed0c9060a430a00ec8bf1236038c117828f26ee04d49d5801d0092053401e805704fa0674313803f0cae4d3201fc0e3275601d48da8281229100f643f80e3275601c403e807500b6025c01e91b5229200fc0e281370f3100f604b887b265221e443a8305228e445c0e2862d007a1e24964813f04ae036c14682a2826b038c9d5807100fa01d402d842523ba471c867914d038618e4022891710f221fc92d88752622095c2028483055e04dc03080970f31019e04480e3025e0d1c117822504320a3c0f781cb00464b1c0d5896300fa0cb40339069060a41ba033c135236a447c8a488c70cb2019ca144135860a195c1769117228e04d49f241ef81c6477489891c7052a4534463815b10d6433c45f92c7209a0cb44b141cb83960c14837815b2191072e861815b20d102fe05680bf067d06ce1da8d668323045c1e5417d83060f020afc811050903360e980f3019a05f410740f3829a03340148089283e03cc056815f10122f0c68b85b3013e0d1c1ca8ce5036e06361f181ca82bf3554a0f8d31029a02b40258bdd074e00a404483650bfa22e4425809f079d03ce0a680ad0096054c066941f005205440f78089013e499c04583471e420d347fc80f31012161c60f40f3809605342738d55186e03fc66385d301e5056610581fd0e161c14325897d0812088c327415582aa1cac39890d882ab42b439290aa82831b5c4b386da823b04f4790809f068d046e1b383a281bf2d440a08b10818b13cc05494c3031902fe2d8811a811f0b3466b4055a0860954a8540218d221a2c23e814d006243b417887e30346057c0db8383070e0e2436d847f011e015411a81d704a202bc2938f2700920082057c9bd09ca10640d94055a1da068c0af80310fc60e0c1c3808f000a0152047c14d05ce086c27782c280ab057c0d1920700a900161188004810f023c34581f5006218f40a6808705ce086c05784c9098e12fc0ac86db0d42055416140af829a00c431e877f137a43b417884ef1105021e34581f5010e4ec447a4087810e001434581f5029a481c051805585e6095402a82cb040e020a002c68b03ea00c40a6821f0f761ef4115806f21da1f8c0af80c507fe06441288005230a02fc7e1408f829a021c04780df0d224a8405181ad0052507c0649437011205440a187bb068e02bc39090d281bf0534043808f0dba1a4495080a30462089c06f83eb0052507c0649437071a02240a881430f6e37b41a3860d21724354181824c811f09ac0a680a3009600443568b6704262324348824324ce047407f82db098e023a135c213029a004446486910462090c08e83eb0052507c16d858107c605442638128848705340d64213829a004446486910516410c10483eb03590816864833b219d05d61a3805b00e6430c8649039219d02ae1b787b4814301e445d88b91082212c0838175014202ac08c8e4717dd00be0178f7a83e726f42d241678792059c17f41e1878a3ec20ecc9bd041d069e2e38afc80d3178c18d80691dfd01767818f0905fa3c12027c04f00ba46f41d591e882d309dc0a7937701c5034e2ca80d282c3147c3ad824080d7195433f92d700d504e63058d33027230e20afc1a327620bc20abc09504d5040609e815e812b04ec092408d811a025476983af1d49025616983ad1d4102366e38dc1075636ca03fc1a719ad00ce09d8100802301fc008803306520cdc8f8407f806601fc00891db06a60daa019c07f00223d8c7b7831306d5004603f832b00fe0ab40b080110c7e19a423e87bb242602d406a8095242618fc008866908fa02d406a816100fe0cdc0b39072802305840b4815720f2410c7ef8033002205241459133011a1ef4902875905f1055e76b921302ad05a603f82b082c3058403f832b1eea3d8c3dd80110376151404441619e963dd403f832b055a372c90981691e26055e05a80d58862095203fc07f07f20c3c06a84bf02ae05849098dcb137a16947ba83470a3a02220b0c08b01aa055c26384bf242605840a688f5035905864de943725621a440f94157817a035603f80d51ede090c7ba40d580fe0ebc1bc91f080ff06a406a807f1dc23aa431f81c680ff035490981d9097e055c10a921305260a2c26484c7010601fc0b2820482af055c0ec41598c7a084a0abc1592426022c8e48161068e43140ab81ea83b307840ac81d9238507860ac80d52426078410a807f23ea0d4c8fd4205a27240c49059153241a41fc0d89225269d07862ca82c882b303549098f571efa372c31f81a9081e060c009912b031205640fd40d5a42603547ab8dcb1eea08147b781e11f0a0a4e4de84bf0a5d07867ba82051ede372c90981e100220a1c02841e19eea08147b7875902923dd41028f6f1b96484c1458f2b04c63c4c0b2c9bd097e4c4a06ac08b05a20b4c8f8814d098e028c38d9202808300bc020805d809e478a020c16300ba00bc02691e301263c9c18c807300ea40bc8f990d722a2495c0088165045e08a420e91370e524e64149887901aa21d47f08059095201043f2819320f9059601791af02b60ce483e4163805e0b0202ed201005f0d1c017805d02c6)))) (q (q (ReplayFast.packedGroup 6 0x28c19f808b04ce551c5f44045a61202e4271403f829a0b9c07181b7025a4f442078649029a038c4de864706560a2c02b80cd007e028c0458f092a8e033c621403f829a1c5c39286ad20563dcc8ff91fd2262453404584c1053a093458d80dd060e12d2009c14d000a0064008803d0532130403d89bd01c60a2c02b804f04a20dbc281889102f207d40c181fb0026191c0448345050a20ac0a9872b03ca182c102811c807b00640a68011000a08a4117837106de08747e389bd0292130401e833f242600ac026827925ca024c03280890c924c244a787d10c164c4c12e403d9f8e053401b930925ca00aa01bc14d0052022400e88c3009a495c022809302aa00f401f8002803305340028019045208bc1b7805924ae01bc254803701ee094462991810e4a460a037c04d012601cc92b814d04f2103c47a80890c921efc2718045007a000c01f815521aa237c868405980220014015c16900390066008800500ae0dc41b780190056016405e814d05ce26f402b804f029213042d2811512ce053426089bd00ae013c07180f30a5e1efc323806f01a24d943f7930880df0cac03787250d5a40ac7b98fdd01da2cfa037c0a319aa022caa34059829a26f402b804f01c608ec03d828b26023eb44b3849d09520cac2978f91014620e459f402b829a0014008836f06e2038c0f68217042219cc448817900f6004c12881f5005600de253887c8057013c071814d0982103c1a282152612007c39580890c0a1e34602833f04ca329200cc005002205341b880e306be00ac0a48019042e084403d8e0f04a204b41de815f27a2112c02f402b802200141af837106de00aa019cf091ee63cc47bb8f290afa06c438d862d268100ae02780e3029a139c05e80b502920a2c70784e504761204173801902a601bc09683bd04be4f449c2819508960d141048085006e51cc09980350e4a022c03f4019810e06da008c00506be006404181d909ce0534264837106de022401580110292131c1a3803300b202241a3808102a6021e064808701163dcc7bb871b017e2ec2043c0a3166a200c5a0408181120d1c0a881b700de04ec219406f98022c345ff8bfd17f6022c2c880a102e1016615480fd075a03e2019c019011200140ec802b02920d1c0a684c70992020c114822f054201dc1c0893b1f8e1824309814105c603dc30d8c52802307640a48617005600641b781d9029a020c002828b04760b9c4b38089068e053426386170992020c90980330fd21f4446881652a5210ac009930b00220164045827f02cd01667848f3105123dda019c18301120d1c0a684bf137a06b40458dc5052616943df851f2a7900ae00c808903b213240a68083000a00ac30b89bd029212fc263926702d60b7c1a38183242600cc16794690706094a019c6dd035a00440458f091ee63cc47bb82bf080100ae00281d90032020c1b7816b045e499c0a6802b26ba0204a75929502260912015c1b702a243bc0158033068e10ca00cc279003200140538059030603d40fd40598312034c00cd21300b2105c26484bf0852109c143859707260e6c3ea806f1f7206fc00c93a1210501be2ae81b70726535202cc0050f7e01640bf807906d9016613c80050f7e109c02c921102f9016629a808d030623dc325405380a60dd2002c0590d221a2c23e869504560dc411a87bd0f7619f41af8087011226f40d480b300de484c04583471ed6370c6df8f791e5200143ac80cd0306098c0878f11108e213406a844b11ba3d4c29b8eff004a146c242848d0a9a22c2043c1990f7a1a44345847d242606e40c480d50369016634a87bb014601644de81a9010e1cd40ff922f0359016611a809700b202241a381a90e561c8400882e51eed016634a87bd0136054c0dc8029035a00c40d180590fbd026e0c48735005208d434a81a9000a06b204bc231045610e204ac3810045016601887cf036e147402c407d90120a6a03ac3a7036501c62e481a480b319140bd81810b4a12bc6454045809a39fa011c023003a0884116823501120d1c02c941f06b20c2402287b728c20252022c32d06b2432486190b92126427c3db8045209a09d486a405981120d1c00e8221045a08d4119815100e2432486190a92126427c17d82d7008a18e4866807510f221d402c88cb262243447d08257095a0aba03ac63526ea0a34413407181120d1c08b803f04b2102c1f6917322da450c31c8367008a076a035c153005243bca0f808902a20d1c035813b022e040409c406ba1923c8418890c280cf3ddc38a8f7280c319ac20c40379ee647f40458717014500d6051955f0e2a47847bb80372269007e0dd802b003e041402780e3016a1efc297849d006a13043f84035820a05340dd87bf0f8e0d7c0d680e30c92034429480b50056060c0b1804f01e64e14008834701163d7c6df8dc31dfe152c2a7854d091e121c0d088510b1d007e00f803505a6015a02dc1490209015e76a8dc506763ad2027c057009e0cd419d8dc080af3b4c6e383371d6d013e75982d31b6d007600e8088807f04ec09e8c1102720b640a1401d807e0d1c14b801d068e038c01f80571186038c15e815b051e0874162827b057a013c0e482bb052202c4315806a80af0b14071836f051e1f1c0ad82bd02ea0d4411c403f803a00340a68089007e038c9bb8347057a04ec0a993ab00e2) (ReplayFast.packedGroup 6 0xde0e98037001d018e4de806280e3022c007406f8a22003a034c6d1001d019e0e992a080cb074c07f405f83a6205202dc1d304a100ce0e9803280b3523c0074057937a09c2029cd61001d01464de92fc809f26f4961404d819e003a025c0a9001d01260e98d3e808b074c6b44043820e003a020c1d30e2100fe0e986d6807b074c36e403b937a139201cc1d31a7900c60e9833e804f074c173401b80020ef416f819701ae07741b893a10646066c00d4021857235aa008c00f03a60b64047400f937a074c00787e90352028c0d6803103fe03ec3bf80210011003e0078b69283e00a45a881eb004e00e4008807902a6054406f80fb000a0d1c85c836301862d0a01cc331004d00464de800f24ce2cd45b38afd005207aca0f820f00222d0c3c381b707c6027c1f58691001100460e9800f16a20f341da87cb0352012c2d880a300722c4406f80d90ba607449c0886110c6091c4a488a30022538201cc2e1245d009e0078b23004e2bf40e9800f0352012c05183f324ce2cd2013c1d30052507c00781a90146054c0c88151004e1b740f3886f21da0b9ca1b87b70309009e0e9941f005206a40a98151001e0644013804b01462c8c35890ad21a20b9c00a81590399009e0e98268801f074c051803912ce00ec00782d504a2499c597400f8352003c01c90ef004e012c2d88911108622dc01d836728d20e8447a86a912ce07840de8b2f283e2c82007c1d3007600e410381eb21de06dc013896701462c24007941f245e0b544e18afa804f074c01c88f50d52259c90381a90096028c57c8b1f004e200c5989267169d00ee0e9810c8073074c0518809137a074c0d6884500522d6c0f583c506ca00e4583815316364dbc90e88b5007603fc1f3835d1b26030c126403b83a6499c0d64039937a074c0d6884516b600a40f5813d06ca0f1490981a90096028c0c383a70b620efc0db8b2d245e1e3440f824d0f0e0edc01c82ef031d00e60e983c510a6210c44f88b7067a0f9c174853901fd00460bb8010806f00e4019403583060262003c007008100b60c1836c803f060c7d9401980622c7200bc0790255004e0c1853680230484016400d8dbe069c025400b801602b49338543137a4d7407481530022258c64b80c1001a012c2a1809f000a0d1c4618d61019a200c903830c8023054c9ae804b001602b493381470022027c002834701160334401920717be33fc1b3811f007500464de800d83fe0332004c7c9000b074c002801100120414006804d012601cc0098089068e005c0c1820f02f606dc0f890ef02ad005e16390c8802700140088009020a0034026809300e60922004c00902ba004a00ac02900a1004e0a48009068e02241038013000a00440a6836f00120d1c0448029054a0dc402780e306be060c075817d029e010c0dd88f7002a04641ab81330f1a011438893a104e606b404581cf02da0cfc18e81e4802b05f4946814e8027052400980050022013c0718009029a0064933832b068e022447a801505ba05f408c81ad01e61c5c392808b018a096c6e483d300650056008800501c6004c00c88f500120d1c044828b002a0b140028011009e060c0be814f06da08fc1b8823b0dc2054c8294015802200140a680a3011602b400483470112038c00980190656499c02784e7002a054c367817d015201d408c86d0802b499c00881b706e2000419f81af0b0a06ec1b785d50f1a0fbc18f4013800a00440a48013002e038c277801504960ef4474401581c2039c26180e3009e005200bc0130292038407384c3000a004402780e305be13bc00ad2fb01e20e2c10a401380a200260048013002200141af8015002e052400f40338ee601f4367401f836e0f7c7dc813301c6053400c9267065623d407981ad01163dcc0b987251092210c36780752715005e00880050012016c1b881530022001400480e3002a0064009926706be00041b78016803305344de86030c8a050200bc14d0656005c7f781ae802f0cac0a68fef035a161400b831e802b0044002800900ae013c0718013029a00541b8836f0002052497d89bd0986499c07493130a5e0c5c36e87bf024a0cac3c68585096e24bc18f40178116083200ac4ef002500260098011000a08bc1b7821d002a00247938049008e0ffc7d54009800a0044009822f06de087400a82290216016492b94c5002e03dc0db8017009a024c039814d00f2067c29a814f0f7e00240d4803709c64b9200bc4a9055d00560bd83df002a01947dc40159e4e01340154013802200140098015069a3c9c04e804d003900560a4835f000a0044009814d002a05ec02b804f01c6130c04e84cb019214bc98980170c8a1efc0a082410ec2184c055401780220014071804f00ae0d7c009801502f6130c29782f10032005c290805e80330d7c002801100260054071814d01ca014c19584cb019202740a9893f01e606b400c80692a8e019c436401580ae013c071814d002a54c44de81490986132c98b8345030623d40fd93130a5e0224065893f0032551c033807118850066071828b011600d40b3401382920044002803d029a038c4de801305ce0dc41af801906de085c01f81530516259c00f86470f1a1ee4195806f035a01140458357046e00cc0b094a880df053401480890c0a0c2c099806f0e4a3dcc8ff913120ee022c183824c80df)) (q (ReplayFast.packedGroup 5 0x75c00d83bd036d006e0d482330d2200fc12780670106077c0288fb5054200ea00ac0050f861f1c0d4838307220e4c00a801b00be02042068083008e1f9403c81f309123c9c707401b800a1f1c116823307f9006600287c703520cc40529437002b08b41c1838f054e08cc1414013800a25f49724011836e06a403880110026105c0278029283e00540c88f20802706a400880590f1a0014071806b0f6e006c876807b006a004c2de8054802301641de8079062a01dc13c8022801706a400581b700f20ef407d8005008601640298315003601dc03980230052154c9998011003200e41b2828e80b300149e8897d081d014e021878d036e01e407d80050352014c071806b0f6e006c87684f500fa00d40098055811201fc28d83472565014e02181b700f203ec03880050592131c20b84c90176013c014941f002a51cc04480531e420e341b2836702765394604404f80f203ec00284170176062c33a81f50592132425f807112fa078c23e842901ba01fc0844043836e01e407d8005059205fc0d487c70f861a44021866b038e131c03084bf03ea50dc0f9801b002200e4024c52d0315010e0db83bd00f20b240d480fb000a1f1c02a804300461b0418a4043808650dc0db807901f606a400383bd059200143e38055056e1fac024804b8d1607d2024c1b700f203ec00287c302fe01f43c3802d0002022400880750236344a021c1b7077a01e416481a901f600143e380550d221f0c038817f0cce018c26584c103ea11f402786eb002201f401c805d0186037402680750236326a01cc2330005003e04f93b88017010c01c800b02a606a44b381c1019a00cc00882b500e2012c1d3800f011e01a2021c3e307d60704002897c8073063400581a9240e03340a98033002201641d38843116e078400c87870121006600c8803016d006601c87ff0091004600887ff00c9002e0a98181035203a49ae83df24ce04cc0058019240e17ec019804b00b2216442b8841109602340fb8005056a01c402182c507ca0d2c0b687070e1a0464045408d8352258c64b80c101ad006612583df26ba03a400c808d03ea049c3868110811b0064005935d24ce03a40a980330096162c046408f823e00c2046c0890352258c64b80c1038201c41a388c31dfd0066005935d0266499c07481532a3e07dc0a28071003200cc02c800f10ae00c44258367023e05b200cc1a303f2049a005d35d0352033400592070032049c0a58088811751d413640878052507c0a8408583a60252035c1d300d5008e0e98022801f10bc007408383a60982040c1d30a0101fe0e9815680fb074c0ea407b83a6049203ac1d30565) (q (ReplayFast.packedGroup 4 0x53bc1ab954e8017001434582010f8e19d400e828b002608f2003c1c12426003a000c00b000206040e08007001f00140d4802d0069001e00781a9056a00140a9808912ce0334019803700e20d1c2d880110f8e1f0c33e87690f0e005400b811f2a56216442b88dd109600940b784110a9e001a00bcced0ff600c2008c1a903b2003c002815312fa005c3f2801103564d140c5401781120d1c03880051dfe004c1ad802b0f6e08cc116853d0fe6048a008c0d1105600442cf851f277600ac01d87b7295214f404881028023007c0818244801f0014064922f0f3625f43754001801e002c0d4800500221f1c000825527fa005c0db40018016000200ac0451ad600841014001800a00443e386910d1611f400a87c32772484c00084bf0306018402481f2800306a40388015002200bc90980050f8e1a2c0fa80cd0d2211f43e18129010e01ec01687870c960ac40db808902a21a6412783f11ebe3d4c1de8001069e1984176836907f6251c0e292e700ba21e402687c10f1e32da00ac00500221f1c0258011000a1f1c11980110032005400d81a9000a1f0c3e386910d1608b40f4828500461f941de800111b60102011c04707ea06a49099401018e1d743f2807903e60214963826e8037004400287c30f8e1a440d4805f010200fc033840d049e) (ReplayFast.packedGroup 2 0x1a9000207040028007011201c41a38009004e016c79d915d055e000c7e1800d00de0d9c066920700d900260e081d90352001c9098183001600243ea847f293a1c1c01e946921de0e0c0db84ef015d002600281830c9600243e1869100ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34775 : (runProg 6 (evenMask 217) (s34775,get4 s34775 0) p34775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h96 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3272 64),Z7085,(R u1 Z3 1)⟩,⟨(R u84 Z969 84),Z4354,(R Z7821 u108 108),(R u84 Z969 84)⟩,⟨Z1735,Z5226,Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z6154,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3506,Z7281,(R u65 Z129 65)⟩,⟨Z1142,(R Z4536 u96 96),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5480,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2651 u20 20),Z6476,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z375 u16 16),Z3738,Z7509,(R Z375 u16 16)⟩,⟨Z1321,(R Z4759 u72 72),Z1321,Z1321⟩,⟨(R Z2053 u39 39),Z5638,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2823 103),Z6736,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4026 u72 72),(R Z7667 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z4890 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5803,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2985 124),Z6872,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,Z7137,(R u65 Z26 65)⟩,⟨(R u84 Z1025 84),Z4406,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),(R Z5262 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z6240,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3574,Z7332,Z247⟩,⟨Z1169,Z4576,Z1169,Z1169⟩,⟨Z1956,Z5526,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6542 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z3797,Z7533,Z476⟩,⟨Z1353,(R Z4801 u72 72),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5662 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u64 Z2849 64),(R Z6772 u108 108),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z724,(R Z4146 u96 96),(R Z7698 u108 108),Z724⟩,⟨Z1500,Z5092,Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5865,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3030 124),(R Z6925 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z7182,(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),Z4455,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1828,Z5305,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6354,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3620,Z7353,(R Z295 u72 72)⟩,⟨Z1199,Z4676,Z1199,Z1199⟩,⟨(R u103 Z2006 103),Z5550,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2770,Z6596,Z2770,Z2770⟩⟩,⟨⟨Z531,Z3857,Z7562,Z531⟩,⟨Z1385,(R Z4825 u72 72),Z1385,Z1385⟩,⟨(R (R u106 Z2188 106) u108 108),Z5707,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2873,Z6825,Z2873,Z2873⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4199,Z7742,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1536 93),(R Z5138 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6002 u108 108),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6974,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,Z7236,(R u1 Z91 1)⟩,⟨Z1108,Z4500,Z1108,Z1108⟩,⟨Z1850,Z5450,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6416,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3672,Z7489,(R u103 Z342 103)⟩,⟨Z1231,Z4707,Z1231,Z1231⟩,⟨(R u103 Z2027 103),Z5597,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2786,Z6656,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z574 12),(R Z3979 u72 72),Z7638,(R u12 Z574 12)⟩,⟨Z1414,(R (R Z4853 u72 72) u96 96),Z1414,Z1414⟩,⟨Z2235,(R Z5743 u96 96),Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6850,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4235,(R Z7778 u108 108),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z5179,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6088,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3206 u128 128),(R Z7020 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3279 64),Z7089,(R u1 Z7 1)⟩,⟨Z980,Z4367,(R Z7828 u108 108),Z980⟩,⟨(R u106 Z1752 106),Z5235,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2506 113),Z6180,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3533,Z7308,(R u12 Z146 12)⟩,⟨Z1146,(R Z4546 u96 96),Z1146,Z1146⟩,⟨Z1936,Z5501,Z1936,Z1936⟩,⟨(R u124 Z2659 124),Z6496,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z406,Z3759,Z7514,Z406⟩,⟨Z1328,(R Z4767 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2059 103),Z5643,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2830 103),(R Z6741 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z688,(R Z4034 u72 72),(R Z7671 u108 108),Z688⟩,⟨(R u93 Z1487 93),(R Z4896 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z5809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2989 106),Z6887,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7150,(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),Z4418,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1809 103),Z5271,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3579,(R Z7336 u108 108),Z262⟩,⟨Z1173,Z4588,Z1173,Z1173⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨Z502,Z3818,Z7541,Z502⟩,⟨Z1357,(R Z4807 u72 72),Z1357,Z1357⟩,⟨(R u106 Z2170 106),Z5670,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2853,(R Z6799 u108 108),Z2853,Z2853⟩⟩,⟨⟨(R Z748 u16 16),Z4152,(R Z7712 u108 108),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),Z5100,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),Z5968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3034 124),Z6949,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,Z7205,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R Z4470 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1832,(R Z5420 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6360,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3637,(R Z7363 u108 108),(R Z299 u72 72)⟩,⟨Z1204,Z4686,Z1204,Z1204⟩,⟨(R u103 Z2010 103),Z5573,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2774,Z6608,Z2774,Z2774⟩⟩,⟨⟨Z556,Z3874,(R Z7598 u108 108),Z556⟩,⟨Z1396,(R Z4832 u72 72),Z1396,Z1396⟩,⟨Z2199,(R Z5713 u96 96),Z2199,Z2199⟩,⟨Z2882,(R Z6832 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4207,(R Z7749 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5144 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6008,Z2382,Z2382⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6979,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R Z7250 u108 108),(R u1 Z101 1)⟩,⟨Z1117,Z4510,Z1117,Z1117⟩,⟨Z1857,(R Z5458 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3679,Z7493,(R u103 Z346 103)⟩,⟨Z1254,Z4716,Z1254,Z1254⟩,⟨Z2041,(R Z5603 u96 96),Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z6676,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z581 12),(R Z3994 u72 72),Z7643,(R u12 Z581 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4858 u72 72) u96 96),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2239 u108 108),(R Z5749 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,Z6854,Z2946,Z2946⟩⟩,⟨⟨Z927,Z4246,Z7785,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6108,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,Z7029,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R Z7100 u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R Z4378 u96 96),Z7844,(R u84 Z1017 84)⟩,⟨Z1765,(R Z5247 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6188,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3545,Z7312,(R u84 Z183 84)⟩,⟨Z1151,(R Z4551 u96 96),Z1151,Z1151⟩,⟨Z1945,Z5508,Z1945,Z1945⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6512,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,Z7520,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4773 u72 72) u96 96),Z1341,Z1341⟩,⟨Z2067,Z5649,Z2067,Z2067⟩,⟨Z2835,(R Z6757 u108 108),Z2835,Z2835⟩⟩,⟨⟨(R Z695 u16 16),(R Z4046 u72 72),Z7676,(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R Z4903 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z5816,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,(R Z6894 u108 108),Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z7158,Z35⟩,⟨(R u84 Z1033 84),(R Z4427 u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1820,Z5276,Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z6272,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3595,Z7340,Z269⟩,⟨Z1184,Z4604,Z1184,Z1184⟩,⟨Z1969,(R Z5537 u96 96),Z1969,Z1969⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨(R Z506 u76 76),Z3829,(R Z7546 u108 108),(R Z506 u76 76)⟩,⟨Z1368,(R Z4813 u72 72),Z1368,Z1368⟩,⟨(R u106 Z2180 106),Z5678,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 Z2858 64),(R Z6811 u108 108),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4171,Z7725,(R u80 Z758 80)⟩,⟨(R u29 Z1508 29),Z5111,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z5988,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3043,Z6953,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,Z7209,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4476,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z5426,Z1836,Z1836⟩,⟨Z2575,Z6372,Z2575,Z2575⟩⟩,⟨⟨Z321,Z3644,(R Z7378 u108 108),Z321⟩,⟨Z1211,Z4691,Z1211,Z1211⟩,⟨(R u103 Z2019 103),Z5579,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6624,Z2778,Z2778⟩⟩,⟨⟨(R Z561 u76 76),Z3880,(R Z7616 u108 108),(R Z561 u76 76)⟩,⟨Z1406,(R (R Z4838 u72 72) u96 96),Z1406,Z1406⟩,⟨Z2210,(R Z5720 u96 96),Z2210,Z2210⟩,⟨Z2889,Z6840,Z2889,Z2889⟩⟩,⟨⟨Z883,Z4214,Z7757,Z883⟩,⟨(R u29 Z1566 29),Z5152,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6024,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6994 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,Z7259,(R u65 Z115 65)⟩,⟨Z1122,(R Z4516 u96 96),Z1122,Z1122⟩,⟨(R Z1866 u108 108),(R Z5463 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2613 113),Z6452,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3716,Z7501,Z357⟩,⟨(R u93 Z1286 93),Z4730,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,Z5608,Z2045,Z2045⟩,⟨Z2815,Z6692,Z2815,Z2815⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4002 u72 72),Z7652,(R (R u12 Z588 12) u16 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4864 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u12 Z2249 12),Z5775,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2968 u60 60),Z6861,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z954,Z4314,(R Z7798 u108 108),Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u16 16),Z6124,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3258 u128 128),Z7056,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z7128,(R u65 Z22 65)⟩,⟨(R u84 Z1021 84),Z4387,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1787 u39 39),Z5256,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6220,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,Z7320,(R u65 Z221 65)⟩,⟨Z1158,Z4565,Z1158,Z1158⟩,⟨Z1949,Z5517,Z1949,Z1949⟩,⟨Z2681,Z6528,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3774,Z7525,Z459⟩,⟨Z1348,(R Z4780 u72 72),Z1348,Z1348⟩,⟨(R Z2082 u72 72),(R Z5657 u96 96),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2844,Z6766,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z711 80),Z4135,Z7688,(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),Z5088,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z5858,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3023 u60 60),(R Z6910 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7174,(R u1 Z39 1)⟩,⟨(R u84 Z1037 84),Z4450,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1824,Z5299,Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6288,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z3616,(R Z7346 u108 108),Z290⟩,⟨Z1195,Z4618,Z1195,Z1195⟩,⟨Z1974,Z5545,Z1974,Z1974⟩,⟨Z2763,Z6580,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z518 12),Z3852,Z7552,(R u12 Z518 12)⟩,⟨Z1380,(R Z4817 u72 72),Z1380,Z1380⟩,⟨(R (R u106 Z2184 106) u108 108),Z5700,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2867,Z6821,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4182,Z7736,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5123,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z5996,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3082 124),Z6957,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,Z7228,(R u65 Z71 65)⟩,⟨Z1096,Z4495,Z1096,Z1096⟩,⟨Z1843,Z5439,Z1843,Z1843⟩,⟨(R u49 Z2579 49),Z6380,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3651,Z7383,(R Z325 u39 39)⟩,⟨Z1221,Z4702,Z1221,Z1221⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2782,(R Z6640 u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z567 12),Z3884,Z7634,(R u12 Z567 12)⟩,⟨Z1410,(R Z4845 u72 72),Z1410,Z1410⟩,⟨Z2229,(R Z5738 u96 96),Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z6844,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z906 u20 20),Z4230,Z7770,(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z5159,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6068,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3169 64),Z7003,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R Z7273 u108 108),(R u65 Z125 65)⟩,⟨Z1134,(R Z4531 u96 96),Z1134,Z1134⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5471,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),Z6464,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z365,Z3724,(R Z7505 u108 108),Z365⟩,⟨(R u93 Z1299 93),(R Z4755 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2049,Z5619,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z6715,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4011 u72 72),Z7657,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R Z4872 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5782,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2976 124),(R Z6866 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4335,Z7810,(R Z960 u20 20)⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u49 Z2490 49),Z6140,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R Z7061 u108 108),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3273 64),Z7086,(R u1 Z4 1)⟩,⟨(R u84 Z970 84),Z4355,(R Z7823 u108 108),(R u84 Z970 84)⟩,⟨(R Z1736 u42 42),Z5229,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2496 49),Z6156,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3527,Z7285,(R u65 Z130 65)⟩,⟨Z1143,(R Z4538 u96 96),Z1143,Z1143⟩,⟨Z1924,Z5495,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),Z6480,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3741,Z7510,(R Z377 u16 16)⟩,⟨Z1322,(R Z4762 u72 72),Z1322,Z1322⟩,⟨(R Z2055 u39 39),Z5639,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2827 103),Z6738,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4030 u72 72),(R Z7668 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z4892 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5805,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6874,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R Z7138 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),Z4407,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1798 103),(R Z5264 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),Z6244,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3575,Z7333,Z249⟩,⟨Z1170,Z4583,Z1170,Z1170⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z6544 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z3799,Z7534,Z491⟩,⟨Z1354,(R (R Z4802 u72 72) u96 96),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5663,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,Z6794,Z2850,Z2850⟩⟩,⟨⟨(R Z745 u16 16),(R Z4147 u96 96),Z7699,(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5096,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3031 124),Z6946,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,Z7202,(R u1 Z44 1)⟩,⟨Z1042,Z4462,Z1042,Z1042⟩,⟨Z1829,Z5308,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6355,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3632,(R Z7355 u108 108),(R Z296 u72 72)⟩,⟨Z1200,Z4678,Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z5553,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2771,(R Z6602 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z550,Z3861,(R Z7571 u108 108),Z550⟩,⟨Z1386,(R (R Z4827 u72 72) u96 96),Z1386,Z1386⟩,⟨Z2189,(R Z5708 u96 96),Z2189,Z2189⟩,⟨Z2876,Z6826,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4202,Z7743,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z5139 u96 96),Z1553,Z1553⟩,⟨(R u109 Z2363 109),(R Z6003 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6975 u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R Z7241 u108 108),(R u1 Z92 1)⟩,⟨Z1111,Z4506,Z1111,Z1111⟩,⟨Z1851,Z5452,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6420,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z3674,Z7490,Z343⟩,⟨(R u84 Z1234 84),Z4708,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2028 103),(R Z5598 u96 96),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2787,Z6660,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z575 12),(R Z3982 u72 72),Z7639,(R u12 Z575 12)⟩,⟨(R u12 Z1416 12),(R (R Z4854 u72 72) u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2236 u108 108),(R Z5745 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2934 113),Z6851,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4236,(R Z7780 u108 108),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z5181,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z6092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3207 u128 128),Z7022,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3280 64),Z7090,(R u1 Z8 1)⟩,⟨Z981,Z4370,Z7833,Z981⟩,⟨(R u106 Z1755 106),Z5237,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2507 113),Z6184,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3536,Z7309,(R u12 Z159 12)⟩,⟨Z1147,(R Z4547 u96 96),Z1147,Z1147⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6500,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R Z7515 u108 108),(R u65 Z434 65)⟩,⟨Z1330,(R Z4769 u72 72),Z1330,Z1330⟩,⟨(R u103 Z2061 103),Z5645,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2831,Z6748,Z2831,Z2831⟩⟩,⟨⟨(R Z692 u16 16),(R Z4035 u72 72),Z7673,(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R Z4897 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z5810,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u106 Z2991 106),Z6889,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z7152 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),Z4419,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1815,Z5272,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6260,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3585,Z7337,Z263⟩,⟨Z1178,Z4599,Z1178,Z1178⟩,⟨Z1964,(R Z5532 u96 96),Z1964,Z1964⟩,⟨Z2744,Z6556,Z2744,Z2744⟩⟩,⟨⟨(R u106 Z503 106),Z3821,Z7542,(R u106 Z503 106)⟩,⟨Z1359,(R Z4809 u72 72),Z1359,Z1359⟩,⟨(R u106 Z2171 106),Z5671,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u64 Z2855 64),Z6801,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4155,(R Z7713 u108 108),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5101,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z5980,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3035 124),Z6950,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7206,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R Z4471 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5421,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3639,Z7364,Z300⟩,⟨Z1205,Z4687,Z1205,Z1205⟩,⟨(R u103 Z2013 103),Z5575,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6612,Z2775,Z2775⟩⟩,⟨⟨Z557,Z3875,Z7601,Z557⟩,⟨Z1400,(R Z4834 u72 72),Z1400,Z1400⟩,⟨Z2203,(R Z5715 u96 96),Z2203,Z2203⟩,⟨Z2885,Z6834,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4210 u96 96),(R Z7750 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5146 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z6012,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6985 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,Z7251,(R u1 Z102 1)⟩,⟨Z1118,Z4511,Z1118,Z1118⟩,⟨Z1860,(R Z5459 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3689,(R Z7494 u108 108),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),Z4718,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R Z5604 u96 96),Z2042,Z2042⟩,⟨(R Z2811 u39 39),Z6680,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z585 12),(R Z3995 u72 72),Z7644,(R u12 Z585 12)⟩,⟨(R u84 Z1441 84),(R Z4859 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2240 u108 108),(R Z5752 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2953,(R Z6856 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z934,Z4247,Z7789,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6114,Z2435,Z2435⟩,⟨(R u64 Z3216 64),Z7039,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z7110,(R u65 Z19 65)⟩,⟨(R u84 Z1018 84),(R Z4379 u96 96),Z7846,(R u84 Z1018 84)⟩,⟨Z1773,Z5248,Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z6200,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3546,(R Z7313 u108 108),(R (R Z189 u72 72) u76 76)⟩,⟨Z1154,(R Z4552 u96 96),Z1154,Z1154⟩,⟨Z1946,Z5511,Z1946,Z1946⟩,⟨(R u124 Z2671 124),Z6516,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,Z7522,(R u65 Z447 65)⟩,⟨Z1343,(R Z4774 u72 72),Z1343,Z1343⟩,⟨Z2068,Z5652,Z2068,Z2068⟩,⟨Z2840,Z6759,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z708 80),(R Z4047 u72 72),Z7678,(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5853,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6901,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z7159,(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),Z4431,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6276,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3613,Z7341,Z270⟩,⟨Z1190,Z4607,Z1190,Z1190⟩,⟨Z1971,(R Z5538 u96 96),Z1971,Z1971⟩,⟨Z2754,(R Z6574 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z512,Z3830,(R Z7547 u108 108),Z512⟩,⟨Z1369,(R Z4814 u72 72),Z1369,Z1369⟩,⟨(R u106 Z2181 106),Z5694,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2859,Z6818,Z2859,Z2859⟩⟩,⟨⟨Z776,Z4172,Z7733,Z776⟩,⟨(R u29 Z1509 29),Z5117,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z5990,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3044,Z6954,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z7211,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4479,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5427,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6377,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3645,(R Z7379 u108 108),(R Z322 u39 39)⟩,⟨Z1215,Z4694,Z1215,Z1215⟩,⟨(R u103 Z2020 103),Z5580,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2779,(R Z6630 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R Z562 u76 76),Z3881,Z7618,(R Z562 u76 76)⟩,⟨Z1407,(R Z4839 u72 72),Z1407,Z1407⟩,⟨Z2211,(R Z5721 u96 96),Z2211,Z2211⟩,⟨(R Z2890 u128 128),(R Z6841 u108 108),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z900,Z4215,Z7761,Z900⟩,⟨(R u29 Z1567 29),Z5153,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6052,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6995,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z7260,(R u65 Z116 65)⟩,⟨Z1124,(R Z4518 u96 96),Z1124,Z1124⟩,⟨(R Z1868 u108 108),Z5464,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z3718,Z7502,Z359⟩,⟨(R u93 Z1287 93),Z4731,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2046,Z5612,Z2046,Z2046⟩,⟨(R u103 Z2816 103),Z6696,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4003 u72 72),(R Z7653 u108 108),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z4866 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),Z5777,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6863 u108 108),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4326 u96 96),(R Z7801 u108 108),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5213,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),Z6128,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3259 u128 128),Z7057,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z7129,(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),Z4398,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1788 u39 39),Z5257,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z6226,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3566,Z7321,(R u65 Z226 65)⟩,⟨Z1160,Z4567,Z1160,Z1160⟩,⟨Z1950,Z5519,Z1950,Z1950⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3793,Z7527,(R u12 Z460 12)⟩,⟨Z1349,(R Z4782 u72 72),Z1349,Z1349⟩,⟨Z2083,(R Z5658 u96 96),Z2083,Z2083⟩,⟨(R u64 Z2845 64),Z6767,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4139,(R Z7690 u108 108),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),Z5089,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z5859,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3026 124),Z6915,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,Z7176,(R u1 Z40 1)⟩,⟨(R u84 Z1038 84),Z4451,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1825,Z5301,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3617,Z7347,Z291⟩,⟨Z1196,Z4619,Z1196,Z1196⟩,⟨Z1975,Z5546,Z1975,Z1975⟩,⟨Z2764,Z6584,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z519 12),Z3854,Z7553,(R u12 Z519 12)⟩,⟨Z1381,(R Z4820 u72 72),Z1381,Z1381⟩,⟨(R (R u106 Z2185 106) u108 108),Z5701,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2869,(R Z6822 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4183,Z7737,(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1533 93),Z5128,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z5998,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3087 124),Z6960,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z7229,Z88⟩,⟨Z1101,Z4496,Z1101,Z1101⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6404,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3654,Z7384,(R Z326 u39 39)⟩,⟨(R Z1224 u20 20),Z4703,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2024 103),Z5588,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2783,(R Z6644 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z568 12),Z3885,Z7635,(R u12 Z568 12)⟩,⟨Z1411,(R Z4847 u72 72),Z1411,Z1411⟩,⟨Z2230,(R Z5739 u96 96),Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4231,Z7771,(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),Z5161,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z6072,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z7011,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R Z7274 u108 108),(R u65 Z126 65)⟩,⟨Z1135,(R Z4532 u96 96),Z1135,Z1135⟩,⟨(R u109 Z1905 109),Z5472,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R Z6468 u108 108),Z2626,Z2626⟩⟩,⟨⟨Z366,Z3729,Z7506,Z366⟩,⟨Z1304,(R Z4756 u72 72),Z1304,Z1304⟩,⟨Z2050,Z5621,Z2050,Z2050⟩,⟨Z2820,Z6719,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4012 u72 72),Z7658,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1476 29),(R Z4874 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z5784,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2978 106),(R Z6867 u108 108),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z962,Z4350,(R Z7818 u108 108),Z962⟩,⟨Z1724,Z5222,Z1724,Z1724⟩,⟨(R u49 Z2491 49),(R Z6144 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3266 64),Z7082,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3274 64),Z7087,(R u1 Z5 1)⟩,⟨(R u84 Z971 84),Z4362,(R Z7824 u108 108),(R u84 Z971 84)⟩,⟨(R Z1737 u42 42),Z5231,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2497 49),Z6160,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z139,Z3528,Z7288,Z139⟩,⟨Z1144,(R Z4539 u96 96),Z1144,Z1144⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨(R (R Z2653 u20 20) u60 60),Z6484,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3756,Z7512,(R Z378 u16 16)⟩,⟨Z1323,(R Z4764 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2057 103),Z5641,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2828,Z6739,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4031 u72 72),(R Z7669 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z4893 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),Z5806,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z2987 124),Z6875,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,Z7139,(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),Z4414,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1799,(R Z5266 u96 96),Z1799,Z1799⟩,⟨Z2522,Z6248,Z2522,Z2522⟩⟩,⟨⟨Z250,Z3577,Z7334,Z250⟩,⟨Z1171,Z4584,Z1171,Z1171⟩,⟨Z1961,Z5528,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z6546,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3800,(R Z7539 u108 108),(R u106 Z492 106)⟩,⟨Z1355,(R Z4803 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2851 64),Z6795,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4149,Z7703,(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5097,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z5871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3032 124),Z6947,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,Z7203,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4466,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5309,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6356,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3633,Z7357,(R Z297 u72 72)⟩,⟨Z1201,Z4679,Z1201,Z1201⟩,⟨(R u103 Z2008 103),Z5555,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2772,(R Z6604 u108 108),Z2772,Z2772⟩⟩,⟨⟨Z551,Z3866,Z7573,Z551⟩,⟨Z1392,(R Z4828 u72 72),Z1392,Z1392⟩,⟨Z2197,(R Z5711 u96 96),Z2197,Z2197⟩,⟨Z2878,Z6827,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4203,Z7746,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5142 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z6004 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6976,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3464,Z7244,(R u1 Z99 1)⟩,⟨Z1114,Z4507,Z1114,Z1114⟩,⟨Z1854,(R Z5454 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z6424 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3675,Z7491,(R u103 Z344 103)⟩,⟨(R u84 Z1240 84),Z4714,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2029 103),(R Z5599 u96 96),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,Z6664,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z579 12),(R Z3990 u72 72),Z7640,(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),(R (R Z4855 u72 72) u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2237 u108 108),(R Z5746 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2939 113),Z6852,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4238,Z7782,(R u84 Z924 84)⟩,⟨(R u64 Z1624 64),Z5182,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6096,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3208 u128 128),Z7023,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3284 64),Z7091,(R u1 Z11 1)⟩,⟨Z988,Z4374,Z7834,Z988⟩,⟨(R u106 Z1758 106),Z5242,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2508 113),Z6185,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3540,Z7310,(R Z164 u20 20)⟩,⟨Z1148,(R Z4548 u96 96),Z1148,Z1148⟩,⟨Z1942,Z5504,Z1942,Z1942⟩,⟨(R u124 Z2665 124),Z6504,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7516,(R u65 Z440 65)⟩,⟨Z1332,(R Z4770 u72 72),Z1332,Z1332⟩,⟨(R u103 Z2062 103),Z5646,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2832 103),Z6752,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4042 u72 72),Z7674,(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),(R Z4899 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z5812,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,Z6890,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z7154 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),Z4422,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1818,Z5273,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6264,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3589,Z7338,Z267⟩,⟨Z1180,Z4600,Z1180,Z1180⟩,⟨Z1966,(R Z5533 u96 96),Z1966,Z1966⟩,⟨Z2748,Z6562,Z2748,Z2748⟩⟩,⟨⟨(R u106 Z504 106),Z3823,Z7543,(R u106 Z504 106)⟩,⟨Z1360,(R Z4811 u72 72),Z1360,Z1360⟩,⟨(R u106 Z2172 106),Z5674,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2856,Z6806,Z2856,Z2856⟩⟩,⟨⟨(R u80 Z756 80),Z4166,(R Z7714 u108 108),(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),Z5105,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z5982,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3038,Z6951,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,Z7207,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z4472 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5422,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6368,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z306,Z3641,(R Z7370 u108 108),Z306⟩,⟨Z1209,Z4688,Z1209,Z1209⟩,⟨(R u103 Z2015 103),Z5576,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,Z6616,Z2776,Z2776⟩⟩,⟨⟨(R Z559 u76 76),Z3877,(R Z7612 u108 108),(R Z559 u76 76)⟩,⟨Z1402,(R Z4836 u72 72),Z1402,Z1402⟩,⟨Z2206,(R Z5716 u96 96),Z2206,Z2206⟩,⟨(R Z2887 u128 128),Z6835,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4211 u96 96),(R Z7752 u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5147 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z6016,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6987,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,Z7255,(R u1 Z103 1)⟩,⟨Z1119,(R Z4514 u96 96),Z1119,Z1119⟩,⟨Z1863,(R Z5460 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3690,Z7495,Z354⟩,⟨(R u29 Z1260 29),Z4719,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2043,(R Z5606 u96 96),Z2043,Z2043⟩,⟨(R Z2812 u39 39),Z6682,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z3998 u72 72),(R Z7645 u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1443 124),(R Z4862 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨Z2964,Z6857,Z2964,Z2964⟩⟩,⟨⟨Z936,Z4250,Z7792,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2449 64),Z6116,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3237,Z7051,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R Z7111 u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),Z4383,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1774,Z5249,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z6208 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3547,Z7314,Z194⟩,⟨Z1155,Z4555,Z1155,Z1155⟩,⟨Z1947,Z5515,Z1947,Z1947⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6520,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3767,Z7523,(R u65 Z452 65)⟩,⟨Z1345,(R Z4775 u72 72),Z1345,Z1345⟩,⟨Z2070,(R Z5653 u96 96),Z2070,Z2070⟩,⟨Z2841,Z6760,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z709 80),Z4123,Z7679,(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),Z5063,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z5855,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3020 u60 60),Z6903,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7163,(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),Z4432,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1822,Z5281,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6280,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z281,Z3614,Z7344,Z281⟩,⟨Z1191,Z4614,Z1191,Z1191⟩,⟨Z1972,(R Z5540 u96 96),Z1972,Z1972⟩,⟨Z2756,(R Z6576 u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u12 Z513 12),Z3843,(R Z7548 u108 108),(R u12 Z513 12)⟩,⟨Z1374,(R (R Z4815 u72 72) u96 96),Z1374,Z1374⟩,⟨(R u106 Z2182 106),Z5696,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u64 Z2860 64),Z6819,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4174,(R Z7734 u108 108),(R u80 Z807 80)⟩,⟨(R u29 Z1510 29),Z5118,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5992,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3051,Z6955,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,Z7225,(R u65 Z69 65)⟩,⟨Z1091,Z4490,Z1091,Z1091⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6378,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3647,(R Z7380 u108 108),(R Z323 u39 39)⟩,⟨Z1216,Z4695,Z1216,Z1216⟩,⟨(R u103 Z2021 103),Z5582,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,(R Z6632 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z563 u76 76),Z3882,Z7625,(R Z563 u76 76)⟩,⟨Z1408,(R Z4840 u72 72),Z1408,Z1408⟩,⟨Z2212,(R Z5723 u96 96),Z2212,Z2212⟩,⟨(R Z2891 u128 128),Z6842,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z901,Z4216,Z7764,Z901⟩,⟨(R u29 Z1568 29),Z5155,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z6055,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6999,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,Z7270,(R u65 Z117 65)⟩,⟨Z1125,(R Z4519 u96 96),Z1125,Z1125⟩,⟨(R Z1869 u108 108),Z5467,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2615 113),Z6460,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3719,Z7503,Z360⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z5613,Z2047,Z2047⟩,⟨Z2817,Z6713,Z2817,Z2817⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4006 u72 72) u96 96),Z7654,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1470 29),(R Z4867 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),Z5778,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z2973 124),(R Z6864 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4327 u96 96),Z7803,(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5216,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2476 80),Z6132,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3260 u128 128),Z7058,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R Z7130 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z1023 84),Z4403,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R Z5258 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6228,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3569,Z7323,(R u65 Z232 65)⟩,⟨Z1165,Z4568,Z1165,Z1165⟩,⟨Z1951,(R Z5521 u96 96),Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3794,Z7531,Z465⟩,⟨Z1350,(R Z4799 u72 72),Z1350,Z1350⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5659 u96 96),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2846,Z6768,Z2846,Z2846⟩⟩,⟨⟨Z715,Z4142,Z7691,Z715⟩,⟨(R u93 Z1498 93),Z5090,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z5862,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3028 124),Z6918,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,Z7177,(R u1 Z41 1)⟩,⟨(R u84 Z1039 84),Z4452,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1826,Z5302,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6352,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3618,Z7349,Z293⟩,⟨Z1197,Z4674,Z1197,Z1197⟩,⟨Z1976,Z5547,Z1976,Z1976⟩,⟨Z2768,Z6588,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z522 12),Z3855,Z7555,(R u12 Z522 12)⟩,⟨Z1383,(R Z4822 u72 72),Z1383,Z1383⟩,⟨(R (R u106 Z2186 106) u108 108),Z5703,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2870,Z6823,Z2870,Z2870⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4186,Z7739,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1534 93),Z5132,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6000,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3093 124),Z6972,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R Z7231 u108 108),(R u1 Z89 1)⟩,⟨Z1105,Z4498,Z1105,Z1105⟩,⟨Z1847,Z5444,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3656,Z7386,Z340⟩,⟨(R Z1226 u20 20),Z4704,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2025 103),Z5593,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2784,(R Z6646 u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z569 12),Z3886,(R Z7636 u108 108),(R u12 Z569 12)⟩,⟨Z1412,(R (R Z4849 u72 72) u96 96),Z1412,Z1412⟩,⟨Z2232,(R Z5741 u96 96),Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z6848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4232,(R Z7776 u108 108),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),Z5163,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z6080,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3201,(R Z7016 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z7276 u108 108),(R u65 Z127 65)⟩,⟨Z1137,(R Z4534 u96 96),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z5475,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6472,Z2628,Z2628⟩⟩,⟨⟨Z369,Z3733,Z7507,Z369⟩,⟨Z1307,(R (R Z4757 u72 72) u96 96),Z1307,Z1307⟩,⟨(R Z2051 u39 39),Z5623,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2821 103),Z6723,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4013 u72 72),(R Z7660 u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),(R Z4875 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5785,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2983 124),Z6869,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4351,(R Z7819 u108 108),(R u84 Z967 84)⟩,⟨(R Z1733 u42 42),Z5223,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3267 64),Z7083,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3278 64),(R Z7088 u108 108),(R u1 Z6 1)⟩,⟨Z979,Z4366,(R Z7825 u108 108),Z979⟩,⟨(R u106 Z1749 106),Z5234,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2505 49),Z6164,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z141,Z3531,Z7307,Z141⟩,⟨Z1145,(R Z4540 u96 96),Z1145,Z1145⟩,⟨Z1934,Z5499,Z1934,Z1934⟩,⟨(R (R Z2654 u20 20) u60 60),Z6488,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z3758,Z7513,(R Z379 u16 16)⟩,⟨Z1327,(R Z4766 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2058 103),Z5642,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2829 103),Z6740,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z671,(R Z4032 u72 72),(R Z7670 u108 108),Z671⟩,⟨(R u93 Z1486 93),(R Z4894 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z5807,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6876,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7145 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),Z4415,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1808 103),(R Z5267 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),Z6252,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3578,Z7335,Z261⟩,⟨Z1172,Z4587,Z1172,Z1172⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z495 106),Z3813,Z7540,(R u106 Z495 106)⟩,⟨Z1356,(R Z4804 u72 72),Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z6798,Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),Z4151,Z7710,(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5098,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨(R u124 Z3033 124),Z6948,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,Z7204,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),Z4467,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1831,Z5312,Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3635,Z7360,Z298⟩,⟨Z1203,Z4680,Z1203,Z1203⟩,⟨(R u103 Z2009 103),Z5557,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,Z6606,Z2773,Z2773⟩⟩,⟨⟨Z555,Z3868,(R Z7590 u108 108),Z555⟩,⟨Z1394,(R Z4829 u72 72),Z1394,Z1394⟩,⟨Z2198,(R Z5712 u96 96),Z2198,Z2198⟩,⟨Z2879,Z6830,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R Z7748 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5143 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6006,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6977,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z7248,(R u1 Z100 1)⟩,⟨Z1116,Z4508,Z1116,Z1116⟩,⟨Z1856,(R Z5455 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3677,Z7492,(R u103 Z345 103)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4715,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2030,(R Z5602 u96 96),Z2030,Z2030⟩,⟨Z2809,Z6668,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z580 12),(R Z3991 u72 72),Z7641,(R u12 Z580 12)⟩,⟨(R u12 Z1425 12),(R (R Z4857 u72 72) u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2238 u108 108),(R Z5748 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2942,Z6853,Z2942,Z2942⟩⟩,⟨⟨Z926,Z4239,Z7783,Z926⟩,⟨(R Z1627 u16 16),Z5185,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6104,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3209,Z7027,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z7093,(R u1 Z12 1)⟩,⟨(R u84 Z1016 84),Z4375,Z7835,(R u84 Z1016 84)⟩,⟨Z1761,Z5243,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6187,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3542,Z7311,(R u84 Z177 84)⟩,⟨Z1149,(R Z4550 u96 96),Z1149,Z1149⟩,⟨Z1944,Z5505,Z1944,Z1944⟩,⟨(R u124 Z2668 124),(R Z6508 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,Z7518,(R u65 Z441 65)⟩,⟨Z1336,(R Z4772 u72 72),Z1336,Z1336⟩,⟨(R u103 Z2064 103),Z5648,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2833 103),Z6753,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4043 u72 72),Z7675,(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4900 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,Z6893,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z7156 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z1032 84),(R Z4426 u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1819,Z5275,Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R Z6268 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3591,Z7339,Z268⟩,⟨Z1181,Z4603,Z1181,Z1181⟩,⟨Z1967,(R Z5536 u96 96),Z1967,Z1967⟩,⟨Z2749,Z6564,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z505 106),Z3825,Z7544,(R u106 Z505 106)⟩,⟨Z1362,(R Z4812 u72 72),Z1362,Z1362⟩,⟨(R u106 Z2179 106),Z5676,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u64 Z2857 64),Z6809,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4167,(R Z7716 u108 108),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),Z5109,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z5984,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,(R Z6952 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R Z7208 u108 108),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4475,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5425,Z1835,Z1835⟩,⟨Z2574,Z6370,Z2574,Z2574⟩⟩,⟨⟨Z308,Z3642,(R Z7377 u108 108),Z308⟩,⟨Z1210,Z4690,Z1210,Z1210⟩,⟨(R u103 Z2016 103),Z5577,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6620,Z2777,Z2777⟩⟩,⟨⟨(R Z560 u76 76),Z3879,(R Z7614 u108 108),(R Z560 u76 76)⟩,⟨Z1403,(R Z4837 u72 72),Z1403,Z1403⟩,⟨Z2209,(R Z5719 u96 96),Z2209,Z2209⟩,⟨(R Z2888 u128 128),Z6839,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4212 u96 96),Z7754,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5151,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z6022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6992,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R Z7258 u108 108),(R u1 Z104 1)⟩,⟨Z1121,(R Z4515 u96 96),Z1121,Z1121⟩,⟨(R Z1865 u108 108),(R Z5462 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z356,Z3691,Z7498,Z356⟩,⟨(R u93 Z1281 93),Z4720,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R Z5607 u96 96),Z2044,Z2044⟩,⟨(R Z2813 u39 39),Z6684,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z3999 u72 72),Z7646,(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4863 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2247,Z5760,Z2247,Z2247⟩,⟨(R (R Z2967 u42 42) u60 60),Z6858,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z953,Z4251,(R Z7797 u108 108),Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5208,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2452 64),Z6120,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3255,Z7054,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R Z7121 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1020 84),Z4384,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1786 u39 39),Z5254,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6212,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,Z7316,(R u1 Z195 1)⟩,⟨Z1156,Z4556,Z1156,Z1156⟩,⟨Z1948,Z5516,Z1948,Z1948⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6524,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z455,Z3773,(R Z7524 u108 108),Z455⟩,⟨Z1347,(R Z4778 u72 72),Z1347,Z1347⟩,⟨Z2073,(R Z5654 u96 96),Z2073,Z2073⟩,⟨(R u64 Z2842 64),Z6765,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z710 80),Z4131,Z7680,(R u80 Z710 80)⟩,⟨(R u93 Z1495 93),Z5067,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z5856,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u60 60),Z6905,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3384,Z7165,(R u1 Z38 1)⟩,⟨(R u84 Z1036 84),Z4435,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1823,Z5283,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z282,Z3615,Z7345,Z282⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1973,(R Z5541 u96 96),Z1973,Z1973⟩,⟨Z2762,Z6578,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z516 12),Z3847,(R Z7550 u108 108),(R u12 Z516 12)⟩,⟨Z1375,(R Z4816 u72 72),Z1375,Z1375⟩,⟨(R (R u106 Z2183 106) u108 108),Z5698,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2863,Z6820,Z2863,Z2863⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4175,Z7735,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1531 93),Z5121,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z5994,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3080 124),Z6956,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7227,(R u65 Z70 65)⟩,⟨Z1095,Z4494,Z1095,Z1095⟩,⟨Z1840,Z5434,Z1840,Z1840⟩,⟨(R u49 Z2578 49),Z6379,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3649,(R Z7381 u108 108),(R Z324 u39 39)⟩,⟨Z1217,Z4696,Z1217,Z1217⟩,⟨(R u103 Z2022 103),Z5583,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2781,(R Z6636 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z564,Z3883,Z7633,Z564⟩,⟨Z1409,(R Z4843 u72 72),Z1409,Z1409⟩,⟨Z2215,(R Z5724 u96 96),Z2215,Z2215⟩,⟨(R Z2892 u128 128),Z6843,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4219,(R Z7769 u108 108),(R Z905 u20 20)⟩,⟨(R u29 Z1569 29),Z5156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z6057,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R Z7002 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R Z7272 u108 108),(R u65 Z118 65)⟩,⟨Z1133,(R Z4530 u96 96),Z1133,Z1133⟩,⟨(R Z1870 u108 108),Z5469,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2616 113),Z6462,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3722,Z7504,Z363⟩,⟨(R u93 Z1293 93),(R Z4753 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,Z5616,Z2048,Z2048⟩,⟨Z2818,Z6714,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4007 u72 72) u96 96),Z7655,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),(R Z4870 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5781,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6865 u108 108),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4332,Z7806,(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6136,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3261 u128 128),Z7059,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7131,(R u65 Z25 65)⟩,⟨(R u84 Z1024 84),Z4404,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u39 39),(R Z5259 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z6238,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3572,(R Z7325 u108 108),Z244⟩,⟨Z1167,Z4575,Z1167,Z1167⟩,⟨Z1953,Z5522,Z1953,Z1953⟩,⟨(R u113 Z2713 113),Z6540,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3795,(R Z7532 u108 108),(R u12 Z471 12)⟩,⟨Z1352,(R Z4800 u72 72),Z1352,Z1352⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5661 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2847,Z6770,Z2847,Z2847⟩⟩,⟨⟨Z722,Z4143,Z7695,Z722⟩,⟨(R u93 Z1499 93),(R Z5091 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z5864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3029 124),Z6921,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3394,(R Z7181 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1040 84),Z4454,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1827,Z5303,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z6353,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3619,Z7351,(R Z294 u72 72)⟩,⟨Z1198,Z4675,Z1198,Z1198⟩,⟨(R u103 Z2004 103),Z5549,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2769,Z6592,Z2769,Z2769⟩⟩,⟨⟨Z525,Z3856,Z7559,Z525⟩,⟨Z1384,(R Z4824 u72 72),Z1384,Z1384⟩,⟨(R u106 Z2187 106),Z5704,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2872,Z6824,Z2872,Z2872⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4187,(R Z7741 u108 108),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1535 93),Z5134,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6001 u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6973,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z7233,(R u1 Z90 1)⟩,⟨Z1107,Z4499,Z1107,Z1107⟩,⟨Z1848,Z5445,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6412,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3671,Z7390,(R u103 Z341 103)⟩,⟨(R u84 Z1228 84),Z4706,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2026 103),Z5594,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2785,(R Z6648 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z573 12),(R Z3978 u72 72),Z7637,(R u12 Z573 12)⟩,⟨Z1413,(R (R Z4850 u72 72) u96 96),Z1413,Z1413⟩,⟨Z2233,(R Z5742 u96 96),Z2233,Z2233⟩,⟨(R u113 Z2928 113),(R Z6849 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4234,(R Z7777 u108 108),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),Z5164,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6084,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3205 u128 128),(R Z7017 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,Z7278,(R u65 Z128 65)⟩,⟨Z1140,(R Z4535 u96 96),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5477,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6473,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z372,Z3735,Z7508,Z372⟩,⟨Z1316,(R Z4758 u72 72),Z1316,Z1316⟩,⟨(R Z2052 u39 39),Z5624,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2822,(R Z6724 u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4015 u72 72),Z7665,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1479 29),(R Z4889 u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2300 45),Z5788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6870,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4352,(R Z7820 u108 108),(R u84 Z968 84)⟩,⟨(R Z1734 u42 42),(R Z5224 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2494 49),Z6152,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3268 64),Z7084,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34775 ok34775)
