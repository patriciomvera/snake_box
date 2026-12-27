import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s41114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372058511608756486326) (lf 135250937036836) (lf 57349)) (node (lf 88255274378863047984037892) (lf 918841536031588368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 131953610063926) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 137998239399950) (lf 15101305045) (lf 15101305045))) (node (node (lf 13355835527) (lf 1843393) (lf 130857722298476) (lf 13355835527)) (node (lf 3154468875) (lf 963877533244899358) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964805) (lf 6420241649148895789096) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 16845930564) (lf 7852630117) (lf 7852630117))) (node (node (lf 17043571204107) (lf 3457325) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412517) (lf 1008923977362178134) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 9371810775139363586092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 78074452492296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 94568603549726) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 127552879132686) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1335431) (lf 16443449529) (lf 9076843009546522525732) (lf 1335431)) (node (lf 30239724216359) (lf 13087653934) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 138551887888456) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743))) (node (node (lf 110512261111943) (lf 3514795) (lf 1062957271447371844) (lf 110512261111943)) (node (lf 11068532865973856059404) (lf 1134999476013858856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 8264952085320225423400) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 16846340214) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956871) (lf 3473723) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 105562780467216) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418129) (lf 8265006131814288850990) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 882780299124572168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 3342697) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 100066832859176) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 9371954912317672259668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 8560027921910960783380) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483200005) (lf 14020088513050138345532) (lf 8560262118987189125158) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 13690830915) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 139652339056726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321433) (lf 1130538756467507222) (lf 15101321433) (lf 15101321433))) (node (node (lf 11476770955) (lf 3457297) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 1144009973803499566) (lf 61026049810447) (lf 61026049810447)) (node (lf 972888033719779464) (lf 8265042157312772997160) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 3162439) (lf 44531361882121) (lf 44531361882121)) (node (lf 65425170161703) (lf 8264898028930557345808) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929188018558074372242) (lf 7896107282434980642868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574823) (lf 90169349013516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302559) (lf 3162487) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1130522262853320712) (lf 14564368585) (lf 14564368585)) (node (lf 16443416757) (lf 90170020102166) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1543577607) (lf 17114833121) (lf 135253218738246) (lf 1543577607)) (node (lf 128104447402149) (lf 16107044931) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 9371720695450234617886) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3178789) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176664260750) (lf 1144019869408149568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 9372080988917983051816) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 138003205521488) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161436819) (lf 3244369) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 7896071233846752313360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 9298059833138968330294) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773452463) (lf 81373390077966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12886196368) (lf 3383707) (lf 12886196368) (lf 12886196368)) (node (lf 1135012671898681516) (lf 100067638165556) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1728715) (lf 882790748511567884) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 91270471270436) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 90119) (lf 16577896633) (lf 7305793448880598712356) (lf 90119)) (node (lf 125905692598437) (lf 1144003925214478352) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 112163071557696) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 747682760227078164) (lf 16980353237) (lf 16980353237))) (node (node (lf 1122313) (lf 3187075) (lf 7969876246530466807864) (lf 1122313)) (node (lf 11611234443) (lf 1144003926154002462) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 7527046293573482151976) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 2056272) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3277107) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 9371846803936382615596) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478765) (lf 7969732104954111623176) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3539297) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 105563719991326) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881991) (lf 8265105225299742343240) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 7969876223440722624526) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597579) (lf 15638143161) (lf 11140726822) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 12214255651) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 10403102742) (lf 14967038111) (lf 14967038111))) (node (node (lf 110512261177481) (lf 3178761) (lf 972886377069412422) (lf 110512261177481)) (node (lf 103915460010125) (lf 819749701120606252) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 7896026211044618059816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 1130522266074546232) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3408193) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 117657408552976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192721) (lf 9298077843139431333934) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 7969885227341442498568) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851410) (lf 3211631) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 116559507521576) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 9372026976508780085344) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724904574675183108148) (lf 6789149498030877360148) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000343173) (lf 16980353213) (lf 118759604551736) (lf 10000343173)) (node (lf 22542605918217) (lf 14227767363) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 138554572243056) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 16845668388) (lf 1843417) (lf 1843417))) (node (node (lf 7453250302387237781643) (lf 3162391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 1135006073083625524) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044953874296242312) (lf 7822338313941447966760) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3293511) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 7822194185559232315408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 9371846808334429126708) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 8560027917512914272268) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1288081174635470862) (lf 3342711) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389140541) (lf 139649520484396) (lf 8389140541) (lf 8389140541)) (node (lf 1007709) (lf 1130537656016338952) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 8781388851895389683734) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617368583) (lf 2089153) (lf 15972810832) (lf 2617368583)) (node (lf 101716168319113) (lf 16912449603) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 7379517371482252951582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3309861) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 1080973874818842696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 7379508371979579588652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 138005084799056) (lf 16175145161) (lf 16175145161))) (node (node (lf 5704425491) (lf 3359063) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 7822320286348798918672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 9298122883533751631926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507280) (lf 3506559) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592287) (lf 116560312827956) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 137998105182220) (lf 1663131) (lf 1663131)) (node (lf 17114783959) (lf 8560036937906308562980) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577798361) (lf 9076680879959936892964) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 11275624488) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 131954281152576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 828747553519894548) (lf 6510338135) (lf 6510338135))) (node (node (lf 40134926016521) (lf 3260675) (lf 9076897063737167347768) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 819747502097350696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 7084333443002902364200) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 16846225512) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 3506487) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 1144052852273938499) (lf 99517816152213) (lf 99517816152213)) (node (lf 130855441318030) (lf 8265105209906579554348) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722466349) (lf 107761266884616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044238822162438) (lf 3260771) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864792845495992488) (lf 117658348077086) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 118211661586583) (lf 9298239987019668127816) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 6051207677487115059220) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 1040507) (lf 130853024677926) (lf 1089541)) (node (lf 96218610196615) (lf 12886237248) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297))) (node (node (lf 900812293645844612) (lf 3293449) (lf 8560262136579375169606) (lf 900812293645844612)) (node (lf 1062952877763674276) (lf 1008900885470511148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 7379562412976084877352) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 1107986673805738040) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3522881) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 139647641436176) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9371954891426951331886) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 8560262102494514708488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1302683) (lf 3408241) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 139649252048936) (lf 2056383) (lf 2056383)) (node (lf 1549291054346960968) (lf 10402988040) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16443662517) (lf 118757188632596) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 14093884496544902529086) (lf 108864805060676) (lf 11074117765)) (node (lf 57727112241161) (lf 14362001475) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 7379454321087469649950) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 891802896575283236) (lf 942183) (lf 942183))) (node (node (lf 3020005387) (lf 3391773) (lf 3020005387) (lf 3020005387)) (node (lf 131403384971431) (lf 1008906383028650038) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 8265105207707556298792) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1130522267014070342) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 7084333429808762830864) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 9371954894725486215220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 127552744914956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095695) (lf 3375485) (lf 12819095695) (lf 12819095695)) (node (lf 499757) (lf 109962840309806) (lf 499757) (lf 499757)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 101165136543766) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4765048839) (lf 2072817) (lf 129756868477016) (lf 4765048839)) (node (lf 828755251310133384) (lf 17046683715) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512007) (lf 8855337962174994251806) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3227943) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 954875284275494988) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 9371756731943835041836) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1130534362850115672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981059645083369476) (lf 3293529) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 7822338300747308433424) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 9371846814931498893376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 8560027918612425900046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 352291) (lf 13087408144) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 138550545711156) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 1130533258238197772) (lf 8389402717) (lf 8389402717)) (node (lf 16577650871) (lf 107763145932836) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 2007257) (lf 8560262117887677497380) (lf 1335429)) (node (lf 8412490009117514285188) (lf 13087637548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011896) (lf 116561655005256) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054815) (lf 137998642053140) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205152083120300038) (lf 3326211) (lf 9002902928456405270596) (lf 9740205152083120300038)) (node (lf 33538124849165) (lf 900827139132686376) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745221) (lf 6715425583125804515368) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 3309881) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025317) (lf 94567664025616) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 9298239971626505338924) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 127552476479496) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 3211625) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 139648580960286) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 8855446073854818779212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 9076473705580984451092) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630585349) (lf 2056427) (lf 9076626837863919976486) (lf 4630585349)) (node (lf 127005875364007) (lf 13422362691) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1130522263792844822) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3162383) (lf 1099008059235991632) (lf 1006739467)) (node (lf 1062952877763625100) (lf 819750800632234030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 9371810772940340330536) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 107762542051396) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 9297870661063897497616) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 7379562419573154644020) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 666609716033650700) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 156136825323532) (lf 3195253) (lf 156136825323532) (lf 156136825323532)) (node (lf 1400987) (lf 105564659515436) (lf 1400987) (lf 1400987)) (node (lf 123709622509769) (lf 1130512367248523272) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549845) (lf 9076626827968315326484) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 17114783983) (lf 134153572876356) (lf 13221798021)) (node (lf 57728185999369) (lf 15033172035) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 9371702681051725103134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1130537657895387172) (lf 1925349) (lf 1925349))) (node (node (lf 5167521805) (lf 3359007) (lf 5167521805) (lf 5167521805)) (node (lf 131404458745999) (lf 918839888039215168) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 9298167911833444024360) (lf 1679437) (lf 1679437)) (node (lf 13282160193960348811304) (lf 1130537660177088582) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013707411) (lf 3490125) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 7379508356586416799760) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 7527172402059630149686) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114718443) (lf 882782498147827724) (lf 17114718443) (lf 17114718443))) (node (node (lf 12953313425) (lf 3473789) (lf 12953313425) (lf 12953313425)) (node (lf 12953559213) (lf 123156980039726) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1130494775330652172) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390102) (lf 135249997512726) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11208302727) (lf 16980517057) (lf 129757942218856) (lf 11208302727)) (node (lf 1044936279962468488) (lf 864780749256523806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503777927) (lf 9298167906335885885470) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891648401546) (lf 3424553) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 1135019269370642508) (lf 1482805) (lf 1482805)) (node (lf 990904631520952460) (lf 9297978762848117375020) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 1130537662727225452) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558232961156) (lf 3490139) (lf 116558232961156) (lf 116558232961156)) (node (lf 1405158271937331240) (lf 9298113855443775946768) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 52232775720983) (lf 8855446067257749012544) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192107241) (lf 101164599672846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1400995) (lf 878297594512916496) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 112162400469046) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 1130493675953225742) (lf 761941) (lf 761941)) (node (lf 140204310323415) (lf 127554355527716) (lf 140204310323415) (lf 140204310323415)))))) (node (node (node (node (node (lf 90117) (lf 2023669) (lf 7305739405685070168100) (lf 90117)) (node (lf 88255274414891845003001860) (lf 963877532305375248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 698140415546802196) (lf 15101305037) (lf 15101305037))) (node (node (lf 11208417415) (lf 16175079617) (lf 135255768875116) (lf 11208417415)) (node (lf 7181033515) (lf 1080971123556745246) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 6641602578033813061672) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 13288824902) (lf 7315693637) (lf 7315693637))) (node (node (lf 25839664226315) (lf 3522861) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987412501) (lf 1080981571400237142) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040681671) (lf 7527172396562072010796) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 7969633025762309292040) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327059) (lf 3473761) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719529) (lf 95668115193886) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151174) (lf 8265096218100487585864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 129751902421006) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597575) (lf 1908953) (lf 9076870031144286797860) (lf 1597575)) (node (lf 30239724199943) (lf 12080021539) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 139651399532616) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 738675561106538518) (lf 15101321375) (lf 15101321375))) (node (node (lf 92918464454789) (lf 3547567) (lf 1098986069003206724) (lf 92918464454789)) (node (lf 95119232770189) (lf 1144021519011135528) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 9297969753449839362088) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3522875) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 109960827043856) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 9298023799943902789678) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 7969876220142187741192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145159) (lf 3195245) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 105564391079976) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 8707601874500905631764) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630683653) (lf 114852565098911132447113276) (lf 107764488110136) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 13691805772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 131956428636256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 747687708499165220) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3522833) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 819754099167117364) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 8855337967672552390696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 1130531062973005892) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851340) (lf 3211591) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 8855193839290336739344) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 8265042163909842763828) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 7231862344203410636812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 34636696838159) (lf 3211639) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 1044920334828765192) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 7231862349700968775702) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617319431) (lf 17114833089) (lf 14496235600) (lf 2617319431)) (node (lf 101716168335497) (lf 16107724912) (lf 101716168335497) (lf 101716168335497)) (node (lf 56630687883271) (lf 9371729702649489375262) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 918844288233209928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 7379481350381815316524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 127553751547984) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855301925681393827856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 9371846809433940754486) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040911023) (lf 6051207674188580175886) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033680016) (lf 3408255) (lf 15033680016) (lf 15033680016)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 1130511268005314572) (lf 2056403) (lf 2056403)) (node (lf 16577880279) (lf 6789149506826970382372) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 155655) (lf 2023657) (lf 7969876235535350530084) (lf 155655)) (node (lf 99517145063557) (lf 10940039198) (lf 99517145063557) (lf 99517145063557)) (node (lf 9371810785588483047582) (lf 116561118134336) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353229) (lf 1130494775867523092) (lf 16980353229) (lf 16980353229))) (node (node (lf 22541129293831) (lf 3195139) (lf 891813886658396216) (lf 22541129293831)) (node (lf 15772000427) (lf 1144021518340046878) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7822194198753371848744) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 14496784472) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750411) (lf 3424565) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 8265060173910305767468) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930661) (lf 91268592222216) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47832446984199) (lf 3162467) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953526453) (lf 109961766567966) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 9298122893429356281928) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 972855590743834638) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335443) (lf 1108019664322756792) (lf 118758396592166) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 12215148598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 131955086458956) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 16845553686) (lf 2089183) (lf 2089183))) (node (node (lf 756683911430455428) (lf 3211529) (lf 1044943972181082182) (lf 756683911430455428)) (node (lf 130304812884133) (lf 864785697394393132) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 8264961092519480180776) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1130533261190987832) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3440961) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 123154966773776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 7896161322331974303790) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057627309) (lf 8560181037701221892104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870385950048390) (lf 3244399) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 123156577386536) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 9372081019704308629600) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724936101521842143284) (lf 9002758786880050085908) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074084997) (lf 9335178535360133824700) (lf 127555697705016) (lf 11074084997)) (node (lf 57727112241189) (lf 14228676692) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 139654083887216) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 828752501791981604) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 864791194952532022) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 8265060171711282511912) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 108862053679174) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3342663) (lf 9731956873) (lf 9731956873)) (node (lf 93696104703966975552176150) (lf 8264916043329066860560) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972254741) (lf 8855392017465150701620) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 8781388846397831544844) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546511) (lf 3449251) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 1130538755527983112) (lf 778315) (lf 778315)) (node (lf 9298262528114529304756) (lf 9002749780780306956310) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764852231) (lf 17114734817) (lf 16375513168) (lf 4764852231)) (node (lf 128105521160357) (lf 16913031292) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 91269867634726) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3326245) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 1135017065582231619) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145129) (lf 138005219033168) (lf 16175145129) (lf 16175145129))) (node (node (lf 3556941829) (lf 3178841) (lf 3556941829) (lf 3556941829)) (node (lf 9076653868811560468630) (lf 7896107262643771342864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 8855446061760190873654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946281) (lf 90169483231246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15033958544) (lf 3539327) (lf 15033958544) (lf 15033958544)) (node (lf 8523358271) (lf 117659824472116) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 972862741059141644) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783927) (lf 9002758795676143108132) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1106053) (lf 16577798329) (lf 7969885242734605287460) (lf 1106053)) (node (lf 125906229436549) (lf 11543085091) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 138551351017536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 1130504671472320532) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 891820483728162884) (lf 9740205138888510980100)) (node (lf 1417261) (lf 864783498371137576) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 8855220874082240544808) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 15838961772) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196810) (lf 3178809) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573477) (lf 1144052856904466556) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783528078) (lf 8855446056262632734764) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792429645) (lf 108860778528776) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10256777044239291965446) (lf 3309923) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 9372026963314640552008) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 6124994653782087483412) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 2072827) (lf 134151559610406) (lf 872488965)) (node (lf 127005338443943) (lf 12885450816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 53332690018385) (lf 891797948437413910) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 900812294115631238) (lf 3326217) (lf 1044953867785797712) (lf 900812294115631238)) (node (lf 1062944631225090188) (lf 1080958479508570156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 7527136365566029725736) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 1130538758749208632) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3547567) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 6641539514444890226704) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 7379517383576880857140) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 6051171644292049518604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269907) (lf 3457393) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 123709622509781) (lf 16845438984) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 127553281785876) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 14093884496544902398014) (lf 13153992772) (lf 13221601413)) (node (lf 31338833158153) (lf 14362894422) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 7895963155152276619294) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 1130512369127571492) (lf 942187) (lf 942187))) (node (node (lf 5167489035) (lf 3473693) (lf 5167489035) (lf 5167489035)) (node (lf 105015105872015) (lf 1080963977066709046) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980235) (lf 9298122875837170237480) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040680) (lf 1044943975603830854) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 8855220860888101011472) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 9372080995515052818484) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114734831) (lf 129751768203276) (lf 17114734831) (lf 17114734831))) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (node (lf 8389107757) (lf 112161863598126) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1130485979237498892) (lf 1810635) (lf 1810635)) (node (lf 69826975162455) (lf 108861718052886) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 79187223900077411688054791) (lf 2072801) (lf 130856380121176) (lf 79187223900077411688054791)) (node (lf 1044936279962468516) (lf 17047249022) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023060679) (lf 9298059819944828796958) (lf 127008023060679) (lf 127008023060679)) (node (lf 1597603) (lf 1130533259983028262) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3260711) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308953267) (lf 1008918477656555596) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 7379517379178834346028) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1130537661385048152) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 3342681) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 8855355968876922372112) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834291348) (lf 8265060184905422045248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792662171752) (lf 8781388847497343172622) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 417827) (lf 878288798419763216) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 139650057355316) (lf 4228243487) (lf 4228243487)) (node (lf 794717) (lf 1130538755796418572) (lf 794717) (lf 794717)) (node (lf 140204310421719) (lf 108862657576996) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1597573) (lf 2007225) (lf 9076770951952484466724) (lf 1597573)) (node (lf 8412526037914533249156) (lf 11677319203) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 117661166649416) (lf 12953575609) (lf 12953575609)) (node (lf 8523603999) (lf 1130522263658627092) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205152083120300036) (lf 3350935) (lf 9076689904751377694788) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 918826693899681832) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 7084360464600666636328) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 16375832692) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3326265) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 95667175669776) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 9372026947921477763116) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 129751499767816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 3228009) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 94569274638376) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 9298167931624653324364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 6125057704176870785044) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1409392645) (lf 2072701) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 13423370312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 123159664394326) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348688) (lf 1130533258909286422) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 3211535) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 7527172394363048755240) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 138001863278660) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3260741) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 6420223621556246741008) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 7822284277342989189172) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 8707529812508821061644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 156136825651220) (lf 3277173) (lf 156136825651220) (lf 156136825651220)) (node (lf 2056363) (lf 109962706092076) (lf 2056363) (lf 2056363)) (node (lf 15101272279) (lf 85221278613512) (lf 15101272279) (lf 15101272279)) (node (lf 16980549813) (lf 972858889278717972) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7231862348606289805445) (lf 9408965512754617893054) (lf 13288210502) (lf 7231862348606289805445)) (node (lf 10920940896786378424328) (lf 15033983072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8412634141899923931268) (lf 6420241643651337650206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1130538757407031332) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3408159) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 918841539252813888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162635) (lf 9371954888128416448552) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282160193960214593576) (lf 1107994370387132486) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14161191059) (lf 3539277) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 7527082309176361648144) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 7822320307239519846454) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 1062926485121794060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15100797073) (lf 3506557) (lf 15100797073) (lf 15100797073)) (node (lf 12685058221) (lf 131953073193006) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 10403020812) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386258998) (lf 891795194960723990) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13355786375) (lf 16980385985) (lf 130857453863016) (lf 13355786375)) (node (lf 1044936279962452104) (lf 900806791725080606) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486466154191170060422) (lf 9298239963929923944478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 12349300792) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3244331) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 1144026463994478659) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062962225558880396) (lf 8265006130714777223212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 1130537662861443182) (lf 15906726059) (lf 15906726059))) (node (node (lf 116560313360530) (lf 3539291) (lf 116560313360530) (lf 116560313360530)) (node (lf 1405158271937314856) (lf 9298167898639304491024) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 65426915254343) (lf 9371954901322555981888) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 107761669537806) (lf 16175194349) (lf 16175194349))) (node (node (lf 1466531) (lf 864780748316999696) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 116560447045686) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 747682759824424974) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 129753378816036) (lf 140204310323383) (lf 140204310323383)))))) (node (node (node (node (node (lf 155653) (lf 16577896681) (lf 8560118002699601379364) (lf 155653)) (node (lf 99517413531813) (lf 1080971122617221136) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 139650191573046) (lf 12819226783) (lf 12819226783)) (node (lf 16980386013) (lf 1130485979774369812) (lf 16980386013) (lf 16980386013))) (node (node (lf 13355901063) (lf 1144052859925168320) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1134993975838007326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 7084324435803647606824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 16845946950) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 3359023) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638464533) (lf 1135024762163740739) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 8265042159511796252716) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930667) (lf 8559955857719852957704) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47830836371475) (lf 3490145) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526455) (lf 98966650126366) (lf 12953526455) (lf 12953526455)) (node (lf 103366625961301253300994070) (lf 9298113886230101524552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 134149948997646) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1204363) (lf 1908921) (lf 101166210285606) (lf 1204363)) (node (lf 56628540203047) (lf 12080930868) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581241) (lf 116561923440716) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 1130493676490096662) (lf 1827031) (lf 1827031))) (node (node (lf 110510650499205) (lf 3383707) (lf 1107993268392165444) (lf 110510650499205)) (node (lf 130303739125925) (lf 783720904101576748) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 9371756729744811786280) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 1130512370469748792) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 3350935) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 112159850332176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 7527172397661583638574) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 8560172030501967134728) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 819742003734659206) (lf 3244397) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 109962437656616) (lf 1548459) (lf 1548459)) (node (lf 53332287348821) (lf 9372081014206750490710) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936101522781798452) (lf 9076536755975767752724) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 108863999754296) (lf 4630814725)) (node (lf 1384489) (lf 14227767331) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 138553498501216) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1130494776941264932) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3195157) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1080962877555081268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262138234951729288) (lf 9298059825442386935848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 1130533261996294212) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250834952) (lf 3227975) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 9371702673355143708688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610195) (lf 8855337974269622157364) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826438324271) (lf 7305649320498383061004) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1288081172555022350) (lf 3252619) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905638600) (lf 1130531058946473992) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461493) (lf 7305649325995941199894) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764803079) (lf 2089201) (lf 15570108496) (lf 4764803079)) (node (lf 128105521160359) (lf 16912449571) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736550504451858498) (lf 7379508364282998194206) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 1130511269750145062) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3227941) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 963880284506996808) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 138004279394384) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9371810759746200797200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 8265060179407863906358) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114718383) (lf 82472901722126) (lf 17114718383) (lf 17114718383))) (node (node (lf 15033958558) (lf 3441023) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 891797947766325260) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 7231871364596804927524) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548871) (lf 2023641) (lf 8560172045895129923620) (lf 548871)) (node (lf 125906229469349) (lf 10603749406) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 10403086356) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 40133315338247) (lf 3219847) (lf 8560181064089500958776) (lf 40133315338247)) (node (lf 11745452171) (lf 774711505823563816) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 8264916056523206393896) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 16846094424) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750407) (lf 3359031) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 1135039055815114819) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528134) (lf 8855392013067104190508) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930637) (lf 7969741112153366380552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256632915856606773254) (lf 3195235) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416622761) (lf 112160789856286) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 9298167929425630068808) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 8560262105793049591822) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 2056315) (lf 127554489745446) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 12214362166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 828747553654112278) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3227913) (lf 1062958370958999622) (lf 900799099506311300)) (node (lf 130303739076749) (lf 918828892922937388) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 9297978760649094119464) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 1098979474550980664) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222795) (lf 3473729) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 131951059927056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 8265105211006091182126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127590605) (lf 972852292208951304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851398) (lf 3285391) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 131952670539816) (lf 1564843) (lf 1564843)) (node (lf 1549287205854937160) (lf 9372081028500401651824) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16980549875) (lf 9076545763175022510100) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 134152767569976) (lf 13221568645)) (node (lf 31338833174537) (lf 14362001443) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907571875973) (lf 139654889193596) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 1130504672546062372) (lf 876645) (lf 876645))) (node (node (lf 1140957195) (lf 3326231) (lf 1140957195) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 900819991971561526) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12175328511995280900106) (lf 8855355982071061905448) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 138001997496390) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 3457353) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8855211853688846254096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610133) (lf 9298113875234985246772) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 9076536751577721241612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (node (lf 499765) (lf 100067235512366) (lf 499765) (lf 499765)) (node (lf 12765696389844770111562) (lf 698139315498287116) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617434119) (lf 17114734785) (lf 16509747280) (lf 2617434119)) (node (lf 128104447385737) (lf 17046683683) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430052551) (lf 9371765731446508404766) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 137999850012710) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3162407) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 1144024269602144328) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 7822230229749414133804) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 1044953871208480856) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5704425477) (lf 3211609) (lf 5704425477) (lf 5704425477)) (node (lf 1515577) (lf 8855337954478412857360) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 9371954895824997842998) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946257) (lf 7231862345302922264590) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 303139) (lf 10939924496) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 123157382692916) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1044920335097200652) (lf 6510321749) (lf 6510321749)) (node (lf 16577781975) (lf 9076545771971115532324) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 16577667257) (lf 8560181053094384680996) (lf 1138821)) (node (lf 6641602578041397330052) (lf 11544059948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 139650862661696) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338079) (lf 1130511268542185492) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 7969885260326791331908) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 878307491728326696) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9297942731852075089960) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 16846258284) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 3211577) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103916265447589) (lf 86871082516496) (lf 103916265447589) (lf 103916265447589)) (node (lf 130856783495310) (lf 9298167914032467279916) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792429613) (lf 9127460872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 84023517546408279781031942) (lf 3342691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499763) (lf 131951999451166) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 9372081006510169096264) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 6789077440436839301140) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 2089211) (lf 135251071254566) (lf 1409359877)) (node (lf 127005875314855) (lf 13087801408) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 53332555800657) (lf 1130512368188047382) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 900812294115631236) (lf 3178765) (lf 1062968266563715152) (lf 900812294115631236)) (node (lf 1062952877763674252) (lf 1080971124496269356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 8265006128515753967656) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745353871) (lf 3178821) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508531) (lf 7379409277394614468624) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430150867) (lf 7527091336166825705524) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 78074720927756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 119311441764553) (lf 882790748243132424) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576181) (lf 134150351650836) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 14093884496544365527102) (lf 118760409858116) (lf 11074183301)) (node (lf 57728185999397) (lf 15033172003) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 8264898036627138740254) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 1130522264732368932) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957189) (lf 3490077) (lf 1140957189) (lf 1140957189)) (node (lf 131404458746023) (lf 1080971125167358006) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 9371909852132142661672) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 1130531063107223622) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 9297942718657935556624) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 7379562420672666271798) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735727) (lf 130851279847436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 105014031999119) (lf 3416479) (lf 105014031999119) (lf 105014031999119)) (node (lf 1024061) (lf 116559910174766) (lf 1024061) (lf 1024061)) (node (lf 2056413) (lf 738667312957390860) (lf 2056413) (lf 2056413)) (node (lf 69826975162423) (lf 10066984982) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 9597689991) (lf 2072769) (lf 134154915053656) (lf 9597689991)) (node (lf 1044928033423917192) (lf 878296495940796446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503909063) (lf 9371909846634584522782) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 1071947981182058534) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3309863) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308920467) (lf 1080976073842098252) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 7527091331768779194412) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1130538760896692312) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283269) (lf 3359067) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 9371864802941729341456) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 9298077853035035983936) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171728) (lf 91268994875406) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1351843) (lf 756694357259911184) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 105565330604086) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1130484879860072462) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 11006509092) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138823) (lf 16443580633) (lf 8781695104366632828964) (lf 1138823)) (node (lf 8412526040113556504708) (lf 11678277678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 123158724870216) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 1130533258775068692) (lf 15101321431) (lf 15101321431))) (node (node (lf 92918464454791) (lf 3416479) (lf 972885277557784644) (lf 92918464454791)) (node (lf 11068316684945203691532) (lf 918841537642201128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 7379508369780556333096) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 16846323828) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3359035) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 98965710602256) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 9372080991117006307372) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 130851011411976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 3260777) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 95668786282536) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 9298122900026426048596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300565) (lf 90169885884436) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2483134469) (lf 14020088513050675347516) (lf 882796791798988838) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 13690830883) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926090784102505085681668) (lf 131955757547606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315920) (lf 1130537656955863062) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033287691) (lf 3244303) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 918841538044854318) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 7822320299542938452008) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 972885282054144068) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3293509) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 7379454313390888255504) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 7527172400960118521908) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 6051207673089068548108) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 156136825651212) (lf 3309941) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056347) (lf 112161729380396) (lf 2056347) (lf 2056347)) (node (lf 14564384969) (lf 137997836746760) (lf 14564384969) (lf 14564384969)) (node (lf 16443547861) (lf 9003074038853966594068) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 2089213) (lf 118760544075846) (lf 1105927)) (node (lf 101716168335525) (lf 16107044899) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 11141341222) (lf 1876163) (lf 1876163))) (node (node (lf 3020005381) (lf 3473695) (lf 3020005381) (lf 3020005381)) (node (lf 1071961176664260774) (lf 954868679756505152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710733) (lf 9298239969427482083368) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145191) (lf 1130538759688732742) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013723795) (lf 3178833) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 7822230214356251344912) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 8265042165009354391606) (lf 134704738771141) (lf 134704738771141)) (node (lf 16040943791) (lf 1098955282677628940) (lf 16040943791) (lf 16040943791))) (node (node (lf 15101075615) (lf 3539325) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 138550143057966) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 16845471756) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 972859988790345750) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 1974497) (lf 134155988795496) (lf 10134610055)) (node (lf 1400875) (lf 918821190502998046) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 16845832248) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401540) (lf 3326251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 1144026468625399884) (lf 31339638579221) (lf 31339638579221)) (node (lf 1062970472097464460) (lf 8855301941074556616748) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 1130538762775740532) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087049461892) (lf 3318163) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 9298239956233342550032) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 9298239982621621616704) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 9530114062) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351717) (lf 900799095143686160) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 117659958689846) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 10403037198) (lf 761933) (lf 761933)) (node (lf 140204310192311) (lf 130852890460196) (lf 140204310192311) (lf 140204310192311)))))) (node (node (node (node (node (lf 548869) (lf 16577896665) (lf 9076626836764408348708) (lf 548869)) (node (lf 95119098552453) (lf 1135014318145765392) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 109964048269376) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1130493676355878932) (lf 14832804045) (lf 14832804045))) (node (node (lf 13356032135) (lf 3162371) (lf 882806687403638840) (lf 13356032135)) (node (lf 11745468587) (lf 1135014319085289502) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 7379472340983537303592) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 1269840) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226311) (lf 3457327) (lf 25839664226311) (lf 25839664226311)) (node (lf 64325255864357) (lf 1144031966183538774) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845511) (lf 9298059827641410191404) (lf 16040845511) (lf 16040845511)) (node (lf 68726792478797) (lf 90169080578056) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371463) (lf 3514795) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639145) (lf 100066161770526) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 9371900862525073948744) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896979) (lf 7969822180245194080270) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1335435) (lf 1777849) (lf 108862791794726) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 12080144436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 117661435084876) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1130494776001740822) (lf 17114587351) (lf 17114587351))) (node (node (lf 110512261111941) (lf 3522823) (lf 8560262135479863541828) (lf 110512261111941)) (node (lf 130303739125901) (lf 810742501865848876) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877828) (lf 7379517376979811090472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 138001057972280) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 3375425) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 116557896908816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843385361) (lf 8265060175009817395246) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 891787498379329544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963857191810515078) (lf 3162479) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 112161460944936) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 9298240000213807661152) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781667380) (lf 91269397528596) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 9463472261) (lf 16980484285) (lf 12348686392) (lf 9463472261)) (node (lf 31338833174565) (lf 14228414548) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 139653010145376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 11007123492) (lf 1843421) (lf 1843421))) (node (node (lf 13624270987) (lf 3277077) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 1080971125033140276) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296258696) (lf 9371846801737359360040) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781959) (lf 1130537660042870852) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3260743) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 6420241635954756255760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 9298059832039456702516) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826438291503) (lf 7969732107153134878732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1288081174635470870) (lf 3277175) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 532541) (lf 138550008840236) (lf 532541) (lf 532541)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 8560027923010472411158) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1543626759) (lf 2089185) (lf 15838576720) (lf 1543626759)) (node (lf 128104447402121) (lf 16912769148) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027664485213765386246) (lf 8264952079822667284510) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 891803996086911014) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3260709) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 1080973869248479299) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 8264925065921484406828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 138004682096720) (lf 15638241449) (lf 15638241449))) (node (node (lf 3556941843) (lf 3424597) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 7527172381168909221904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 8265105215404137693238) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017710) (lf 7969669057857863204878) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123158188507280) (lf 3473791) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592303) (lf 112162266251316) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 85221547048972) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 7969741127546529169444) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 2023609) (lf 8781532974780047196196) (lf 155659)) (node (lf 99517413499013) (lf 13087522846) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 123158187999296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 16845537300) (lf 1826911) (lf 1826911))) (node (node (lf 40133315338245) (lf 3227907) (lf 972878680488017976) (lf 40133315338245)) (node (lf 15772016811) (lf 810740302842593320) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 9297933724652820332584) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 15570526312) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101716973740197) (lf 1135039060579942512) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059348295822) (lf 9371900847131911159852) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727060930605) (lf 101164197019656) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777031044682629126) (lf 3228003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526441) (lf 116558836432926) (lf 12953526441) (lf 12953526441)) (node (lf 135804250415255) (lf 9371954905720602493000) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 9076770939857856561166) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 1024123) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 12885426211) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 1130504671606538262) (lf 17114587295) (lf 17114587295))) (node (node (lf 7379454313395251101828) (lf 3260681) (lf 1107994367903793222) (lf 7379454313395251101828)) (node (lf 846771849111306380) (lf 918841537910636588) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 9371765736944066543656) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1130537659237564472) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 3506497) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 138548129792016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716465226405969936) (lf 9371909855430677545006) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 130307497500845) (lf 1044909887320621064) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 138549740404776) (lf 1564827) (lf 1564827)) (node (lf 1549291054346977352) (lf 1269883) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443662549) (lf 9932767252) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 135252279214136) (lf 10000375941)) (node (lf 57728185999399) (lf 14362632278) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 6715371534432717832222) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 1130511269615927332) (lf 942181) (lf 942181))) (node (node (lf 42332338626571) (lf 3375389) (lf 42332338626571) (lf 42332338626571)) (node (lf 96218744414351) (lf 900827140072210486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 7896161319033439420456) (lf 1679563) (lf 1679563)) (node (lf 62129453998121) (lf 972886381565771846) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724123619464) (lf 3195211) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 9297933711458680799248) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 9298122882434240004148) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 9395896332) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 105564793733166) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 1130484879725854732) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 91269531746326) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4764917767) (lf 17114603713) (lf 127557845188696) (lf 4764917767)) (node (lf 128105521160329) (lf 17046986878) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 7822320294045380313118) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 1130522264866586662) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3211559) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 954875276826345507) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 9297969755648862617644) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638012073) (lf 1130531064315183192) (lf 15638012073) (lf 15638012073))) (node (node (lf 5704687637) (lf 3277145) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 9298059812248247402512) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 9298239977124063477814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 7969732108252646506510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 319523) (lf 9664225296) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 131953475846196) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 101166076067876) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 2007273) (lf 9002902910864219226148) (lf 1204357)) (node (lf 8412526040113757855906) (lf 11543273516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028280) (lf 112163608428616) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523604055) (lf 1130512368053829652) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205152082650513412) (lf 3318163) (lf 8560181070686570725444) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 900812295390167080) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 9371729708147047514152) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 15973179502) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3277113) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 92368640737296) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978770662473870) (lf 9371954890327439704108) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792233005) (lf 118756383326216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985488019) (lf 3178857) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 138549069316126) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 8855392030659290234956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 9002686729286012026900) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 2056435) (lf 9002839861568947552294) (lf 2483101701)) (node (lf 100617059360903) (lf 13423108168) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 137998776270870) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3244301) (lf 1108004263508508752) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1135014320024813612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 9298023796645367906344) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663))) (node (node (lf 6420178585566483398790) (lf 3195205) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 7822131135164449013776) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 7896026217641687826484) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 6051198665889813790732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 156134677839884) (lf 3506545) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 14564384981) (lf 1130511267736879112) (lf 14564384981) (lf 14564384981)) (node (lf 134706483601589) (lf 8707691946493453205524) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 127556503011396) (lf 13221666949)) (node (lf 57727112224777) (lf 15033720928) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 9297915704756752678942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1130534359360454692) (lf 1892581) (lf 1892581))) (node (node (lf 3020038157) (lf 3522845) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 1135007172595253302) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 8855446054063609479208) (lf 1663115) (lf 1663115)) (node (lf 13282128667113555558440) (lf 1130533262130511942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 9371729694952907980816) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 8265006136212335362102) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194287) (lf 8707691942095406694412) (lf 16175194287) (lf 16175194287))) (node (node (lf 8191210140077751713934) (lf 3441021) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 117659421818926) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 118757322850326) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134560903) (lf 16980517089) (lf 135254426697816) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 878297595452440606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430036103) (lf 8855446048566051340318) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3326247) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 1135019264605519939) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464516) (lf 8264961094718503436332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 1130533264412213352) (lf 16040960235) (lf 16040960235))) (node (node (lf 98966046916740) (lf 3391835) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405154423445291048) (lf 8855391997673941401616) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 65426915254355) (lf 8265105220901695832128) (lf 65426915254355) (lf 65426915254355)) (node (lf 1657386792662138960) (lf 7969741115451901263886) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1368227) (lf 878296495001272336) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 109963377180726) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1130485979371716622) (lf 8389369941) (lf 8389369941)) (node (lf 135805995245751) (lf 118758262374436) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1204359) (lf 16443580601) (lf 9003056033251550101540) (lf 1204359)) (node (lf 1368103) (lf 11677491246) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 131954818023496) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499207) (lf 3482023) (lf 1044942872669454404) (lf 110510650499207)) (node (lf 11068532865973856059428) (lf 1080956280485314600) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 7822230227550390878248) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 16510050422) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3391803) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 100065222246416) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395921) (lf 9371765740242601426990) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639757) (lf 7305793433487435923464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 3309929) (lf 118208171532423) (lf 118208171532423)) (node (lf 11585104751533025017898) (lf 98967321215016) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798002144061472918) (lf 8855446078252865290324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300533) (lf 7305649324896429572116) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630618117) (lf 14020088513050675216444) (lf 972868784883367974) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 13691543628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 138552827412566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 1107970730551590934) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9597722763) (lf 3293455) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 1135014320159031342) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258756) (lf 7896107275837910876200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257831) (lf 1130522266879852612) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3342661) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 7895963147455695224848) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309182611) (lf 7822320306140008218676) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 1279072875734794252) (lf 3342709) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 9224227824150015983770) (lf 116559775957036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622493385) (lf 972862740790706184) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443547829) (lf 6125057705276382412822) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 17114833137) (lf 127556637229126) (lf 1006706695)) (node (lf 92919941079177) (lf 16107462768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 8855211861385427648542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 16845684774) (lf 1876131) (lf 1876131))) (node (node (lf 5167489029) (lf 3490079) (lf 5167489029) (lf 5167489029)) (node (lf 1071952929991475342) (lf 1135012670153392192) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 9372026945722454507560) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 118757658394704) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3211601) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 8855247882485865283600) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 8855337975369133785142) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718439) (lf 6051198666989325418510) (lf 17114718439) (lf 17114718439))) (node (node (lf 15101075601) (lf 3359103) (lf 15101075601) (lf 15101075601)) (node (lf 16980091053) (lf 139649654702126) (lf 16980091053) (lf 16980091053)) (node (lf 1826971) (lf 1130504670935449612) (lf 1826971) (lf 1826971)) (node (lf 13798732086115580952630) (lf 1107967979624726550) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11208351879) (lf 1974465) (lf 135255500439656) (lf 11208351879)) (node (lf 3154485291) (lf 918841536971112478) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9372080983420424912926) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 13154607172) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3391789) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 1144030862041055299) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 9298023798844391161900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787))) (node (node (lf 116560313360516) (lf 3375457) (lf 116560313360516) (lf 116560313360516)) (node (lf 101717107974313) (lf 9372026932528314974224) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254295) (lf 7822338331533634011208) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177961) (lf 118756785979406) (lf 16175177961) (lf 16175177961))) (node (node (lf 29140078370853) (lf 900827137522073616) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 123157516910646) (lf 12819292335) (lf 12819292335)) (node (lf 1024093) (lf 16845488142) (lf 1024093) (lf 1024093)) (node (lf 135805189939383) (lf 134151425392676) (lf 135805189939383) (lf 135805189939383)))))))
set_option maxRecDepth 524288 in
private def p41114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc115819111e6232e4d688ca865f082c0ba832b865e0e8c19552099062184c1fb8853240f431c0e351278c4a11b42cb4cef810e449a4e1c6290b351f6632a87d9131a273c4e141ad87920f0c1e28cee835306b400f81a8a40b07d40288214a4070fa430a91829eab133c2874f5182ae05da39ecf511e9e1dbc7aa47398e7a196439c5201905e17ec06d91870e2e0a848ffc9d9120326d448049039266240a8fec6a90dad47ee13f82caa3f31a7c10e51f78aae17aa8fac0bf01e5090e2008405048547ce1ff8360a3e3055c0d351ef8cae19643b351ed8a7e17aa86bc2cb1062435a8f5c697221925064e6894108d108060f6803d053608028f4c15702f9479e05f8136a3cb02fc07b51e3a0ce41a43b59064a3c307dc8efc6c9048547761fd9136a3b710bc300860308bd248e1cf893312450d261a489e5121f272c48751d985620ae414480f4a3af02fc07a51d5836a03d28e9c5370f2947464a189b9939e26e28e7c1f9051200ba8e6c8590ecd46d603291b4a3970ce411551c9804219d28e3c6b708d310a423448e791ce26ee4d689baa38b0bac1df51c380ae05e28e0c1f70d8a19d28dfd0dd115146f630f850ea377154c8d351b9939e22aa8dbd0dd132d258e4be896292bb466c4ae51b5885211a48d9c095236325044e688a8a35f128c2448db8a35b0a1c16d51ab9d5e0c1470f49679396259a8d4c765026e143a8d3c42f09724696026845ca34719d441b878f0bd5274e1cf892713c2247244ec9d3113a46864c08638907b0f2441e519f844240b221fc427087d46762148464a33727344a051998bae17a427c519783da080241ec82f1079465603b80aca3272ca458f81891629463e41b918ea323109c33e8495087d463e3c585eaa31b0c1433f80410405244e33e84990dad23b61bb88ed139a244a8c5c287018a04da07ec15702f103e607c801501f9460e8c18638a313181c22184f8922b0f9c48a47b38f861ecc33a518787a61c5c42051858c76460e20a89b1930a261c497488d8bf61c344d8417f8c7215340dd417b82f6005c0bf40b583ea012c34e831904d2086a059c0b5002602ca445c011111a222a8c0c63b10aa456e862897e801b0034000915aa2ff101c42d517d8d22115a8bdc69304c21bc2132c1f7069e099412049178cfe0802046c08d028201847ea48938b1611ea046c14100ca023482d45618aaa15842f548899226245c4448893138226748bcc7dd0c9e1b5a046c14100c60234814515d801a00048ae517785e60efa8bac60709f945ce3e0882aa2e30bac1b15165839645c409b491587921052424c8e3122902360a0808b011a04e402f805d1efa072c8b2835f06b621245d2850b0a1208bc834885b17a2308c3a1916f183d21260e58849026e11b48b8c025034d21261aa835b06be072c7438e8905ae0b3c1df884922df21f443f81e8a2cb050402f808d00ba4594897496f912625bc2d6484983963a1c74485050a1211b442d81a702be17ac2118647109222128b6c1570355216e41a885aa2d726b448b5169885e07d402c802ea2cf181c2f5516582723a247be8e8703960b3c16981ad228a0efc8b283d903c1459623680d7177526f614382ae918b273c46249a7939a269a44bc8971379458e4718998a2c31a7c02c845aa2bf25f449e48eb83960694012813691c7273c471415982b20efa44dc89b11d503260da80c8a2bb19f436b910f0881456e2d691150881447e4d6896e91b3447c46c51598d861b2c16e51578c0644ca8aac3130d3a1e343e55153840e00ba89ed13d11b1454639f82e0914b2364452914f92fe18ea8a6c6990e6d452e41a82430d8a1b2442d51498d9209028a3c1f7048545160ae81a4a287055c0d251418eca44fe09a82e0a27b27844bf513b840e0aba89cc135226f0a1c17051358c0e15aa899c4cf09f144c6890863aa25f07dc3658242916f271445b512d871e2ec2463c9ad118d26964e289a4a257180c27c5129939e24da893c6cb048144964bf896993c225a2891c8d1130123fe4ea88fea24343444c0511f93c2274288ec93d12fa23a288dc60b09fd44661ec90fea22f1bbc2645115926e273c4b65113850e43d2888c00d000219f421f86d7221f24dc4e78998a21b1bdc39a490b9216272c4eb510b850e0b722acc5590bd5442620c89da93bf032c38190fe935f1ddc4ef89e1135d441e1fb8c68a20b05d42288572936743b438789d90eea227e44f89b2a1db0f448765103a18a2742880c1f903f60efa87fc287056943f626985eaa1f720cc1ef87311095438641790e0a1c70f9487150f9925223464ea88d0a1ef439420850f5840a0f6c15750f3886610d42f550f182ca1e5c2b650ef8e1e0a82876c5ff0e1e2102875c2eb21d30a1c1ed83bea1cf17fc0dd50e5a1a224a2871c2e7069143862ff883ea1bf1a6c22e50dd939a23b286dc9eb12631044451c8a31261262e444898b0ca9435e86b8854a1b30b2c86bc9e7120f26d4483490593c2241286ac157005d434e29a856c93631dd442089b121a327544e950cf87d21054866c1c92197249c864c9e111b1431e4f488df930e237a862c9e113bd430e06582b4a1830f6c15850bf882a23564ef89e1124d22861e3841501ae24bc0de84199142235220bc4190726105a85ec5f3078e06ea31fc61507d2071a31ec63f0b8e18f285dc4d50a19) (q (ReplayFast.packedGroup 6 0x25d64d689c6921327144844285938a0a124b0c9c512c123f64e788fc910f27344434655932a19524aac9930ca9254e4c8865492a3263c32a45cd92f617324a7c9750b9924864bc85cc923f25dc2e644cd92aa1332484c951099923f64a784cc91f7254c266439f92420e7a453c91f073d0ba648482e8850b23ec142489191fa0a12039c8a700e500464488010911f223c0084887910e004244ac8950021226644c8010a4e701dc94b526380e2498a1b4c43106d147e62479272848707dc12151d383ea47e2342c83723a508063428200a38f01c48e3518d84aa46328bec42f22f945ee35f917a82c706cc0b14795906e1e52148c1f9052108fe0fb823e847b07dc11e421d83ea087210dc1f50435085e0fa8216843307d410c423b83ee08ea22cc42f08b1117e217845e8e0320e4380447b886211ea17bc1fb05ed150621a8540842b07d410a41d78362075a425c833109543861ea90e088b710bc22d4457885e115a8a4c083229145fe315917e93531b1c4d4426581060992897c087225d45862179160a1f7182c87d531380d601c47b4524987660eb41b144658d5210a492484648acb159407e5311917224d2936c49924d94bb63dc88848573098c969422b8d5607bc976822a85670acc1d282b8a61f174c289530d8eae1e02985c04d095e02c2984c0b9022148e60219238a60f05dc982c02501e54c0e35392ed24614c0625984310b160da297fc6f70e654bf602684bea5031a5c94050eb87fe43aa97bc15725ed4bee17c817ca5f301e4131926a91ef249447b5279849e49e297bc35f03554bd626984fca5e7133c27e48cd8f0a16041a188cca5e346dc36a51a58d524692977c6f70ce949b60218913221e48e2906c24f241923360c887dd24da2332976d1b70dad45260fb835f22914bae92186d4a5d317842d052e78c4a166a953d2a703214b9631692e3899e1432935c1f724d548e6213867d2471103e87c840ea5ab10a496a52e189aa1cca96fd18f0bd6057c2a051f782b617aa2b1c56323ed268635389a08883109c22052dd8a0617aa949c1ef045549e60f786ab252549760f792790586497291fc6a9247d477e09d8094a2f3020c0fb835f23bd27263548468934326844e49178a5a707dc96952db806a025a96cc12d005d4b5e27a8732a5ab15f42354cef83ee0d4467752d3869e33ba968c67b23f949163549244a4d71b2493552cf8df217aa966d10f23f945fe3b2917ea427021490952cb8a1217aa4d4c431010a165423d498d8e9219544d489cf1319482e036920aa593181c2b6445d80ae117422d85630a2946063099180a58f10340f048ed861223b24d1c9cf1345145626785ea8a2314442ed8514a58b1a1c2a787a891db093419c88ed013522e64e688b8935727144d552c3809202c292fc69124bd26fe47b87a9124a26fa960c1cb034d4afe0a580aca57b049c059525f8abe497a48ec9e1123a0e7a95dc6e70ce94ae62a5804302e14ade3258468832704240c952b5866e498a959c04901594ac60fb8ceea55f485408852ad8fba49b447b52ab8fe20d9a2b9c049015515be2b785d10ae54a7e05c929ea51f01c494752a987b20aba953c8cd124a25ca952c7f10b394a8e217845ca53f4a7c92c52a188d24a7e088929d917a251294dc5e10bb6165a94cc245252f011c0a680aaa52b011c0a680ac919327344645293866e08aa948c5e10b2d4a06217805325014a3e92c925101354a362678512813707bc04d4937926e152c4e7896d0b614a2e37a8718a513054c0c852138d7a10c42589212a50f1994333802ea50b10a41a1922924c649469288948a50710c43468053095a4a0627a845aa4ff13cc27785eaa4fb072c0d448938c4a17aa35dc4310d7612c4449527b8d5e1d2293cc6af08d149de02780f4a4eb273c49b9240a34b469447b47e18fc219d2939c06524b10d5e1ab835d077d49c632591b4a4df12b4378526d924a272249ec9cf131a1952120c1f704811e8e01c854924821e8c44bc897127927064e689c0a3971f7c04946b583de018c04dc6b52395026604c8001013549ae1a88240a4d3109c01c8440a4bf10bc92f51b9851e0efa3efd1b9126d1f6e3ef86510fb5499e01c9240a4cb07bc35a83430455497e02b925ea4c707bc35b822a84cb1afc13252618d6646d292fc4b708b949764a492510451496e02780fca4b310a4359857b08d548be91788f6a41b0cdc18488ed2419495e13b8ba4a4ab157c0bc5253a252250a928c97d11e9493e4a08934a49b19a43b3524b8cf21b5a924d2430dad491e36b924588d2490e8cd8996a483109c3438549088148fe45991a5924a252c23444678852119a2cfc431095e46922cec59d0bb2167a91ec5350b3548ee3c4869b0ce948e62a58440a46f1a6c2ae91a6a1bf10bc86f52358072025a919c04f23ad48c61a1920ca45f24944d086d2a45b10a4235818f1196251a915c57d183548a6359858108d5489e0e791f0a44b47f4032899f2447025c458c97d1161488603b80b086d31b1c03d847a86cf0d9c1d58368a43f011c0a391e4a31b07b48c6520d83de483290ec04b243701ec0585219835606a400b81250159485e0f78339049e08ac8db86d8a42b23c445ec9c51179484e2c6847aa423005c00981a48cdf19bc32d91d30f2a11740af920f8026069a906c6ab00da08aa905c1ef02a6) (ReplayFast.packedGroup 6 0x48947f75315917a223a989cfc7092a3f0a983c56b25ef178427c524f807e2044354924e8db7116c22c869b0ad91b6636d864b0db14b7e79e857d1e8d4b4634b92f2a1bf159c86f522780f6452a806cff3090e3fda7f2c62f03ad394e26980c89ca3394472985ea9f9b3f1c2448fc49e670cdc19c8fcc9a4b225447a43219fea01dc1908017006201340238d251e66069c0e0900d016604e49138f6b1e7f01ac7a58f3f22921afc11f82bb022a22ec45e9129128a11a432586b320223d347b8c4e1087d3cfe0358f3f1fca3dc405c810f256b22ec45e9129128a4adc21f522780ee34948a58ff2a36f1a343bc86f0a01b349413383210146091403b801703560cc40d38f332296011c0268ff51fe640347b492431ee22d9c7f4c62d1ea93cce03b8d2522960c840268ff51046485a40ec81d0ae134967b58f33016604e403b8321002e069c0e08d251fea0134023922d006214447f486c5047e0aec7f9806b1ff2045435488bd128a11a27f4cff300d63d2c79f8fe51fd202e44089009a622043a7a5c06b236e471a692cff50642005c0268047245a01dc8b29005034e06ac200862d0a260b8c2678f6b1fc23ff47f88f41058613846924f339ed63ccc7fa8077064201340238245002e069c0e081ab066240240518f4b244e490e09e8f40a44f091403b8331201201ac7fc86a908d246de4a288bd021e3dce05c8f409ee33cfc2708fe49e973d1409e8b229e673fd403b8321009a011c1228017034e07040d583312012028c018847b22ca40143518f4b1ee23ccc7b98f6d0ede204480ad10f24a13d2e03b82450662402480a813d1e923cfc7a58f4300d24a4c3b791b724a1405603b824506622c8c804d243237604f405c92270cdf19bc80a84952011489e23d91650d4648ec034929311e222f408751bb9e9212547a1432180ee02c48dd832104de3fba8ddc32100ee02b4058814d2376489c95a82631fdd4ad61228ff324bb3f8492e900d1f3a0cc48b6525da62610a47b58fe11e8207bc8e3900d017200ec4a58331113205440d55227848a04e423d9165200a1a8c8c3cf6b1fc23ff47a08069230d46ee7fa922900ee10c423d90050cce46ec90ac157244e00bc26b8512a3773fd403b80b122ca11ec80982730cae401491691bb242a4a8a928c67d0da94016361847aa00740142449002a45348a47f952439ee212547b6523b9fd212547f2522d9ff212547f85215870e20840d4862d0a26174c267923aa0273fdc24f8ff8a01b471c9289262902313848c8466f891211fc806432180ee02c41b680770cde404c13380ad029a0c84408914b0a221ae491c925d0c82076c28781a9034e10cc26a82f100564a12190d14b2472441490a815723e2489c0d881cd0a1e03f47a884330bce135c017865f220211741908568a42b452c7f98f9d10164c4c8a585110d7209141b68ff50dd61b9c916845b242a3d3480884e1182d485635984691286252c89488f701363f9c79f8fe50076152c270843ca0274854122866f20263fcc7fc86a91ed620640358fff08d2490c96852af8d2e116a915c03b11154856337824506da01dc809827303ee48ac7f985110d8a48541af917903521d9431688011eaa196c22d8ff71f3a3fe47f886a924d9485690a8c1aa0270db403b916504e519be1b680770cde404c13392af1023055c8f881ab039a3d444089170a55f01dc80982670cde0db494a864924b94a163738811103a1e5433a525da29648e428886b9220a171437586e710222074916923b88b615c291cc5d90bc2143a916d1050a22133c7aa84fd0c5618b437b81a9034e1d9c17883ff06c548ae0ab92270a1e10cc26b802ea0273fd4809922989123fe2809c07706da09cc8b28ff28cdf0db403b8ff52026452c2889105242e1ae421786912546116c2678f550bba18b405681a9034e0534178802b09fa1bdc33a87e50f5e19ba809c27322ca404a90ad2291fed461e05c82c3022248541145013a30e404c2449018a45315ec80052259ff2093c7f052198d8a08fa90bd217202611fc80552178926121c80451058b9e4412900d2af04593e8630f8f549f3f3e842448f9e918f231c0085187893e121c80a51658d9611ea8a5c6bd08f544162e9850e82ff17cc0bf50efa1e64b7a22ec42f08b943b6037922c8f47126c3d150e380fa48624f0c6ab242d27562489224911b20bc44648898d4e22224d9c82f1365273e0279306939b1abc92e49cb891e48aa4e3c3d3240123ae03e88ea938b01f48b249b583ee452a4d6c3d321dd265604192f69327123496848ed80c623b24c8c42f2475263e0389284930f10a4914498580e24ad248bc1ed122d25f6417918692f7181c8824843905e210a101c1ed040510ee213843a887b109c21e497986de438a116c1ef045911ae214846a845307bc114422783de089a428c83110a1215e418885690a720c4429484f9062213a4bbc82f21d920fe417883e908320bc420485590622152499c499247101ce499807291af24cc46b48c39266230a490c987124125664c38984924b261c4ac4891924a224244cc9251131246e492891a9167249445948fb92fa23ea44ac97d112925c64be8970929325f44a448bf92fa22fa4abc9b512ad25364da894c918326d446048f9939623e248fc9d5123d229e4ea88a6929f27844a7490d93c22432174c9ad05d1))) (q (ReplayFast.packedGroup 6 0x26e47ff81770a861e1417c87a8822b48547fe8f9d0d4a49b205bc2450d9610c47fa81151e9602dc7fc45598aca156487740b783ee27348f88157038200bc05b8ff120021a9c4898999132e44a445c8811021e40847a04f4b8d96141c281835f22f206ac16a82d10eca06cc0ae815f100220dc1df85eb0846191c0f549cd9fe227343539000822b07dc90a8ff91fea3d2c8a381ab03520aec20282e1004a07040e782870a26133c07b8ff11eda24d445c8113822a00240894f4b848a0d7c7f889cd0d4a1a9c81149cda4da3e723edc57f0fb91e1e1a781a88ca7177c2f4850e8c6b159c22f40bd8d5219f492340038c6618d403586b324b215ec4a18945128e44a445e89ab12ea045408887dd0fb6000c05e86530c9e1e1c1fb843f123e14744f1927b10a910a63308732852318b40eb425b8dfe03060608290832b443c36841019ed604047f041938f8215a2080c321032a12ec25e847d20123fd48e3894b11ee251c465894322521adc03589cd08523fdc7f88fc10afa096c09c92430202064c02392971f3a3fbc00e801f01ea05dc0bc84d90636150c7ff86870875096e8048ff5064211f44e684291f82065425e8ff70afa12ec7f886cd238e251c88f808926223e740248f4b06da3d8c0a6929704b6007c1c581769ec7471c4a191291e8200fc920881f1ffd3d2e7e08fef066e2ff44058366832b0c8423e90091fea471c8cd8997129623dc35b806b139a3fe42148fc124f23fbc0ca81392486011c94b801d1ec63d2c7fb4f639ff2118423e8ff50b4612fc9258ffb09ea03d20cac32108fa40247fa91c7129623dc7fc806b139a10a47e092791fde06547fb84b9201a05347a5c649045b10940f54195864211f48048ff51ff211844e684291f82168c25f804d0afa11f48e3894b11ee01ac93c8fef2336265c4a3911f1196251445e86b708c2492c7b18ffb0d2e08b47a581c1022a043c110800f03293d2e4a588f724f23d2c7f7422da60616ac26c822c9e9710948764429a38e250c0f7806b085201dc93992431e963d040e080b923e2069c7ce8151245540267f089cd06423fd47f9847d096612d403d84af252e3fdc92180691ff23fc47a086ab09c23fe44088939225226644b08913244a1094804852d262b0704876c63103c9040635b842900d207bc0a9804311160404876531389be4642988c54b0b594c0e8e3895d0a594ade021854b0b6225b44b5912923364adc22052eb8a9610f296bc4cf09ed4ad620183bea45f18c40f15009817240244084b61a23e251a59fd2590af648ba47cc0770155096e59f8b6104b623e44958416a4bb110c0bc524f91a242f2116c54308bd064e19b8b29032608b2925c6790ee21b4291dc8d510a948be4a3911f0b5d48b603692789edb24cc7b65229863615a2900c8c903193dbe4a788ce926f24dc4994f6d90223cda7b4c67d2605273619086ef1ff20c8413989cd048a11f47b48f639fc23fcc4c78f629ed3091423e84af1fc23fc433e93031ec7203c80049cd939a0c827afd00110063ffa4e6c2730142091423e8f5f1ed63f047f080690d563fcc8e389cd24ba466c7fe89970db21b5c92587690cee19ec33e8ffb1ffe3fc437b884525ad3d7e05080a7048a11f425984af24023d8c7b48f6f1eda1aac33e926d1ebe055c8b6833106fe08ac0be854322b948061228fe11fee3fc435580690cfa49b411583311f8245b47ce51bb830a222a8c3c4690ede4baa810d15d0a86496a80fc60309ed3fb6499854b127644a488f89990b6214a436c4fcd964a1906267918886d3200c7f643219ed619041b4807922ca0c841338fcca03b0444988843c9f8b3f147e18f3d00d602e42709017a56a0442190c36900f2459432083211f9b02c402680471f9940367fc8ff1249e3d027e6cff5220a44cc60b8ff109c23d02190c3210c820da403c91651fea3f041228ff300ce306c2be8fcca00705cc0b14fcd9ff23fdc354929508d23d044a1919b2252265c4088ff1246e3ffc7cfc67b0dad204601f881086d30c843208f9f06d13f1e34384409f3f3e7c7e08c1b0afa208c7fb4f9fa44e3fca1b4c3691ed53d162af92a286d3190419083691e8a3f045d28ff3244a306c2be85811fee20548004f4586d219041908fc104e609147fc8ff31fc2471c4c7919b2002265c4048fff1326209c7fb43698c820c841b48f451f82306c5d29225104e3d267fb857f20013d167fa864100f6401423d86a3048a3d1409c814d230d3d1603d80ad008e490c591466f8c5a10040eb46419ed640344118fc700f2459480683211fea19bc7e6804d246e019c05680b104c605347a280b91e92171432084589e93400c7a4866f0a86157c7cf832b02a600ec1848171144e288c4635013a62a0442807c04d0d22116a7e4c7570a213f1e7e3882320193f1e7e392291fe919063208f549e93407c24490169e8b3d242448f449f8f40341908ff500f60da48a5900508f61a8c7e380671f9202c4059804d008e04e491d91bb0172403c161920120421254808500fa03a12548074fc99fea01ec8a5900508f6404c32b922d009a116c26785130c3e18b41c781e49f8f4c4c7e38fbf1f92013491b80690ede0b0c0588fcb048a19ec9178228a02701ec8a5827301620134916500d9fea404c806520186864802809c07b2296404a98cc0c301e94c5e1788162a44b) (q (ReplayFast.packedGroup 6 0xc3441f53718d8a08f29b7d0c510a94db6124902c823f08dc08f82daa6d70abc34c821aa6d30f542ff870310814d9e1028326a6cb14d42cc536388ea19d29b0c79706514d7e03f802ea6bb276c4ac8636a6b7049c8ee53598e1e25dc8ff829ea6af0fdc4299355a18e0722485c70305690c36485830ca6a70cb49a8c3b305614d2e3eb885289d34d2c27445f5879617d4070816f037d4d3e09182e0a69b1afc11e534b92ae234a492c92513b54d2634e8216a68f27644ab84eaa68b0abc1458732a55f015c957534380aa4cca9a0c1810f9a0d9299fc22f05b54cf6349933b80960862913c4b5244d49be348926e90934bac1838848a6730114975911d24811176348845ca1ab01f486a533782b600ba99ac6b70451273e03f89cea667056c0bb53318cfe00dc45588a911c6437448b82031e8e0f2c13f839ea6374c6c04b439f8d56018c7a3929305ce0fb41658907073d3f1e2a78fc6923301fc48c532f8d56244a996c46d0355403601a849b20194cae0288218a653249c20a51e58d3e47927a5c68b1e954c9e1df878d8f1a0bda7e6c69f00b23f32992c083069e0902991c0550d3a0c8c10d532180a611627a2c4ab1e894c7e34f805908bd4c7601b8096a3bf00cc02f91dea637023404c53198b1a12ac8b251e580b24a8a2c4c5890b0e17aa808c04f24b63d442a182f9202211028c3c6a5230d2506345843f232e136414991e491c3250447050df80ae437a7f6c2611fd94b2e28292caa62305248fa5303862e086a975c30725d54bee345843ea53f1ac4019813b253d4bae34482029ee31a2c7b852df8d5e00cc0a091b4a5ab134438052cd8d7a1bc295bc2eb06c921264248376a5431ac4031813f253f0b0c94ec095237e08a294cc4ad08b546c6365823e916b46c40494887910e22d4071527b89b211a4929843ea4f310fc88786d4a48f051c056522b80860c1410152198d3a086a8b1c0450906080c8b191fca42b0bac1ff8364a327173c2cd516f809602c2811c3db21fd408607784faa03b01e4058501b8d260862449c5351125405e30392f2a02b0114345900d060a404649f889b040540362a58440a017011c0565009809602b27f6c6bf0d263f36120823f043643ac10c4fc58d3e086a7e1c69f04313e964b789469ee7012c10a4f6d8c4a4a327b1c04b01553d7e03a80ac9e9b051c0554f4b808a1104101854325f515961a7912f0aca4ac27a3c6ab04a208a2280c06304a24b6a27dc4fb0ba614027a1c04325d53cfe3658127047d3cf639587809e6f19f496688109bab44cc26785cf0a19273e16b89458d8a451a48cc2d724311596117813503510c8680a8810822310041b2410185f205ea05ecb61233902de03792d4801f07040f240039ed6040403c8ff5016e099c94b9243020202dc1338079252e1afc11f82bb064212ec25a84bd08fa3fd448c806b000602f40078f470172138401f9016801f01e413386bf047e0aec94b80bd00d60904198856525be3cf42338945128e22f44658111001e06422b2c06b017200fc0888fc5117a15f44a28466817b01ac05e8565253a119a001c91900d63fd408080b704ce01e494b86bf04820cc411f82bb064212ec25e847d2292000c7a3901b01721acc950400380d63d0c00191f10382044c79f88bd007e251492c8f4c800701ac4e78dd51e6e3d3400192b6939f01ac05c803f0222273c45e854b128a49647d24f4380d63d0c94f9010923302dc19084b51fe502f6805857d1f8502de05b8ff5020201e4190847d123212e405e8ff881830a9c37d80c0939f02e4270901c939b24041cf49938c72247c4c040bd80d63fc480692990179246605b806b1fea11840808079064211f425f804d123204e49218ff91fee1aa423489472336447c4cb924b1ff61a5c27a845f0a8602ac12286d9132614a47af857b0b5524667fc80b708c20c8425f806b020201e423e86a908d2251445e8ff712321b144e680a9029a08fc15d8f730221273608080b700d60c8423e86a908d2466c4cb804d00f202ac12289931ebe15ec594491988c2144245cc76f1ff9222617583248ab31b2411f40b7864202dc2598ff2816f3fcc05b810100f21b2c131823f25620c842578ff5252e11f492185591ff102de05b8ff28387278c42a40b79fee040405b92b100f21b2c11f8321095e070c09c814d1ff20404190847d0ab23fd22b2cfc31e86019c984455987fe0aec7f88e491c8e3d0405c881109c224d449c88b912c2044c088852d0a5e070403386310ede3f040f28ffd06aa108c16883be838702dc19084af03850dee14786748387040403c857306423fd494b92431fea3fc47ce8f410a9613847e68b2682b317642f08512816f0c8405480a7020201e4257847d1fee09143658ff5016e04540e192431ff23fc47f78e491c8e3f047f68f9d03c60784318861f081a156428985650f9a22241bc837b06620be48a389cf02ee0b5416883d902b1222648c89710b6215247af4565a0023d2419d888906f11566267931883873fd42ac873f043e39247238fc123262ca458a822f0afe3d242bc81c316361fac598884f13ce27ac48388a3058e09f41cb8357082a108c59045599ff23ff43b7916f165904561218290816f091421881f71fea02dc9218ff91fe23924723867d022a140c2838f4b20021a9c93689131f3a26640ab855924b6) (ReplayFast.packedGroup 6 0xabc07180090d1a1aec49a86f3048e39ec3c18e7f0f473dc474347838bae179425d881f25464b0c2b646f38bd2175c5468a9701c212ec27c8a9a8d7707dc72e80710d6e07d472381b3036243748cd80b724b211ac7148e9f0aea06bc1a983311cf6091c93142019bb607d4723803d03ee39741d383b9055e038c34380090492018c546820101c2035c23e8a9b012a22a48cc919b095a471c7414687836606d494340e381c639fc35d8db110463a2c24d80310032006c004868d1bb63a1c8cc84e1116e1bcc3bc86f70cea1ccc3c1883b0f5a3a6c34387a28de73a2c73f84270d1a175c1da85e51d2e205c4058e9b0ad21e5474f86870a9249043c286750d5a2bbc49a86f3131522de2f485df0d721af428646bb81c622dc5ad8e8b097a39fc0258e4700920e9c1dc82af1bb63a1c8cc84e1177a07fc35d8e8308fe305a35dc3a7075e0ed490986bb105238a41b28e9f1cf60c9419d8d349993198439d4b5b9cfe012c0248e0d074e0ee41578ddb0bae17942d1854b0ad63a1c8cc84e109262ef46bf80d7014a2dc245bc0e300121a342f483b9074e175c45b87790dee33246d8804b055e2d6a664c8b700121a3437b87791046038c0448e8b1cfe376c2eb85e51d0e466427093a10e6e383402d856b040e152c66448b790463a2c0718e7f0062376c45b8db109363a1c27093a11c1a4a147a153a1893600c402a8e471ee24a1649f88b3263545f671493a11cb922de0718e7f10463a2c0248e0d0a9617942eb856b0096376c743919909c222dc6644ceb8dee2d6e27c8736916f391c70683b9074e0ebc1da81b50362028c133826f05ba39ec1928137060a37f409e8b5a81c7376c02c804d00ae391c6d88e0d01c6208c45b4aad8ef21bdc94286f091cb0ce464c48b7809a36c402c8e471d1600c474381410942026445588e3102e209474d92eb1cf50806346877f0de1038e2ef85e5048a094c1248e7b1cba49ac13286bf04823a7c714833100c220a4745859b0afe4a24465894723f23a0c256914a80130ee41d382b5155a3a4c6ed940b1cfe01640268e471b625044004825704a63a3c4148e7a80130e9c1dc82b5155a3a4c6ed940b1cfe504402c8e47053601346d880310402239447488b7116233ac7478e8709c6050425180e300120252675c05900ae12dc6ed8e931c8e0a6c70683a707720ad42f485d7076a13f4743917d09c6157474d832d061633aaa08c04d1b623a2ca08941589423a1aa08c04d1b623a2c02c8e47053600c42ef85e5282a091412b825304923a3c73d8e5d24d6099474f859b282238a2a0ad4150401502e6ed8e93155a17a42eb84370d06139427f940b0536391c0258db10062507421f893f1166506c0258db10062091498d541d892e3a1aa0dc0d701262c94032806300be3a0c72e8f3f1bf9502e2eb85e9086e13fc6ed8e93074e0ee415a940aa83311f404c54178946142c769541591d222c498d54138d221bc2a08c57f1781503e1a79210a7b718549ed540d80c24a22a05c4e51779502635f823ea80f128c75c53fd8b160d92556c3a707720ad42f485d71d26376c9fe84fd1c8e0a6c55684e31d0d4ff66ed8e93074e0ee415a85e90366175c0da81f522d2500c01784ff1cfe091421884e50d0600fc7418aaf01ae2804a038ae3087e02a449f8db111664ff2a03c483090a3a3c1368db0a80b10c42875403836606d410c81f50cba00baa00c3e908252ab60d981b5155a2abc0174de79bce138c26f8de09bcf379c2728eb8a7ff12bc2568274a7fb019404a53fb867a0b1a7d2c57b1f4a49627e6c6cb010e3f329fcc0e103794fde38d87230ce94fd634b86950ad14dde2f89376a7e718a43f881a10b353f2623681351f914fc61f2834527df104c495c90f12554fb641c86fd0bd54fae0fc81f705b54fa60ba87c10add4f9e0cc819f005d4f9630988310be6247a9f1c28d05c14f86217843309ed1f163da87c50ce94f7e2f993d2a7bb17cc9e991230c71230e2f993d3224618ea0a1c63d0286230c4c445db8bc2176c2cd53db83924f6689e8638a7af431486483f72756072439f80ff0a2d4ba631292e90a2d4f5629a862508da16d4893859924131f340c09208a7a70f4406b81bca7a3133c27f53cfa13e3cbc24290aaa79b08bc16f53cb8b12143a9e4c6cd10554f1e34e821ca78b189423b851685c71d9416fc2e3075a0b7a9e1c1270eae0b829e0c7e922fd25f62f7935d12f94efe39384f6a77b492416e53bb91aa214a9dcc905058908f6364823ca76f09fc4e353b58a7a058a9d9c4771ea94ec603f823aa75f4ac428849d7935245941b145518aa2275a9d6c74327570fdc30d8854a753135c064539b8d3208629b0c16526c117d61e885f50f42235c4ee939aa49b198c92653a78bf621029d2c15b27471e3c2a053a1869e020c8a1515181fe454210bc699042d4e7e4d48510a73b09fc150539b8e2e17ec42153998bf625f2186c7a10619259e3ab81270a2515464b38550a72f135c08d80c8a72b08dc8f95393912a25529c8c7250e3a19d29c7c3eb10a54e361e787a1107d4e160759384a7170a1c0938765080e0b829c4c37508214e1e3a18854a70b03940175383840a09c29c0c4cb129d4dfe1758328a6fb1a5c951537ba1ee20fa9bcc7cd03020d9a9bbc41126eb439442053738ada24962f084fc89cf2494273430d879e)))) (q (q (ReplayFast.packedGroup 6 0x1bdc8e040098012376c0718e8f020201bc73d803d1b6200cc12c84a5263622ac458912911c6267c100842f086239fc74186a9122508061008e7f0cfa490499789130f063a6c72e86a30d4a3a7c34a878903ee4bbc74b4201836606d48b482951c8e00bc33f81f70dae1aac72e403d81c63a3c080806f1cf6376c1dc83a7053208040fa81f7055e391c72e8273007a19fc12a86ab152e1b5c5468999132e038489486bb087e3a0c2578e7e8403038c747810100de39ec14c82010b4606cc0da802f085e10c425f842f1cfe038c74781010532376c2f485d71d0e13e42708ae28403013402580491cfe391c7068255202906be2178431098901be08080e31d1e06cc0d8806f034e0694198834f06a6397474f88090f4608043d6822b0f06018c4cc8db1225206ba404c5e50b46177c2cb84311d3e1aac2ba81b3036a06c414c802f03ea391c33f824b04562684031806911ee36c46fe82270576052c09b406f820206cc0da806f102a10bc404802f03ee397240ac5a30366175c2f281b51cfe2054706856b0a96292c523802e902b06cc2eb85e502f248a40bb480981c63a3c10f810100de0a646ed83b903660e9c0da842f22d200bc1578e47049628dc50a8a1101ae09d405489ec8533127c743406f8202038c7478ddb00de397414c87a3894a12646d8804d1cfd0a6610086ab0f5a376c36b80311332267c89488b1035e4c6c6d8420184960944723804b1b6101be7148e8f00de013402492f9035e39fc7068e9f127612642a5857f12dd01be0378e831d1e00c471485a30bbe17946d884a5040239fc14c859b0992459214cd26b048a4c6c45591292482202474d420180c212943d6803100b2015c7238e0d04ae4b6c45588b111c6267c101830b1d361e0c4018e9e80df00c471485a31d1e177c2f284610d5212342be80b700de16644a1894b225222cc0d78db11396024c262844701b2309a0d7c04d009239fc4998e0c8203038c7478ddb036208040d781011d061aa414c8db1009a012c73f8e47090609541258e7b1cba3a1c97c8811281e3a7c49a8e29233601bc2c0846a8533091412c849104a239ec72e926b1d3e019401881b10d0e503c71488b5130d04060d782010062038c7478ddb02020a646d84101835e091408082011d16038c74780090bd20ee41d385df075e175c026804b09660abc723824b1cba1b2c059823f257a4f0c6758512853309140d981b504ae09647238e7b22d20c8473f849d1d0e20440a091ca835f038c7478201035e0a646d884a31d0d0a660268e7f092a3a1a0d7c2011bb617a42eb81af009a39fc74384f909c22e9c0538c16835f038c74782010f5a00c47458ddb1b6206bc40a82990f4639ea40ac68701291eb633e867f1cfe016472347a38f46205474f47a39162267c3c1c6a70dad1bce10782ae853322ac4719129052a39fc4088e86852b016402b8e47231a38320d7c1b30362019403180611d06397471493190b1a06bc1af8e7f1d0e3a7c27086a722210406100803101c63a3c6ed800907720e9c0d886770d2e1a6434a8e7f055e391c74d8295053236c402d849d0202150c220893f1166226c9758e7b0d0e0254031806122f91a1e0a08e868643019403180611d0639749698e2882033a3c6d8849d1c8e0c84474810104050c868af87a285333a6c7238e7f074e175c1da85e5009238342b8832d0a9e0c2c64f8ced0146035c5ae42959c8e39fc74d83a70bae0ed42f282571b6201247068571065a153c1858be884033a2c0718e8f1b5e376c00483b903660e9c0da8e87040200bc0fa81f70cbe19b41578e471cba00f433f86ab04960c8437986870daa26644cb899f11c64374458919704060a6414a878326fa469c2558db11d064b7c8ef839e8f07157c2ae8e0d06163a6a343c65f0d0e1e0a379c00901c63a3c0da81b3040200bc32f866d074e0ee40fa82af03ee39743558e4704960c8474386870de61e0e23e848925463a0c2db847a8de73a1c747876f03ea391c0fb8e5d0496376c01e8daf0de636c413a814100c627d404a814f01fe4cc2379ce8f03ea391c0fb8e5d049606c425c8a9704e6192421281e486433a1c6ed85e90bae39fc27c849506421da439b42019d0e038c7478ddb001217a41dc83a70bae10bc218865d0cd639fc27c8e831022125427086a9127644a457189bb1332130c10087690e6e1ccc157883b108a3a6c37982451f3d1bce2178e7f0cfa197410d82f90f4a20343c28e9e8403204489489991272258435484e1092a494412280ab027214ba071cddb001217a40d985d7036a038c100802f085e39fc74384f909c21bcc4118e8a8de710bc73f866b0d1a175c2f285a30efe1ccc4228e9b0ad21524578420184023a2c1d383b903ea0abc33680e300121a342f485d70de613e43bf87368de707d472383a7076a497c25b8e0d2546157474d832d06162892100cddb03ea391c01e83a707720abc33681f701c600243468201048a1bcc23e86ed0e6e3a1c8cc93ff09763a0c6d880650d76050445480948de707dc72e81f51c8e0e9c1dc82af0cda1a341d783b50efe1cdc39a919925461ee474d8825101639ec1b183271d3e0c1c19c8ac28403038c34380090d1a17a42ef82011b621bcc74184b5015e1bc43bc814b0a251bce37984871d0d1bce2d182011b62376c0fa8e47007a07dc72e83a70772) (q (ReplayFast.packedGroup 6 0x8ac0048859117908ae749822b11c21eb42588e830d6217a42ef92811cfe231c478c1490a1d231e0498e93036a03d407984d905260ab4723868b118d23a674988e104563a1c3d684b11d061ac40328093036a1abc96f91b508d2376c09c813f12864a040798dfd2252238c73f82ad1282391a470c03311c2376a463c43f223a465a45ece9f117a04fc6fe807f00fa39744c78e28917b498474f422b8402208c7438e9309623a0c35882010112024c74584c1117a00243438ddb00664b7c1158e971d3e216635c85e90bbe2164099850e917b3a4c3d684b11d061ac40328093036a238427a80fb23aa0a4c15681391c8e025445588e324e2465a358c48b1d0d12c625886b1282a3a2a358c4b108fa23a40408dfd08621eb46da8e5d00c608040498e93118e3a5c35882c311e222f44c386872612376a4c3d283283a39fa258c8e9010237f421887ad1b6a3974031820101263a4c4c38e8b0962231c74b929f1bb623849508e86930f23a40408dfd08621eb46da80851c52397403181ef0112024c0d889870d0e376c04c8033017222ac0a7847708e22dac59a89fd2375261e21887ad1b6a397403182011d26024c4709283012e39fc45591292482205c74d48e988621eb46da8e5d00c608040498e93036606d4004802f11c24a0c0fa8e7f1c8e1a2ca0e8097115644a447192fb232e13644c347ad802600240298e7f283a004c004804f1c1a014472380531cfe00c4100809311d23a0c4128e7b202a1eb47458061242638a2474c0130012013c70680511c8e014c73f80310402024c032917d0f5b1eb491188e892df1ccc07887348f5b1a2c915429982de2c72100c0891d260a643d6847d250208043d682991d2611f49408ec1092e3b8a3d6c7ad1d1d226e0fa8051005d1eb67438299113633ac4fa8053152e014402780931c8e39fc3d68e0d12de37f402f8095115644a4471844102de080a4b7c149012625bc7494a9781263a4c09c813f1cfe37f44b7c50b1d2e1a943b79251133244a44718a9712de03e24facceb113610c414c80931d2636d46e68de513ea375c6e880949baf06cc0da805d00c600bc0fa8e4293eb0a646758dcd1bca226c2188db50112024c0fe82751bae025402f89f49bcb3a4c0da813901e625bc88e8a9693eb27d404a4dd79d2637464559129152d27d60d981b500ba018c0178dfb029227d26e6c89b086236d46758299012606d407d91d5052604e46e6891711d222c404a806300be05246fd4dcd9d2606d407d82ad1c8d33ae14c88e11d25226e14c80931d2606d474180651136238404a88ab116244a4471899f12de2a5c07d87ad23f92a5e26c84f51d0e464473f496f81263a4c14982ad122e391a470c1b512dd226e0328e93036a04e444d8031007203d427a8e7e913704e40498e93036a238407a80f309b213d47438293055a39fc8c88e47127e226c48b48e182721aa404980511c8e23840298e7f0f5a1aa493d48e181f20a4c4708916930f0a4c07d496f806200e401b8e7f1c8e13d415680fa8533024c004896f1e8601fc14c8a97130e375c7338e7525be39aa4c3c96f152e3a3c8e586ab0d0e024c8da8e8285333a3c4b78f4319d6002403e805d00261a1c0498ded11ea22c44a48095053200cc01a8de51ba237344c386a9016e37aa6f6c09312de3d0c67586871bda1aa48e591b49bdb024c4b78f4319d637b4749800900fa01fc7338e3324623b6c738c6c110b137b6004807f00ba0aec6f68ed31cce477c7a34ded8012017434392291bda39c401986b7253948a6004805d23be3d1c72e51df8012017434388f5116202548e5c0331bb533ae6758ee309223b2a8d8c3b50bca21143ca51318cfa10fa42cc6f710b21dec3b34f4392de194a358c6b104520b0c6fe496f875e002404083b9010e0b6c042802101263a4c72e8dfd1d1e376c7148e870d5600cc25192a123be3a5c45588a911621bdc361912921ba267c40892311cfe3a7c4c88e9b0cf61b543b491cc864344c442040939d2609146d7832112de3d0c8af8009010e024a7a1ce8f04ae391a049c09306433d0c6d840939b5e46341228a971d063a3c19082570d52391c234915f12961a1c6ed88b30066024a8c6ce8f04b239ea6d7cf43048a17a42ef918d22be00246d888251b5e46c28d9c07f0a1d46c672e824d1cf5457e028915ea31b3d0c6d88e4704a645f64128e7aa2d3397472382491b61225e44b92c4a2bf1a641568218a223051c0044f439e863dc6009804700113d0e6f08245015638fe0a680089bc317a42ef893b80ea24ea6dac1b3036a07dc043802e8baf0ac42f485d7036a03e4079805309ed36be03f80870a1d35fe23e80929a6b186c0e44ceb8916505a5adc05528052bc633c82510da92bbe368910f10212b0e2ff83d510812ab60c487d71c7d2a6e8658412952f3a3c2488e829343021c8d8498b920224b24c3c1b324a925be72e82511d1d24ee03d850e9267122c96f48c78d1a008401183b50bca1ae455648b7918e05c245ac1b103c5207e34686f0902b1fa42cb46878012376c3438dfd027a3a1a343c0750d0e36c2404c4310a191e8e0d981b5085e01340174789824e053a35dc2af0e710d4e30d9356853300cc01c8de0852b22040f1422b80ca46cc8fc420184021274a0342019b7612546da41018cd21cea071c0571ea101be019931a807b) (ReplayFast.packedGroup 6 0x44fe3ab913ea8ff1cfca3f5451a8a22142a4ac2eb21d60ffc41c9286a927189488e5491840a0acaa47c6e9098d1d863b0875b282952363df820d0655522e39582b2a9130a3ca0d540fa81e1662380c4d50eb21c02a43c46d09815216a1e87e6a85f032c0de49b5936a50bc9a554838c564a32a40c3c70fcd51fe07f928ca8fb11b42884e8b87560ecc74553419da64d040e354738c5a1d5ca39547ba3ca51e62e885e109fd51de0fe832aa8eb24a420a5473826a4a32a38c1fb282d51861f59460a2a34eac8a88d34a8df032c6f6541d8eca5072a36c0ff052151ae41c828b077d51a61ed821128cf1efc19354658e7e03fc7b6538d8c364e32741ce83058d518e39f8780a8c327444ee945f9d6a24c29e4c7cd2791517623684c6a8b71c3c13f829ea8b30f6c1df8325041e473aa1ac1312869515e375820504e551562ff8840a8a70b9448e5451873a0afc1a352d987e60722099c13325b1513e0d982ed21d151262ff83d5289206eaa26c6e528971efc4155423825e508aa24d10921c1511e48088d2a88b083c8eb5443888a13eaa20c083047d4ee61f3891504fe4ee4493543f8c1a17aaa1ed0f908294d5e3039356a197432c20a543b888613eaa1ccfc30add50de1ed83b306220abaa1ac12b005d26d68bc89b500fe375aa19c6ef203550c62de9260a85f273c4da808303ad50b60278178a8571cbc94f542984420dcc812542787660e941dc837aa84b0ecc1d28326a84704a4017542185de1e5244bc8970085507e193832900aa0862685c70f1a1550762039138a8371354380541785da00baa0ac3db21d244041778674a5a3181c22192d10ad137ae1e985ff1bd64a82a08c8d125414cd63cb832c8ff71fec99a540f8bc21432a05c2dd28060b821bdd10106f60efaa03c05123e9500e03f8240a7ff4a8487c8416a7f3117c26453a785de0efa9d0c42f086212fa9c6c10903914e1e22487c90d410ade15b832c901310cc404535187b64d429bbc21105654d9e87991cea6c3014c22f535f804a06aa9acc07904754d5e22184f6a6a30ac4187c30f077d4d2e317840910b54cfe2fb870f10814cf63b08674a66b1fd433a52eb8c0e4baa998c5370ad14cbe14592d4a53b170494e531b8fd645fa98cc3e521ed4c2687081650f2e15ba97dc6190391271e1e49399138e27741cd92f191461052977c401077d4bae22192d6a5bf062430c81c6a5a3178427b52c58e1a4e9a960c0cb25e54af6106827aa54317fc9e9529f888a1a8294ec4430add4a664bb85ff22124f4a943c675250a08e41b142b787660ada942c7e50fde19d2941c74b0e9e19d2088c2eb022149ee102827aa4e31894289526f87b60844933c28705614986236859c8e9b1d343a88674a4ab0f549ac51819062460259ac4a516692bc63558af0a4a30f249bb51878912461a8b1c68b22c53cde2448f36926f126449b523387ea4e1a747c4cf1d1d261e6da8986a45719ec3c148e18d122382914c24f265d488e1ed93668a0312942804f3f810e3cfa909c07d25810ba60f982e8912307c4448428583e20a12484c42b121123f621588fc899b10ac26648fb885623ea8f9c3d11ee13b4e30d8ed29d830fc476051df8c3e4a326fdc3d51bf5474e30192f2a397011497d51c980e24cd28ddc5f72719465e35e926e9f8f126c933404380863f1a8bec07723e13d1602b8f44a2cb021498c4e9b8c5a3a6a6e8c6991ba118d634d86349b6b10c46da4fc380b23f0a8adc26d2679403e25d900ea23b021c8b2511180b2474a883c3f72192431430d8ed3038e1f340c0859a9fcb17bc28e863a9ee317f49fc4f4b8bfa104c87c93f89e8f458494082ae9e87277476dc8a312293b4e1fb88529d9f0f542ff88d121a206ec9b090e09d9708bc8f94ec18c2e4d2a75ec7e50fde4fda75cc5f927a53ad630d90c9218a071c19d88528fcf17f43f34e9b880a04d40eb4e978c2618e2747d2d109f13a2e1768e289d0f18442f986388cdf06843374e83a18a214419e891c916f02e401d88b69cff1854418863b230225fc39f90c923ba03fc0e44e7b899e182c39884fc9ceb0fc48834e6b8c72399e8ad88529cbb0ffc99f4e3f936218ea719c3b3074608141584e2985ba0b8405f935e9c1b0f6c9a883269bfb0f6c1c6820526a24d9a6fdc5ff037937b60de8deb91ae27744204de580fe47826f0c0570ac64df26edc63103d1229645281c88fcf03640de47e18fce1f826ebc4091fc9374602882ad0439373627684f10bd533ae34a803c873300e433e89d4869b0524919434b869a0e641a54b6b80c63d1a59ac67d032a499a54bd12911c63d2a31ac0570c6927f69138625096a1a442cf900f0c0e14d428a49f5808a1a2c22049878d2212b494c80872546452c4a1c607099e224a4a0c07722d923a67808f8104a23dd244dc1b3036a226a470c30b04051ac6894913084534bc41144201840236c435888e100ea4442470c6b11c7e01ec329485990b23b3c76584931d69216642c8ebd090e3ae242cc48108fe3b7a358cf711d26238423e88590d62002242cc8e108fa3dc40498e9301422c5c34386b1a3aa13d474988590d6123867b88de10159231e03d80ac917b03bc3994859836a0ab407947ad80ea143a358ce471cfe011446344b1808a1a2c8cb422b80464722100c20101263a4c2588e830d623a1c47088e91d2e))) (q (ReplayFast.packedGroup 6 0x110c89a5395833a4e52ab1c6950e69084e109832aaac3436c42a53a9851a4ea216ec1f903ee0b72987c5cf261d557e34c8e94aabb08dc9ca807d05bd552e099954a8ee7227c3b9489389aa224a9aad3ab07ee186c9aa555b84ae3c3aaacc3252a660862aabc23305bd243e48794a4a50f0bac3df87b1250d46e641c91b8921f243c62255558eba1d8c33a490f90fe243c94c8c42aaa7198439a5551a18a52ec41883ef2192431469a954701fe247413e82e0aa9f06740cb802eaa9b04d474d954301060b6aaa5c2df27c608dc01755498c0e5472aa3c3f10c363b4c19f81c6a74f20dc9d35545809e0144195554385c20b6caa0c6c504813c06204862f10b63bfe6eb85950a2104ee77f8f01027604fc7a7553f8a7a17aaa9ec8d52a770f1420a55398c4a539aa9bc6ef01594d8e289851109aa4d8aa59c40129654caea99932b064954d691c85a0858b0cf416253418c360fdc86490c5268154ce192869d065154c63e685a0aa5f10041b1552d810a06aaa84c4cf0a261d2ca84552b8e064bca977c2eb25dd54a61938699283d549e139827b00f2451aa92c60b0e4e212aa91d4470541548610683269d070fd44828e82a8a31c0c80b539387d61052111c22504464e4a1f6c3ed218a2434a28891caa3f09fc14e551d8b6e434aa3bc16528ed546e03a80aaaa33014c8fa55178c52075aa8ad0e521c152c617594b0a1b31d0c1fa90d92465544e30384f6aa231efc3d89282aa1f18b4946490f921e2f0aa86c41913d1542e12a902c9087235c42155098a261d3c33a93f72a0f1a6c27b55058c5e43ca44bc785112d4db6a828ff926da3c62a82d50504a2095c7f05367839e06740cb9366a9cb07f4a7254af80ea01e416d431387660c4c158490f921e529247cc8f9295e02aaa82cf0704963c2aa81c3db041e537aa7ec01b005a05e2a77c5730092007c0bc490f90ea243aa66c6c50ecd53161ea87e6a9771cfc9d551d987aa439a4dbc46f0a21243e48789b707fa4762a37c53b0fc61ec4a105403a7224d46a0d8674a40f133ca80518d87ee186c90393aa936f243c8ec89b7297651bc1c4837d0272463436294c4a31b06c4143932528060904a0581d7004653bca6685dd0dee4d426d8d18d1b6151bea3791d8a99b53348e0546f988a51bc4db94bb036207dc14394fd05c2540c52d9494aa071b1412080831d3553f609a89b6a9f3120c79354bba9764762a77c013003a0f6c10882b1055e1cbc07a54bd87ee52f2a6ec2eb06c152ee4db828729b926dea5d89b7181d53b621c909ca9d7032ca7749b7884a26da6f6c3d50bfe37b2a74c2211e15210e4ee8842a9c7011c05549b7a97626dc60754cfa86a0a428ecc13903c526de622946f136d3cd639991d8936f04e44db81e29e033c0479a81411ef9527e3be8510a8b336cc73e82591d2126de4db94590d7e08fc03f94e89dff3c0477f813d1e2951664db94eb05d653b409c89b729c653ac4d080830396073c0cb823f0cca1b1417581b107b604e4a2c94cf041e0c94193805710321314a4f8baaa9cf133c28b54cfa39e0efc2f38516a8b30bac0d883db05f23c646d994cf1e2651641df91cf041e015c7838f1104aa458aa71c07929f126de62289b728df08141ed83d528de488c192879702ca438488490e6a8df17fc1ea83b31c6643d4381946e960301dc0d249b797b204e44db8c451602078a635ce7d1cbe09346d94b0185d60d841ed81b1034251ac17583630f9a0f6ca718803064e2c040fa94e6936f31146358bd9136e21fc4348c4717262c2c6214f65a316479c15a49b797b23d945ff887f10d22eac1108c43188e3c2c8128f750e86096409d813f0eee37ec20c89b69ecb072c5ff8bab04423c2c8128fcf04b20cec816880b206931ae09c94fd29f201dc03a8bd910fe21a46358f6502122e4a7b2cf791eca0cdc7ba550188da53fe312850ca9fb04e4a7c8077295d53ee4688dfaa9f30f6c2b992970156083c19294f787660abaa07c625281d539e17594e6a9eb1b2403f823ea9e71cfc28854e582ca0c92a5fc015026d35ae30c83f71d8206249034c6b9ad631ac6b68b0b87e652fa580cb0b16020fd430b94e4a9e30c441df54ef883237eaa76c3650d9208fc03f8290a9d708ec9d894e981060a42a73d469250953964298ecf13c5538e17587eb06c5538603b81aa921f52ec607434b921e0d2aa6fc047055d537609a82daa9b71f3442b54d980fa462aa5ec28705b6442c07f873f297a34d2a6bc2111c19535603b807503ad534e00b81aaa99f0bac7878e7d299e0d841b280790ab1533e17581b1033a065ca6754d180f20902a67c57328b1533641b9414a18f431c91954cb88fa1b5aa64c27b04e6531e03c91e0928b01e44a254c5826a4772808c0452021530e959832aa983012419554bf8e864e34a5ed0c7275552ee20694a48ec3101c3b052f1a5e22772a5cc617246552de143913ea96b1014874526f8e4a49ba89fc405227d52ce3f894b183420d92a57c0750521529e9b894a6a95b17ec2718840a5d3020c97454aba4721662a54c23d225e08ec041859ca94f44bc9d88510a94b04e40f5549585d651a4875883729294cd60b29334a6e7181c9b954a3873a0d12a50cbff06e62eaaa4fc0911839239e47387a8936b18bc20489b4a93b0bb40ab8324a9370f2441f54998ffa216aa4bc75310b5) (q (ReplayFast.packedGroup 6 0x5a0e34892a2ad03302c2d28c0cacff0fac978567d986e169461f567b8c223102b3cc3f907f644bab23c0592c8d0c4e1ed83129e970f447a55677826a078ab3ac87f2c7139ae3098e6aace7182c27b41018cb60402b38c3f707de3012b37d1790b2d59b61f9831484ef07d40fb8276acd70f441ea8bc6acd306f46fd83d1178d592e0fa964aaccf49449b68aa0accb03b4017500385da400ab31c65f0cda1ceab30c6992675332632b8cc8acbf0fa420a5637862e58dab2ec7a701e9596e3e483268f6f1edc342565982e600bab2bc015002604dab2ac5a52405594e46881bcaca304940f2564f8cea593601581a4ac9707dc138564991a247ca749d0a9216612447964de79bce3a4a9a9c3db26a54f66948850ca6c31a5c22b52b58d2e4d8289ec04906591fd620187f52bcd4106318886d03c9406603d804b015d3f9e89e81c6862b18549ec81c6861f0c541874f0d906a0bac95a4f09a0323c2412582571e193c2678482511fcd406680c8f3104924102b23c3db00a6015c15b56458d4a1b52b21c3b3074a0cb2816d643204a40b412c8f0aac87590c78c824f1e1d590e128824d2095590623d86630a8158fe1f29204ac7b1394829563b80fa01fca6e56398c6207aa4bec51912f958de8b083190add35d62f885ef1ae9505e8809417077d58d64ac863aa1cb439420b5633858641ca978c3c925e2526ab18c8df039158be493953aac5b0fcc9ed562b8ea618ac03a8809005d58a64ac863cac4f149428f8c168b0718442c1535f803a4d7a8a8d0c521920a1c1ff91508f7b1ebc3de5625899e03bc8ba55f18a2617ac29b9554a40b47cc87c953a9ee303843888f7086b306c41ac81d68ee71dcc4f342179f86085c90284faa8ab0f5446890d11bf6515406595f0ac4748cc88192c4ac4307645c9561fa2062102b0ec68d2219586e1e490cea37f2dac8df8500a97f01d4a5f80acac330e1c11792491cb9585e83690290672411ab0ac083228d0d661ac83bea91b0f0c86750db871a52321acc35921b525e61f28978ac27011c8eb56118a1612fa86dc15d0f231e4417b42fba1b63b0214ec189069106fe17d829d037d583e94b936ca71b0fd49c6560d8c5248f2b05c3ff2b51582618188a6ac0f1fc40d3560582ba1e32b01c625220d344e1788d12ac03068474d55ffabee1f2aafec83107d957ee1e48840abf314ec2f555f78fc614ec2cb51a38d8e468a765c27f0796229a6cdc6570d32549a6ccc5a10b89344e1c38eca860323fc4538301053d342e88686f72b8524ae4958d9b1a2a1c446d3492b92561c34685492b9b32344a1a3c2e707ca56744958346abdb081caf655f587be0efaad1c38706c5439ead190e692f30dbc4bc55f38d321ccaaf8c703056557be31586750ff61d7c42d559b87aa566aaf6c0f1055d57ae3c9853d05ed57a61b7959c859b0fec1ec82ccabcf0bcc1b155e5845e0ffca5e55e387d65582af0c53f0f294fc617393f0abbf573442a55dd880a04d49f55537aa6e09c29f8c36f27e1576e41b82f5077d576686490c522a1575e2c6850e909f1cfc4275485878e5212adfd0e721c20594adf55d591a25682ae9c3cf25895746ad09109237556b631495acab9b0f54ae655cf8f3624f2ae6c9e313d624c6aca8930ab9707d40fb8272ab93081c07882b2ab8b06c4419862d0c16133c2f590f321f61cc429c85552b8a446aae3c04701e9571607880e92a9e533aae1c6570ecd56b62db923ca933274446783cd21ce0c0c87053c7ab5a249a6b6c3e507d635b29cec273278e09e24e6c40329311c9e35e867485fb182c39392f2853b0c1417e89cd05390bee1e582fa9ee34e74a238f7085ff0bfc14e55c18dde09e29dec3ff045e0e0cae088df13d23b4c9d587cd0e7e4ef2ae0c38307ee186c69a81c701fe0604aded5bd1cb956fe3cb951cab7b0ecc765559587aa5652a28c0cb28a10bee46788d3123a240417d53c780964f1a17dc39d05f60a721a4c3f10fae0d2476055bb82ce05ac44c55b98e7e1f3442755b7846e0b6aadac35505b556ce17883be84370144349821aab630bccad7c7af0d0956b68648d34ab57095c82555a9a19243149a083b322a10b3614389df13c6236c8a842c9859a0e6c16455a78eda2102ad2c70309f54fbe89a85e1231125e69f78978ab470c2c87055a1879a17e40b781ba861b17fc0b7830cab3f24a4acec3e50825277e1ea85ff11a243444ef515187ee4542acdd4c522124b1296fc3ef25bd277e6fd89df10815666143954d880a5532acbc8d103753f1602c8fc4ab2b234486890e72b270c24870559184fa2472ac7c017003e02aa3dec7bd0ce9210e2ff83d5108637eaac1c05124311eae21a842f0ad11e9e028804f0649193e3d5864f0f4d4cf61e2829ea28310148a0475b8eb64cf2a69d58329a603daac6c3c50541243e48794a4ab1703f4aac5589865201541935587809209c2ac2c0fd1d35243e43a890eab07007400980f6ab0300a400d80f29d6b0fc475a88ceaaff186c1fb81c6aafb0f743e38609109555ee1fb8eb49a6b0fdc69a55798c0e13fc2f08570aaef013427d5575aab2012c19255738eae4a326ccc7171b3155c631781352adf133c3b28512a9435284607556d88da52ae31294aaaacf04d4ab3556b826a1d5c9d755698e7e03fc16f55678eae0b7a9d7d3af05bd55962da8535226b) (ReplayFast.packedGroup 6 0xf8c0dc88cf218a5c620d7d67504ee21fc318932b01de17cc065886508f21df493d874f0eae1dec39f823f205a36742d18f87035e2a527c3c5a30eae49ec3a7823f205a039407580ef07b65a6c9c296bb28e205cca3493f92e35367643287570e7e333e6918bb088f309dcb8282772cea18c443f932b08f20524b6b447984ee59d4318887f265603940758d9d07b61da43c087030e3a1c9415682a70402333c011802102421444b7584792e064e443d896be999f0804318932b029218c4995851102b25bacb7e843113425c0c0f281cd28e240b4b5f862d064a206440187c10c6a166c2648ccf266e3c0c7c48f8b092e3e1a99bd63317394caeb28814e8d1f1a3ca6b4a9d87b61c0c38e8725054e0804b81427790e209dcb8b96748f8b21fc0f24563a506578401743c19e864e6213bc7c50eae59d40a7825b0196158c3be827b04164af413c82770e9e1dec39f88650c622a740f2935103625ae4218808708da5ac494182430b464e9c2f983c11a4659ec31c96531301348e30996c50c720fac1fa898129f6348a54ec75704b61dec1eb841f153a03ec99584311b6a5b7a995d1051eaa4f842ef96de953b00a40da96de8ac718c443f96752ca21f14318886510fe59d40a78a9d0eae096c065932b0e9e1df43bd873f03ca4d440d8862d2d7a10c4281846d205a17cc64b861319225b1442a85a313c613244688fc30ac603ec221969d2d01158e01280272a225afc195933702f20ea42b14c9187d60fd4648532b90fe59d431896510f8a1df43ab93d9134240b428185072cea053c065863110ca21fc3bd873f03ca17cc0d89659192e5b9c1d583a107620f8c99596c52e36158ca8956e78e7e1d3cb8e877d05222844b73571d8b465a9cb6283e30521325e65c8ce1192e37ec87c8914ad8b184cb628638ad4f1634b7256598f8a1df43ab89a1205a140c28384310c622194b3a814f153a032c39f970101f6401401395112cb25b9c41582910f9a0f8cb5389e32e3321445d856a78be659a64689668acb306c42c685870b6e0a4430683b10bd54f663e2863110fe59d40a78a9d26a307943168f552e12143a99bc025004e06d49d39283270e1a6cb5347ab8f821eac9f48193266e15ba68fc62527b132de61185a7188132ce3e0844b2cb215b2642c3eb07ce0f9468f497d997232dc6428cb11966184c4be47c5ae3221fcb3a863126a210c40f2862d024a053c289970b09aa0064aa287c5108a1af43c0535190fe59d4318935103ca506e316812525194d46318967510fe506c9a8571b975216a45d2541b83ca18b40928513029e1354b85941b0e754d460f2862d024a4a349a85719acea1444b8bc1252e2b21fc876568b886207dcb4557139e4612547985711864e5c3e86f8324ac6758cc815570d87a620fab85c1e50c5a4a34289970989ae03eab83c3d103792a7600d80192a22551254cc8d12d392a5654c8a9d0a322a52a02c433280933fe1e88cfe9b3b03bc79e872b09f60acc374962523c936166ce8d8b0b4a36126cec5a70b523672b82c6eb24f55c0e2189417274e11e411556fdadd61444b7e93aeae03007400980faa8371efcaa253518f02205c40586e30dba14440ac814f08624d44a109545074a03eca0d80270ce9103e20781bcadff5b5c3948780adfb0bac16f83ff1b6a43a49f180faadf73c541249028adf31a44b514c758c2618543088c74adef177428756f58abe544ab79c69b08bd468630a91a0ade344249cc56ef810647c2861cecf1bf60ecc86156eda23a144296cc10925b15b5e1ed877f293e0564b4d84310d7a1b8c40588172dad5bae2ee85e70a255ba63128598a4ef49dc19256bb87b65a6ca8896baadcf10c44d4951110555b96042847aadc7007400980f29fcf3f9c31d56e18d9619d27c3cf8d1eee3c0c7c396b51f1d4d46375880b102e50849a856dfa74e4a0ab6ed27108f54ad627a92b4a83f507c591568fad1e2c8ab6dd1490b2d5aee1ed969b1c1a0ca410896baadb3415c12c849d2085415e82b848520bd333e6678cbd0b4a32fa667c5a90b4e333ab6ac7bf2da95b5ea109402ac8f591c22c56d584221a82a01c6750516500ab4cd6972d315b4e30983eb2da30f1c8c256999e465a6479856cf9e323c442418f12ad9b195c23d56cb8bc2174c2b656c987ba212ab1ad63513d1399e733863aad8f1c5c7ad56b1898e06bc3c0930d2a221d2c8e096b1225d5b169b7897ead87184c9c756c189ae143ab5fc3ab07420c9ab5ed371047e10040ce8290ad770bbc94156b9a25e19bc88e5291a522145ab5bc61307d60f148c256b580c62782b59c61307d64612551c15b02f12a5654a96ad15455a6e0fa969aa88b0f6c158944505695ac63f2882a861f4db41878e911b665abe1288e5ead5b0fac8c0568980fe5a22b55c5dd0bce1432a05c3b305d6502a67fc3d519fd400e29c90028f6f0bbc3db56a9893a4272977c1b125dd5a9e0bc832aad4b03c4b2384fa93ff280428c89fead47014c95156a18c2618eab4fc0cb2d3b0f1c0de5697ad2e429c24290b0ad3707e4158569989063ca2b4bc491093a4252b4ad0491e2e094c7fb569387924e4ab48d1e509f55a3e2d48b26a83f169c59453518dba1b8c40b877f283e07ec1d99350ad1b1c0c100568b8d964fdab44d3b10ab24ada5b8c5ef0bda2dc2b43c68f0d260c9ab42c4252c71))))) (q (q (q (ReplayFast.packedGroup 6 0x457476891e51d4a39a471a8edd0afe482c70b856710553496191822708fa012c2ee85e300f634942cd9005257e5baa692c323100e089c134825f00f610c423e804b0776179c1db85e303ea4a54056814b019200bc0a881631abe3a0421384951c6e39b47538de91c0201b491681ef007e02e46924d5f8d3e3d12191c22708fa09a412f83b1076e01dc19189a906c63e7c2c68d5f200a5baa871d0e31d7e125477050e38932127c75d4f9f9d1a089c403849f1d110c8e403822704d2097c12290e308fa3e7c70c91e50b1e157c1914f9f87620edc92083631282438c1918e199c32122424a8eb69c333b342418eba8647558423e91e5246e150c74284891dd63e7c75383231cda386477483390f0a4a4c18489bea48320348715229a452120c2468ebea4533b4424c8eb6a1c7438c8aec48d09123b82871ced1093e3b327cfc67b1dd1358e03a92be900f09b4748422784da3a447cf826904be09b41228226864739b40388ecc844f43741d883b71cbe39f4355922d1c56201c4cc912924520d8c75083390136498c11380691d0a37fc1918d5f896616348714323809620d474683231d021a7c257859f0a16116c6b18e990e8645cc6af8f3d04390c8e000804b24da45749208e0f0a863a7419191e8a45339f440389992252466c41c85e7077a17742ea81f524523a348e38e8508621b1c8d195830d321a747408e891d2a10ec74e5229a3364c048e38e84900f1aac0fa88069f3f09a412f826d048a07d44cb8e911cbe39f435588079f3e3a74aed8ea12452201c74652298d563e7c74e883924523a0436c89910d8258a674c95e18ede3a22aedc6ab1f3e3a7436c86d70cfa3a04ac192371d1a3a2494795b58ede3a14ad2c6c31d31560e41c883703ea10bc34f867488771a042a484df0875558635486ab1cd13b1e33e867b1d8d544634d8f88a9f7147438682a6a9af19f424191fca9131ae436282748d6715ec35987dca8af1aac36b54218d721df437852f78c0e4bdc2b842298d5608a2a04c3b32b69501620a839705954fe63a19180a7b30fa430a9184a7af0f4c38782a68ec320d43b053cb87b2277a9e3c929125e4b0e46890d112b2459e0bf90e0a117133c8b34a938632560a548c07725852a3e5488a9306de2a3a843d08b0902421a826d04d0a92410a9ddc9e321a22b0a9d4d43d21794e1e2d28e86a6a70fac30b93bb2d254d461b98baca66f184cb1a938ea65718042b452cf9e2247de2408f128ba717842e98568a17318749b24b73a16a42e42a490a096db47dc5b6851916e547de292851f1b0144e661580e11789434e61a8c430b52307a733c6131ccd415e303856896cf148c2948b669f1f44747c6c7f125613e2e07782b29f1318042d990d2856f0f6c10282b68c6f17fc31b912121c13e1e06595a49eef4fd43998839259d3da69e384169d17184c1e483eb0c7625fc4c08989218a4344451938f107e104c3e6879706da20aa177c2ef2aaa3a2a7b3c3c90e1e4dd4a9d4f098f765b223bac775113e260a781d629125d39fe2e086df097d38a638f92d48f871cb43e1884a9c1b16ec0f14551a3761e842a84d9d879a06ea6c2c07f2811348eb6e851099ff0fd47354ccfa0ae12742489050997315c42b684ab250132ce1c69456992f101489c4c91878e33fa470c04111c12a7609693a893af0bd4af049b78eba52224bec3b904021c0c1d382b4873f09441cf48cd87ee39fa342c2dd1c51158e31293ca88f3186c9eb432180e22332153c5f10641073604289d6835f06bc1c096750c6211e499581490d0a59d431884792656039407580ef07b606bc0f281b10c5a501441381cd0ef61df4b4d88711036203c15384c708e2140ca3893850ac608449c382b126a618341dd91f6854f21940d7836d08f259d434286312656032c0f294b70c5a209c0e6873f0efa03bc3bd8871071a17cc9b882a707b65a6ca02897d042258dc94187ab28de32146c28f870792184cab0497d8be636749b68ba2854f348c6678d9d197107363189675035e11e434281e50c5a209ca0294b72656039407580ef07b60db4b7f96d70a224c3c0ac96eb0a261e048978a9d09aa206c1c6880f0e061c9415682a707c60734a10859b1922325c0c98f47136e11c49c8966712f9325eb4092512cf932463818511225e3c246488675136e4a0499b8f031f1a3e2c7c48f771ece3e3c2518f689923599c5494a958896400c017497dad0228c465947ab980e16a4605468588f206bc1b6967510ca18c499580cb0d0a18b40928871071a0e044138825152a1dec8af941b0a261444987970b275e5c04b3184d71342014c3d584c912fa4db4b8d497d8be63c2464b897d1922103a54ac1af104a209c1c0838d103621c4b3a86850c6211e49958865261a1e0439f937104b62a541f180cb06da17cc7c380cb1c193e1e2078c149c1b17cc30988552cd2278a54ac6312656032c0d8836d152a18c499580cb26da325c5d1861319220f1cab04a95952a0c5c7e1856f09920c3cb8d4d9d990a103a54aca95199f41bc78b825120552a562f98cce881f0f1c20746858c62079423cc425035d09de0d995da835f21c413b967508f21df493d83db0ef65a6c3a5874f0eae1cfc432863110fe4cac06580eb0be606bc011801f02425aeca88816502f238340f2821105460c440d896bd0cea40b434293a70f9a) (q (ReplayFast.packedGroup 6 0x1ec6c0c4b30161357e6d98e89103a010c713869d0eda1cfc38185d50bc63a043c08e9d09be36042598d5f1d19389e744876d0e7e1c0c218881d008620e441b81f50cea3a043c084df08de36026afc56915df15246cb4807900e38ea49cce891d02207423080071072179c41b85dd106a07d46af89390d261ae433a801b20362bbc3be87670a1e246409a8e95076220d426f8afd297a29fa6b4c14729c52bbe41c88330ef21cca49cce81000e24e426f84e115de3bdc8af8dee95df357c740893909c2389a49cce91103a2bbc71a8d5f1d02118402180071c3e24646b48811126a24e48cd89611cd2022473191c70a5e1dc47394e699d2a130c3b88d8095df3a446af8aef1c4f11842f385dd0a1e35a600389191bba397c6b4800704a236cc03a8e2695df3a043b480431d221aa433e8aee9cc7001c09c8db300ea3d8a720c5e70bba380271ac839106657ca713c1471ec5387e2f396f69c3301ac4e44e019232143a6f8c6b92d5535a66b48e809b834704b554d699ad23a224c7c03f131d35a66b484df09c2001c6decddd22be3a526dbd2971be135a640e8007174d357e23096aa95cb1ba49d048299cbe093c73e400d8af600347d246b5998a32f43d08c9c84d30154981424d849a1ad2021c47d1abe09a48b080431052122c2428eba905336f423f8db68087357c23e826922c2010c6dc8ae51d6d09a623e826923ca207600385e70baa2072134c0070bce1754134881d89f2457c27b426984d235a46af804324be3a1440e8dbd090e370240ec48b091e3b82134cd691abe010c00385d50bc620a47e2881d04d120a61d485d5076e178c3e0856d10520ca26b4ce011abe010c6b48dc49c03010c6af91af1b7a12447664d5f9abe01d42ee80430bce143a6afc47d000e45ba576caed1abe3b4423f8ee09abf124c2408ecc95db3adc75d84871d7d010e23e80431b662756003921c8087010c477c2271d2114064d18e5e844f07d43498726819f4ac49fe911c800f089c003826111de1404365958313aa033c5768dc4819f127406749d59b6e3b0c2518eba900f018440348ef9d12357c0038261048a07d447789d50a021b2c4d195830cee3a443b886d5133244a45678e809a6f308460b8717177514062808e84959f00e498949d5aabe140400381f51d0a268e41c883708625b82477cd5f0a02001c1308839106e07d4351958311de268c76a8ef708621a6433a49a3800e09846af86a32b0623bc35385011072179c1de85dd0baa07d47428ea11d2a10c434c91a291df23bc3b88e9091df0914740864b0072137c21f912913321b64748458f8b1e0c5a280c2270a0236ca410d1c10a19140600382611d22001c1228839106e1244280842f0d3e470469b96290db1159e3b78e988a033a0433e8039048a275218bc837106a1b241af8800800f397c11380071b6509ae6de849f1b81033e24a8dbc800f09ac00380cf0922018c8d240cf800e43744cb88f5116223bc894826b0d562b3c12280cf062e1404081431790363a047468fc71d3905f633e849d24d1033e00390dd132e09ac3558acf048a20840678103ab06040c33d8e9c82073a2425195b50da9033e5678821000e43744cb88f5116223bc894826b048a3b1c06784a3093a3aea067ce810d561b540318039226202542908e88800f09ac003804389463a22003c245159e09ac00386ab00c62dac0f78e81007219f42b38e9d0dae19f401c84271332267c89488b1226249a4021809509b2150c7078055062e05f40a8888b0206033c6ff834d1bb9159e33e883710660c6434e87cb0a8611048879456800f09ac56782451072179c1de85dd0baa07d4217869f000e159c8d18ea12456206c74e4567800e560c0318e850ace3a7491f85008acf19ec9158ea10d823a648c38e888a031a7c41b883306321f2c2b3855d1c1e14047464007ab06018c4cb919b000e3a6436189c91d09001e744876f133e22c44cc89a30d3e10bc03186ab03de20e42f383bd0bba17540fa8e0122220a4c70c8095000e00cc01a8ddd1c1e374474a86790dea461c38c893d1d0a13648d186351d421e1474e4e19a2220a4cac181411bba374474a86790dea461c38c8e8509b211bc8b04e01862e4b6c7074de99162267c36c4d699daa122c772426b959e09ac7484aed892e3b92567c22704f21b840fa86930e4e357c73e8839106e560c33a8acf1d092b9624b8ecc959f17741d88835076e178c6b4848510160d8c75086ef15da2b3c3eb8ae51046165a6b4cd6910163b226b4ce65048a1ad447a894923f2208c75f4d5f844e36ca393c839106e10c43934d37892201949224d258862468a4dfc033006a373a4c7c4e5087d201e24e92348abf0ce41a18e2e8647398c7178ea5131e3aca190c7d71d6639e419b8e4084d309a46e08ed1090a3afa134c2691b6e123c75b42698902126c6dc4227844e201c134880d24821b1cac190e284d30c8c403822708fa09a412f826d048a34946af8e190bba178c2d091e5246e150c2af83211d6639e47208e21241a3bf2190c3a9076e0ca4ab083b106c226fc7318e2f1d4a384c7578153064126feab089bf1c4e39a47058e77067616041848d36937f0ce46b48e3d1c0a38d433d83090f0a26fc9314d69a45a23cc4ba8d690b023b649068e169ad30ce4419920b1ad234dc3ee879b1c3d357eab0847d2452) (ReplayFast.packedGroup 6 0x17fc4df851d0ce6260431c861314052a4e092850e9407298c4f9c86514e526fe4df842f11a243444f049bf930226fc0e285a30bfe10c42198a43100e173c52d86390c2a184c5078a7325ca143c3a9812514c614a44f8493f838a168c2ff8a5b127e18e24dfc9bf14850716218842f097e1ba40e2493987d6104a0e2c1c514b624e44dfc603100d24e641d866b0cba1ccc53183d51272235c4ee92c5148524e66fd80cb148624e430f842f1bce27cc2718ec5137d27ce2178de3137f191c87941c5885e26fc0e2898111a2434433989e19bf62b0c065870309f6290a4dfc60f086a10c449f85970c2626fa49fc6130c221854307843108662a04583850d0a1e1d4c0928b030a52280a0e2c42f086212fc2ff8639038a1ba449f869d13ab294c2d28a4a927f290c28e8a62838b10c421a893f038a201c2e78597137f1fa453941c5886210d40e28afd0c4e20520e2c1c50ce70f5446890d1295a37ea0e2c8db086210bc2608a43086610d431296e90a1e060407f81c5086210cc312850f0a3e1474339802d003600a44f8812514e658ac5ca493f885e26fc525893f11a2434498491d88ddb1bb405549bf927e0f5446890d122cd24fe4f1893e931f27cc28f8a7e927f10cc21a91272b72540249cc4e109be37b2477d1091585180621784350c0223bc2b589338f2e0594a2448ef885e10d4995481d906a18848794807886610bc9f084f90e061f7e0658dec8f5b15242a594488d3b10cc21784350c0e15a4a8984f90f2e1c0c06588428d0710c421784a1091e424a2c7d0770b023f5a21fc4a30cfa00e421f87df0129065640884950329157637b86fb05c114060a6804d2dc603cc056802524b9025602f813f0946025225bc67f0da9110666796ce861f0f4c38785f1108109a6341898e84a31bdcae18732844f0114220410380b2001c6da8fcc800f001c74440b5921e2d02021c7ed0b2d001e128800700b2179c2ee8103008612e449d80b080870944ac180430d8e1b04b554043816a010c11386cd04a2001c8b98fc4849f0f5487b8ac2816b010c08182510d3e001c2ea85e3016a1402021c10304a21a7c2178839106e167c6e082510d3e040c2cf96ab04a21a7c08191a71d1a094434f81030b3e560c3608227000e010c187855d1c1e09a4127430f84a21a7c081859f2b061b0411380071f8a0be402184b7061d1576128869f0206167c11380430a9a3a7425bc0b5049f3a1473e8e5f049e3a82187ce9d0cf63a1472f8ea100e21e1492c91d10f51089e0818251044e12ec748422784a2040c113800700b2179c2ee87ad0161089e12884af13a9040e2c788070b1e3a140fa82510d3e268c72f82512b061b0c2b380071f8a36cc0fa869f13461b34187855d0bba10bc2ea88390bce0ef48d1869d0632163c11386a30086018c25b80951162267c081469d9b66163c12895830d3a1b2c742469d8b1e1a74403c8ef1d091a762c78e8504a2560c34f842f008620e42f383bd0bba17540fa91a30d86159c73e8e5f00c62784750458f88c220e4128842f106e1a7c6e08db30aba089c12895830d46001c7e280431d2a457c6ee80330b1e0c3c8da458f8d723a64499882518d515761138007028236f225bc6cd04a21a7c0218007006a12dc8af90831c3a27841348eaa896f094434f8043000e00cc4df82690ab9089e1138db3000e09447e1870307760ea415a84b704a2001c02c85e70bba36dc28744b7800e09447e184af203203bc8b0424f849e4a3a113c703044e12da2aecdef1bb237ccb5a8dde844f0944ac1855d044e1b0c3c0455d84a2560c6f882510d3e10bc41b81f525061e0225bc4b701121c0c12895830b1e23bc34e8df1098e157234ec76d1d221ae474c458f896e022438182512b061b343b8855d08de131a2aec2510d3e010c00385e70baa178c8b091e5198613f4a2c8a9304d24b22280c2690ad912de12895830aba1b1428084ab096e1a8c0038fc50086163c3b88679061e1b544cb919b1d0a471c72f458f84a2140425b8e90861f02241dd83bd07620c3ca2c455d84a2140425596aa8a030ea412891e50aba001c7e283b70bce1c0c8b096f506a3209c19442519abe089c74881f51abe14044d18677000e4ac412882271272022474480430ee23a04567912913321b64a2c83511d421a9c36845019d023a2412880431272357c1138e910ee22b3c894899915e2397a128ce9504a23a24003915f1d0213846ee42519d02357c1138e91127200e40448d5f044e3a2428084c9103a010c33e9191127e44a4459899904a2163c71a8d970ed259122c7c67d04a2010c2c794571ce5163e1288d5f1272010c0fa89a30d3a3be491590830b1e201a280c81d0086001c65d82519abe089c49c81f51d223a5412886990a0124e649c8aef044e3a12577caef1abd398e2f385dd0f5936de03a8f4c9abf24e47424aef95de3a446d98d5f1d2a365e2188839106e07d434c95a50ce9357e74080430d4a3a243b7867d0da22664894881100f6001c6db915f1bb92bbe6af8db31d223a0402580071c4e07d473189a30d3a3a740fa8e6313461a742f185d50ad23a2426f87710e0620746cb878115de3bc26cbcd970a923a326cbc00713421d5c6cb4e639d12012c2188043000e20e441b81f51d321b0c33a869d1cbe01ec3558e9d08763604746443b887644a44cc924a9c4f))) (q (ReplayFast.packedGroup 6 0xb4300485981c25b1a016c87f00592056091866e8c0328d430089f310b21cfc71a8a428c03180449f88591486205428c8a3a902b283c4f9802d0e7e0fdc77b85a315c9180639f89f30c0200b442c8a010eae27e41fa85ef2d8a27fc2188023003610bc2d188148c0327cc3098859005a1cfc21884330a3e1d5c55e83f510aa279c4f489eb120e237c451938d131e18b428780ff0c02501456d460190b200b43008879140d27fe4ff851f0a4a2b8a503ca070a3e2be24f9c9f3005938d62f796ac9abf0fc48c04859805a21645a04b6dac3e4eaa587c1490011294e1f4953a93e319ac32e8d5f0e6d27863008b0e900f201c5878ab70e222be216cc73324cd00b616c802d14a6296a479c5f32c5920761f384148c8b218c5a0402d85b200b440e86451c69207631084330862143c0118b6d02921914004881c8ccb03bc8ab42d994c62784332866b0ece3b5432e8431086627c430f860311e6143c38182d905ae080487988330e6a2a1ca5e89d493e327c409c89e10cca19ac3b38ed5005a168c39f8a5b1d8e3c8a766c7030eeb1dd431e4ec78a5204e4219842f1d8e18f44bf90c527563b345434f23886610bc7638ecd13a927c64f086650cd61d9c76a865d086210cc21789f1024e441428784f909ee187c0778f230e693d162f98a5a9e4721d40f24ef78be65b124f0c02d0c922782734c007056127864f08a5b1cd2199433587671daa00b42d1873f150e2754778c3f72d893b46291851915e92786335866513c2187c52d860f0ece00b42d1873f0be618e44bf90c51daa3b42589c1650373032c0dc49e18cca19ac3b384330862143c093883313c243cc3028ed503c52a061e88f7093ab180458944358c261854545409b800e0eec1d482b0805b071452d873f0cd619945298767038a296c76a8a53086210cc21784350136049c882850f005a18942b585f313aa25fc8628ed08137026c5408a3a9dab10c4219862d026a143a768ca0f275629ca766c7312ce53b1e335865d086610bcac084f909f6357e30587348327357c502851f15e900b6016801b085e10d4a7e819302ed294e4348ec693ab27543088a529d8f18c475f893f03d5357e28e8d5e9d8b0f249624ec38792460a75fc86921d907a643481e89d7717cc1e393d8957f180455f4b6d8c5610c40118433005246a42864b6796da14745b3449189223c8275bc9b1082539ceb2489809c6b06c471a4e698be217bc57c4a878c022a1a71ac8352a0938ce0ff8fee90b3182c42c4e1d84fe49526e0c3d71b8137ce3dd8df187ba0ca26f7c8d1285d379e219842f0e6203bc88d4de387924dea6efce332445376687c81ba9b830bac1be83289b7b0fe41b04db7871a08141954d97a24618f2574cae30a3a2ba26afc5291401333e1fa96c4968318045354b0787d639aa581c98115e343448dd49d593aa18e2577c51f0c752166219842f277d07160e288590efa20220e2c8090c3e10c4219850f15de19ac33288670ece04d40e2887b03c1071604d81c514d52bbe30f866b0cca10c4219850f1012049c433876693c3008c00d91d500112166218842f097e026c51d4807900e2bd438b8ab4900f1c343878aae8b1f163c82e46b38c3a1662242c3fb2359026e4f0848508fa199432e8431085e201c3598487160620948438af10de2205c12282671016428c81e90a50f0a01c404d46b3900e2784242847d0cca1974218842f1606424c412908510b22bc4378881704da099c405909915de1acc81d4af1900e11f424289e115e22c0a403c9e10902124c4034b03886210bc5819097093e424a581c48d090e427a4f0c42f13c2418c23f905495df10c421792171fe92b56b4b848f094a126c84b4ac78c4e17aa341c481091a3c92242c683086210bc2428f231e5211fc7964485886210bc242848b092e4252242c431085e427424290a8940718541f78fe691e7180c9f048098c3e2022300c60109ca21662188433085e10d432486470c862bb442c85ea8d67426c18383390d66148c52d46b3958e2b54b5f82eb2b451396217843109ca1acc300880709264142403c43120b51ace300842f090e1204829409b81360ce447989750d651a0e3418431085e4b3a272c601100e1394501849508fe10c4411905e9407201c30084e508fe2786218905c89cb201c2728a5a893b1274a7c44e5885e18f44c088d121a213944f04807885e414c218842f20a21804244848b08fa10bc5778f251406052c52d85230a3210c4882893f100e079443f8af495df208c5774af18862280c0a5949e95df10bc82a468389361a0a477c8ef23b1292eb7891f29407008c00d80ac8f5b07c40f988a68d3b17fc2738ac28c031a7452d81c58c9207143238aef0c02280c3d68a4a95df3b8476f861f21e5205626086ed097d180651d88150b7e1802567c14b0981205652d869d9406071440a8a43159e18f42d187ad0d3a292a567c815148610bc4c088d121a237ec7c38ac2902b280c40a898109cb23448688dfb09ca2b0a40ac1c5147617fc31e863b0b46184c30886150c1e205449f8a818862008c00d842f098212fc37780aa902b10c421a8a81102a2a2a274c0d909d1280e0e28a029527151c4a74a03885e414a4dfc16523b1071651d89bf0ce6071249fc431086618b454941c5838a280c5678981038a192449f4acf8b72296a501c1c50b46) (q (ReplayFast.packedGroup 6 0x7b435d85672d5e397c01b899928ad00de15f822911c207b472f86ab03de238c01b893c857f1aec51c422983da209426f86bb11c2159cb5784b71cbe0cf41a086ab06da20b441988350f0a1f4436b8d95198e265c40d838f21ba3bec6b88b6b057e0f2404ac9d3082100de0f6882509be1aec47085672d5e397c1148007106a00dc13a8cc6806f1aac003882d0dae265c4cf90dd11622dac3a282831dce395c01b8203122e02541e5839e896f20940f684df1d32159c47086bb000e12dc0f68e5e896f018c72486a5252643744cb95e1096d159e6d9822991c21aec41281ed09be272c0038e5f1d12392474c8dff0ace19fc12582c300d208a24e5c14b00ea001c72f8e891c921aac2b3824b096e02b44cc804d008e44a474088111bb923864128e908d77209435d8e9091573a2424f8e8c8d771aec74444df9d223a2426f86bb893e29da26fce891d22001c724867f1cbe092c355873f1036203c36b8e9d1d4226644cb88e321ba23849188e0f1c56137c0248a91071a3d4226fc99f1162265c86e899911c63a440038e490cfe397c125882d106636cc13a803716d6331404a8917040609fc1e9839e84d709ac25184a51dc107b641281ed1d22209c26f85e31d1a1aec2858919139e3a14131834f2dd236cc4e58e2a8d773a2474685e70bba37fc35d8a5b0a1d1aee24f80071c9209141318db3006e37a404a44df801a001c7248e89106e20e48e085e70bba20d43b48771299a3a5416b8ceb0d2e143c6ff8e9d1d021aec24a80451476296c6d98245104e02547469275115507b641281ed2c523a420f6c8252d56001c72481ed1d323a44352867f1d1229d40fb88331346296c1228263096e36cc4cc88e309be00dc1018e810d361a5c74e8e950f021bd46c88ae72b9d137e0038e490cfe011493c84df1d2a1a5474e8b3514ef209c7464a5b810e44742ee85e325a649ac52d4a7594ea3a4474484951d0129d67488e8914e6128c24f8db31d1a01341318e2694e73a44535ce8909123a1236dc5d50bc61b6a531ce6d093e39ba52dc8270b35290e00383bb07520abc94089fe8d77001c1dd85e70752175441984f90d7528ee52183bb0bba0ec42f180471476296c70f82db223a098c97c82b91c4e166a52dc047248d28ee41988351476342a521c07b1cc528ee02388390bba20cc41a876704a21b0c7aa80ef1ebd28d60038e5f1c9209246d94a21809a488250cc07b25292816024919494030fa41e385f313ef50f40de49f18a5246124f0c00d056a0ac405f915293ab00341ff828705d643aca2781b512fa1e9c017963b2b6d26c61d983a50649263e39c869709f124fe00680e72cc92166b408c0e9013003434c803c900f003444d80088feb005c9074645801a1fd43ad460f97d64e1c5f6460187864e22006c00d0c0113961f586130be23b0a016c5f31d2e26c40e2400d8c62003401681ea886b493c4c044318246101489b402d805a20242184433880a4d3a218c00d127e07920cac67d032907161e38938801b10c427281c514b6201c32284350c7625fc8628433146a0034016860f151648cc9ad8a768c1f10c427281c514b6201c32284350c7625fc86284330c1e28849198a728c1f10c427281c514b6191400688cd14e513960e28f4488671394531443189ca10c443a89e08863071452d851d146a10c40168511024e03fc219850d0c56183c40384e5001a263c6f38a7515fa216455e498f950e275455f8859a18e34d2403c1d9146910be1fc842e8ed70df48b846ed8c2648ca345c5290cd70fd49fc465d87f6442a272c879168112f63098aee885f0df495b4193884a3fe478c8253209500a6212827a804748944c782472a15006e09382de801b003443f8023005a10c400d81490a21008e219842f09f227c427d401b801a00b4218801b085e00a40798dd4801b071452d800d004621fc7688ae88047008c833866b0cba1cdc3bf866b0cba12f40c98736897b419c011c1c5004621e425e84e5156d12f60e2802310f212f42728af8897b008c43c871714d5008e43a8806801b19ac32e8431003610bc01188590e6e003426184bd1fea086405490670dda1a2c83246ed805a41a2345c01b005203dc3b58af5156a281406d8f4e897b00340119065004600b483484bd086210bc00684c310b2008c016876b156a0a6c7a7921f0a2112f6335865d10b21cdc0119066801b19ac32e88590e6e008c23e8431085e12f4260915b1fea21d440390ad214242d440b880b0d162dcc0069082897b12f42d1801b005203dc01181c514b618f44c088d10dda28048f989f68ddb071452d93df00462abc06c8f4e897b12f42d188590046071452d86ed03b203fc31e897f130243244688a1910c628ea50cc5f3100e2a1c30a93db07260a9c53548598046064c43c877f003600a407d8a43143221645354a7594fe14745414023886200b428880ff08661434316862b0c1e008c2d181c514b617cc31c897f130243244688a3b94e634d453f91f314e928d6218802d0866143431681c503c51bb600d802901f6053a0c9c02d0cd619743c088790e75008e2178431098212fc0e28a5b0046006c51a86ed032528d601684310a2210bc5674a0f800e395472785491cb1281e44e884093ff0eec73449f9adf63fd24f9c007055d263e812824b209500b6016860194b6071632481c4805b) (ReplayFast.packedGroup 6 0x437c33a83250d461b2436b85971332238c1cc8c9d1a9235041018235008234cc3eb8e2087330034191867f006e02bc1908837107207dc02282270d3619d486f86c91d1a0afc1cc857b08c90e6675283051c2d0afe15f8eb2844f00341918037015e01140fb86cd107220dc11386970cea1b244154227806e0c8c33f80af1d1a0c8436682271d563b5c77c86a923fa0c1c4cc899711c6466c4158203016e000471d846b0aea0c5a113c007076e0ea401b8327064619fc74680450642089c2b3839f0d5247f402b8997233602dc1cc8f511c5d0e661838f511c79089e00383b7075200dc193832306421b3441587cd044e27fc6744227906a0c846a488331a8e1c3c6a2887d10fe350c69c861307d654f49c740459d1a0c841918037087207b47408e7d04aa4ce4022822707323a12113c67f106e177441985e31b7237248b191fd05f2266489488e3044e472c25885430f961a544018dc70b2e372c38b857b1b15011612a93390cfe137c76c804513321e0c4018edc808b4ce476c8045106e20cc89488e3044e472c25882030a86136414982f90f961a5469b8ed689bf095480a867f0d5247f44cc8997233602dc26f8e0f09fe38da26fc67f23fa266447184b1052644a48e584d9132e466c79b8e1909be374c6e784ff82ae012454b44dfa43e37dc8088df48873001c72480371cfa0034057911d0d960c840fb83230d9a00dc00388390bba0ec441988350bc6095421c827b256226846628cc727e61fc4628882b220e4a1c3de89d1193a46ec65e4439864602bc0fb89a3223a1b2c190803708723a0474e87bf04aa405400688390bba178c40187bd0b36383c02491e88873001c1d483b70f2e0c1c1938be4864322ac19140af864602bc13583208683440c7694321806e0c8c41486cd000e495c057c037000e0c8c3668273105202bc03b80b1009a438c5d240af868200dc00383230d9a09cc41480af07520ec44198835076e0d8443e8439194e33146638321198232c43e688032d860f2419389eb193a228caf44439815e0d0443e803707620edc1b0800706461b341398829075220cc41a8a6308721f34401832709fe140426f8ca51946326c65083f10be239ac24f8e8a8a03001c72683371c4913fe00383b707520c9c2088c988873438c3668007075217741db85e30b3620ac86f83250872157c64c8cab1952169c72a8ea9060a386a21ccef5093e3baa1a0c87f015f0c8c3668037000e0ea41db882904e60d0421c80af0642200c1938411193902be0268341000e1b3413985dd0bc602bc40184ff2436166227fc3b7009a290c1d88361107220dc2ea8833106a178c40086572546116c39a856d0bce175428084fc815f1b3441585e30bba166c0268a430d9a20e42ea8833076e437cab181630db629cc03d847b015e199c49f92f2887300dc1918341000e1b3413988290872200c8718321906a331c1d883b706c2329c2ee85e30b360c8465f4439806e0ec41db832306820d8400386cd04e620a41d485d51066178c19385690872329c35a8eaf1cee0cdc71e4439a1c60c8a1a0c0070d9a09cc41483a90baa0edc2f18a91064a28842b58439073e327464f922913520d0221cca910bc61754510856b000e0edc1d483250776179c41b88330f961a541589221008e0a6c27f8c8319163224643843902de385226fc5f5093e137a2facea9060e3bca2b3ced9060e3a921a0c3b707620d8c00383a9064e283c2b385f50a923abc73b83411df917d61db83b106c63aa473783411de9159e1db83b106c63a8c7328ec90683091c47243239d220c8c411834089bf3a9c1838ee8868300dc26f88170baa178c2b3883710720d0440584df07620edc2fa81f70cce0d8c378887f03ee39f46358a8e8beb20dc41c83410e4e5084b554341801a592c1a045678d2215a47468e9d1d1210447408db30a92128469f44df800e0ea41db84b7902e0c9a208c0071cfa39241838e9c873f001c1cf8e4d1cb20c24703439fa3560c1c1858e12867b1a341cf429b800e39246ee829b1d290c8e0068e91006e20e41dd883707520ec42ea83b70bc60c8c0c08823067a07dc35f82670cea510405994d115221a44b43814b0ad60b8439f8e1f223a06842088e8d1d12124c7404411906610448c68833106a36546a495d11b0d0cf601b832310460ec41db833d10160d8a208cc7318ca5744637433d801a202c03b8839106e0cf420880b1015a1b8437381db2c9d104603b85dd0bc6005c00c92110356076c2cb80b30dce1c9a19ec80b00ee20e441b85dd106620d42f1833d002e006490881ab0b2e1c9c37186e7110a0764059433d801a01dc05880ad0dc21bac37388850cea0764b2643239046202c01b83b1076e0d9419186bf04ce5342191c5e30bba166c91383bb0752001c01b833d055e104403a814b016602b41228049009a178c2ea856b0bce001c1db83a9064a0ec41b2883309f22bb426f8323096e3ccc72244b7896e0cdc19d8e7889bf34cc6798d591ab617d46b044b79c72381480a8e30882317742f1859b244e387a1cfc77f0e690d0637092ba867b179c2ee8047029a24ec05642bf800e396c1828e20845301942478b3e83db001c7244037800e238401b867f1c9100de2b381ed104a137c35d88e12d5e397c0318007006e08a44cf88b1101e4c7472d42298d5658a436a403791c2)))) (q (q (ReplayFast.packedGroup 6 0x2b54b4c91f70d063c7a55fc88113fe1a343ba83fb24f60534143872f069a0b6c118804f015a12fc1db8703040243aca2781e3265a3a6a3bac28707f627fc397834d05b61a3432b83b70e060804875804f289e15443bd82ad0e7e05e43ba927b046205342e092b28eeb19242d194d12562130c0c98441198632ec660851d0ee9064e0c98abf04aa556a55fcf0704b23fba55eccc7059a33124ffc3fb076e1c0c10090e907ae440402782ee876f0f5c1db83bb000e00dc1938325157e2b6c4ff82af0d2a2b9c95a8819102e2b8c55e4ae787ae0edc00387c1064d2b9605b88e50d7212fa56dcabf07ae0edc0038325064e20e41dd85e7106e17541fd8adb00ba03e417082db044e12c4a834adb957e0edc1eb8007064e1e5c1928839106621fc40b95630f7e1f0414d8adb15c7001c41c883704e6572c11980b695b705944198adb29de516256dd449191d2afe1eb83b7000e0c9c3e08abe951b09cc0118a8c959f089c16d4abf87f60f5c55f83b7000e0c9c41c83bb106621fc40b8803159e27fc45e82ae959f0edc003832502ca0c9c41c83bb1066558c567829b0f4e496c0a6805d02f24adc13d801f2a852b3e3cb883328922f1a55fc3b7000e519a55ed4ef09912ade17589d5106e001c4ff84b1064d007600e801301e92ad6312846d1ea92a6e54d81c6955f097ca684a978bfa03642074a95905e17dc48f4a8f87ce4812545c3e921964b62543c3e9078e42fa541c5a70a4a18f253fd4ab0a22060439f918c8ff314f40cc859a8fe71fe43f980b694ef17cc74b4a7581ae548c9ef4a7387924dd420a45558c161f0c41981b10c5a422c29b84cf0a263d5453988e50aaa212a539c4cf0a263d544729512913b184c2f6889d237529ae23696e894b70a1c52d4a63850e44dc52dc2db21fe20241574a3b878e37640e2456d91a24344adf40e38ada038c2b44a2191a243448ec90f1107d283e3af8759016d281e1a79358854b0a9415583be93a70cec19b9034939f3f6419c8fce939748e489349c9891214ac4ae89c8801b02fc027800c927b3f0cb3084fa92771c3c4bb89d913b6240420c933d28ee476248bc6b9236d239637b86c3016d238e1e4965e91c317b431c48b7a3b222dc6fd482d8c3620b2455c8cf13a2226e6fd8ac301961c0c8e9482d87ee43248628d3510aa03fc39f91de8b0b14cc308858490530edc41983a9000e0c943e548218c5613543ac8512801b003486a42ef801a0bba3fdc00d15291f8600694028f7b0034a3847b3801a505a3c1c00d2be11d8600687bc8eb70034aa7474d801a57ba36dc00d2a951b5e00692868da70034aaa46bb801a1d6a35ac00d2a111a8e00693628d4300349414685801a533a099c00d026519fe00694348ceb0034a1145f5801a1d822d6c00d28290dee006837a8acf0034a13455f801a52522acc00d0ff5154600686848a0300343f044ff801a3af226fc00d113500f6006803c896300346754465801a4e4221cc00d0e990ec60069284873300349f34323801a4fda190c00d27090c5e00691ce844f00348e040bd801a1eca05bc00d0ce900be006802e808b013403d84af08f6167c4a1845a80831a9c33d86d2806f00dc191804510520104366800707620edc406836304e6397c73e8ba106723a8203cc5f10c26281a02ec04f2621011619186cd006e001c03c827b016e0114a2086c50179011619186cd006e001c03c827b016e010402285e70bba0ec41db91b300b901e601b832300820114b558079252a001c1dd83a9106a20e405b94cd0ef60ac439f82270082168c2ea883325e60a6c6718d031a0e34242fd83f52d8a19246824227806e0c8c020804514d5033e2fb8550816f02dc0208037064601147208323006e02f602080452d5502de0208819101a00dc19180450d9a001c1dd85dd076217542f1823104f602dc170864902964acc056804d03c615c40e58d98816f0c8c01b822f008201144e78e1e808b07dc366800707760ea41d885d510660edc36589a3223a021cb53858b019e0d948978819008a1d5c13d85b7252a3a3c15787390d4202be0268458808b1b2c88e83b707625a9c2c58365225e5a9c74d83bb076216ec170812703c501060208245008a02bc19186cd006e02dc4158f8f048a179c2ee8e012d5502de00681f71072179c41b85dd0d36268c410405d8ab20d9411d4041808a00dc05781f70082268c34d83230d9a20ac01b8045015e07dc02089a30d36001c1db83a9064e1a5c88e83210bba20cc41a85e30f9a26a402e8d471a921fc48978e9b24ce3194674910706a60f4c4e880ff273234f422795731a7e4cfc6a2405d83ee268c34d8410808300347468045064202bc0fb83230d9a00dc00388390bce20dc2ee85d50bc6010472886a9044e0c5c17c80bd0d9219d44c88677073e47f402b8997233602dc2358e2500ba01ac8bc835f02ae37e4a119142817b178c2f380070bba17547288227106e20cc415869b0f96150c05e85ac862f02bc74680410bc6179c00385dd0baa394411380370646011419086cd07520edc18b87cd0b2e3504b87882a862f00340578e8d0082178c2f380070bba1754728822706460c840fb8839106e396c36486750cee1192113c0070aea15ec2be8e5b062e3892020c00d006e0c8c0578045064207dc0038839106e0ea42ee8835076e178c33f82270d36) (q (ReplayFast.packedGroup 6 0x2b342fa83272d7e0f7416d8ad7157209fc49d45f583aa17d45688523208d27b60fb836710522b4a2fac5f51455274e30a89cf87a653ea414c82913a6273c7e849d38686274c8124829a09e274c7ec477587a61c3c29182a68bbf0e3c3da44b7883e109425b8775106619b432f887f0e6a177c4ff95cb10522a2455045df8cda197c4198735102e27b441984110bbe3a524f6c411154d12de3ba83a903f607d44f6838b096d27b63ba89ff146a20cc55089ed0cda197c43f873515132a7c3878e94946b0e24ae549ff83ee07d47488e490496397a4f6c38b1051226e42a876d0c7520a60fb81f515191dd63ba842303f200840fd83bf001203ce00c8027029a03ca3bac1f903f6108c1df842503ea07dc8b4964b1421154609182da84933fbc787824920490c1e7db8fbd060e3e8a20dc1f903f60f64b4d968d077d0d860fb8021005607ec0d3952f035507561b089ed0aa2106c0ea836d082e24a446890d1298a226c51f455190e6299a20dc1d506c228c40fb8019004207d420d838f084228440559169146a44021b8c36f082d07560ea8019005605da0eaca2506c220a40ee89ff03aa07dc010802b03f60fe42a8877483ab07d451581d506e20f647f781ff142920a6439882914cd293e1b78a0ba8aa567a4ffc7b5142120a6512836110e621f451889ed14be20a451f886714de23c6b49885b9252210e46890d1113520a6336865f0032009c26c870d01b203d43998f571e760c2442148058e0629ca3dac1f7003200840fa95372b951dd60fb81fb1b791a5601b908a8ce30fa41f58a8887db07dc0fd840103421fc41b54369870e1bbc415436183b6077c439886710fa07dc5128a671462282c5378a5f07d2186cae693ab24661cfc00d8a1c860b282c0ed89ec857f1bacae542bd8f7254720eac2bf005600642f4817706c207d41828a3107ca075488088331c263934533830b053b17fc6f141d5860a28c41f283cd05ce0afc01580190bd205dc1b48a6f10620a742028a1d07da06040ea959d124e243448e8345057a3de21f6ca1d03ea19c41108a1107da202ca6443ed90620f3417381f50d2a3ee41f6900702de27441858a4721c242443dc8a668d2b1f5c1a18a4f1f2a05bcad68a468ce307dc0fa8fa91fc605bc1858a47206e200c40c90392c1a1f5c527429d94620f341738021005606945059401053a249c4948a4f218a234476995a10f9a291c2db853503ca190c2cd436988120ce643381e4860b0afc20f802b003217a40bb83610cbe19c488085e3106617542ee839f14ce20a401b85c1226a21fc7bb8a3f14be1c3475542bf805600642f4817706c200841b481a50bea0ff48808695144a0e7c182833910060afa34ac02b003205dc51281f71c160ce47108803073d17d6512836f14610da62f48369144a00ac00c817703ee07d41b88a110bea3e4c7c88339060e3e6434a8f968beb0dc450881f703ea0cdc19d8f9b1f5a0c1c34a8faa860b07dc0fc81fb03ea0dbc1828a311c8a0ff41df43698bd207dc0fa85f5066e0cec5128309060a0da47f545f58bd207dc0fa85f51f7e0c1451245f583ea17d41b88309060a28447e58f330d2b2014ae545f58bd228921b0c019005617a40bb85f5144a00ac01081b106c206940fb81f50d2a39847258e2d1c220d0c1858eb110063ab234ac1f703ea1a541828e23066e390a34ace09066e380a2faca2b06c30ebc0d881f7004200ac0fd83608bd3006401581fb03ea0c9c19287c102f1177e564870f15890d861b08551ac0e0d8a26fca5f0e1e299a1dbc20704e10c463aa885a85df08bc8b8429580fa021488240b5836606d40178b0f27d501461fd83d7050e0a5402883b50bbe17a44be832509be2afc478805112fa0edc1fd944f050e0f5c1da87a70aa20a541948325040a205c26f94af157e07d44ea88031d3e36c4a99812d0eca0ed40d883d7016a31646578cd525be236c767887519c104b62ef85e50b2e192445a40b59006177c2f281b1016a313c3eb8c531032165a05ac73f0bbe17948c682cd030216840968aad016a32b2096ccd3016b1ed43694051876e0fec14383d7220243a4096805107f60f5c14a812d055a0cac14393a70d2a02d401e8135029248ba01ec2e1007a0b6a05ac875025a0fec1db90e907ae440414380b500a34304108805105dd02d609683fb050e0f5c9d383b722020a54a2782ad06561a5418880ef01d203c427a87210f6615442d694af157e00f42fa86b92912130c24280230cea02d44ff86490d050c4614a812d055a0cac34a831107f60edc8748287289e1ccc33086f728161544a81881724f50c4609680cb07f60a1c1eb93a7076e4404a278879110649bc21c890f23ba15440a480f12a8a51145bd87970e06210a096c3b721d60fec874828707ae43d4157820f06221ef409695428cbb4f2c4c0431187ae0a1c15783fb076e408c34c93a722021b4c8ee807f0cb90a5614383b707ae0fec14a943712fa0efa14ac3b707f60a1c1eb877521820c441df81b1157a03bc14a4abf8102021c16d4abd87f60a1c3ba90c107ae0edc18883bf040a5a6c4ea834d05b64ac432949ff957a31423bac04f076e0feca2782870aa20f5c38186f704024e9c3ba84f50d2e0d345674775876e1c0c10090eb055a0fec14389ff0cae1cbc346834d05b61dd455f94d1256213140c98ba50d07) (ReplayFast.packedGroup 6 0x27ec57083f707ea29e42fa8aba95bf07e40fa92a9096d2b6656f871715b12ac65848ab10e2e2bca6a0c8a32d250c1643983049a7f0dd47a54d3d8e1a093a69bc80b139534ce55580e115b1344e38b8d0b8bf629ca684c61519d1341e206963894df0fd42f88a6e94570dcc5154d05a19222aa681c92719e71cfc9b74ceb8ea6520a674c52927ad338e1ed8f0c99c30604a984cd58be229ca669d0c9218a55fc9bc8ed28b6714d42d9859a998710145714cbf83ee07d412446db8a6a16dc91e8f8d0b31145e7e182dd80aa15ba0f3c6db0eae010c31282dd03ce14d42db82df0a2e4ac465e93648a2f0b7c2db87f107fe48f4170932519060e941dc83bb0a2d010e29a85b70c4a11d40214517851e56bc1bd87610dc620aa16ec5170eae07dc16e82df07f61c7609381e08db71b6c40786eb261a1bac36d85b70eae1f8cae581e70a6a4c3c9fa86a283cf21f443f81270a2e079a36dc6eb0a2e1d5c2db8625247a21c436d8839136e1c7426a828f0e06259c1008cbf105645cc43f939d07c2144c11782d32c0a0efa65fc38f03c11b6e28b86250b6e48f429a859708ee32fc3ab802b00321b6c0d24cbf8a6a18942db859708ea1bac28b876110560e3c43e81e48a2f1d5c29a85b7080a3a6c09a8fc9296e067c0cc8cc301e6559c17093e3005e08cc1d9828f0ec2145c3ca80b708aa4c3c2b445178ec216dc31289a90fc6145c65f80b699873a6cb0085350b6e189465e9566997f11542e94cbda5625b6a425c60b109512a63678091095132c610787bc995f04bc094802f0eb6344a656c279009609ca1aac35b06aa0efa654c0670172404a653c2f91ba131ce0438c72994b013425c901c9947250c88e4ca18fca0bcc1b24c9f8a6e422a18cc3192431327615482a306ad004e00b80130355326e0a9833b032132661e990e51081323e0d9832112f9315e1f586132bbd2ade1598a639f8a13ea2eec51d2d59104604d883907fe44dc14382db106e089c34683a914c610440a6945888230ffc9f583a9106e298c89b828705b6026c2588703156e322c72e84110bb9215e3ad8e9a8bbb032c2ee8c99073e1f0c0eb8ded18ad10461d483ff106e298c065809b226e0a1c16d84b10e0620d49f58ab7046e323c39f8c8b1cba104464c83c3073e05943e183650f9a215c6f68ce090af0fa430d885713c623440db4c999bda328a208c8350822329465182cd1935323e1ff83a305e20bcc1908a6299170ffc14382db046e20cc1ef8c8b064206ccad94c8b87be20cc1ff828712fa45dc5314ab787b62ada644c3c723050d1e1e183468db70ffc36d46d787021b5a2c2c5a50b090a9600382a4990f06c4a5a449d892a1272641c3ab28112dae48c8b6a98e7001c7f647f98ef2587215ec6090579101e31487f88623101c188476b87f21daa3e1c04f1ea1159e30587c2875b0eb42b349a383ee268a1e5c721265d0c061e58300837f0f440df4c6f87aa56fa111c1ef044531664188e8298a70ee49b3434786de0d1a628c4012b89313e1e690e68db70b7436d4ba5a6be534a36bc3ff0dad1a8e31286a296f74d84b234b6b8d8a5af23f0c6a10fc125e61e1897896830f0c9f8474d88061d3259fc68d1b352cd61e9945a8abf0e042af468f8d1a1a3a2b3c3bb0acd2bf64a18653036a06cc23b893f005e11448cc4af985e61e5257ac5250a52330a577c5350b6a29aa576c6252ae52ba675b863895cf03bca454ae3906657d2527c3c7149d2a365469400917b19b432f81f903ea0abc45e969a95b70e340ea4ad78bfa103a20dc41b096d04f61e383e90c2a3aec20a813d21992b562f996d295a70f1c0b793a895a30f1c9d44acf878627c2566c1af121d2b261e687e6958b16e493049cb88da272a560c3eb07ce2b02537c52927f1299e1e385fd03751dce3b993aa8cab1e7c3cd865494bf07ec0fa83db0649291e1ea8373082528562d38e868bd3299c51295d1148d0c160ea8a6f0bd20f6c53385ff142a21f452f8ac925320fa41824a6f94ce219c0ea838110fa29ba51bc797146d29be1b685ff145629bc1f28ac507b62b22565d0e512ed2b2650a8f6714bd0bbe1bf82ee958b0fac1e381fb03ea17fc54f933514752afe45181c4801f10340074a8d924e43248628a8c957b0dbc55cc3c9263220fa556c8271046572a553c8171036572a550c5231e052a7ea8a8412951b34d4ab493aa94af20b44934a3f8be218e251bc1651f110b0e161902881e712dc0798a308beb07dc0fc84050aa10d8629a85b725cd03ce1b0838d03aa12dc0f28a1501e60d8442e838d03aa0e1c1b688710be9287630988548beb295c1e295dd190a104c49390c5143a297c3768a6e81e70d841c68a370362075425b83e10bea22140d884b706c20e341f081d514ae0db40fb81f903f607d4375827501e602a401b83bf07c6299c1e284131252434432f801924a24e643818a3f25e613ec30392a2951320c413f87431d0528de1b084b7071a07540f54a358e0649424f6c4430ba6462249dcab50a8109be260826f097d1ed62f892f08beb20d4204910086c3572c377881710161bacb2581f7004200ac3da814b0bea0d840d28a2b03b6297cb0b8a570a4628da1b0c7b52b96202c37586ef102e592c0a585f506c212dc0fb81fb03ea0d8c1f696bf03aa07922fac4b703ee07e40fd81f506ce20a44f68acb1552))) (q (q (ReplayFast.packedGroup 6 0x14f43be9611072211341904a9f87d60f2451d8a37153d2ace3cb88410e064b42423ca3303ba27fc506405d908a211c398856f00ba1552274c427085652042fe84e8805f110c9ab802f0e5a4cc433849ff90e627fa558ca2501fe2ab60e4835311be1f344f494bb08da2aae94d950095531c345394aa78fd2449a552c54d21c1297e4378a7094af186c417842d0856220c0ef8a6113de17fcacd894f11562902518c61b146128ae3868ac28d3b1c3434e49ff93fe294453488811466219c53885c3145528c6417842d085635042e64a2b8c36586c07f8a2588da29fa4ffca690bfe27fa507c86714e127fe4178619085a10ac2e688a31102238c51949f594ae5a4a4f0c86114e127563149364935f0f5c8e249918c56525a49fc30b03ad02561f5883104fe0f1404a48e79b4236acae88d5091cb0bac6f848bd8ec2226e8918ac8897b17ec25e4857a8de1f040fb8dfc8ff710ac216891e8fe70f5415347e18c0e5124870816513b653ac98347db8c0e1ee42e985692a2614dc38fc71f00551e8e040914a8f070e6c14b89f68ec317bc25e475b802648823a6cfc50f82479239dc9af10a91c9e4978959124e43141f586130be2226c66a46d782460b7a369c70d1a151aee30f92e28d6b14a446146a38f0a1f6a101c8e70405006600c8cae8d43006464546858032323a33fc01910ad19d600c8afc801b0064006455580321552338c01911c919b600c8a0e8ccf00643f9465f80322b92322c01913a917d600c89e08bbf006449f455f803219122acc0190e4d140600c87fa89ff00643f044df80321e0a25bc0190ec1119600c8d24887300643ad441d80321d3220dc01918a1102e00c86d687db006436943b180321aea1d4c0190d690e6600c86a287230064350432380321a12099c01902650c8600c867e8617006433a43058032157a15fc0190ab107ee00c850083f3006427f41f7803211920fac0190871075600c83b082ef00643d140f380320e6205ec019064502de00c832080db00644c8402f803202f2015c019016d009e00c802e804301b49324019857e03cc12281f503ee00640108027015620949b64027857e20940158027057e0e040ea402b857e107440d8a2b004e0e0407981f503ee4db400c802b029628940bb81e50bbe0fb4185800283a71c0ca314027857e03cc12281f7003200840fa8825004e02ac9b64027857e1074079824503a621f44078825104e07dc00c8021005607d49b680b10296009c1d081e508360a42013c0f303ea0afc122841d104a07dc9b68021252e074c00c80b110ca04e433881f910e2206c41383910cda197c01581fb065a05940bc802713da1cea013c1f9057e1074079824503a621c46488021003207d441281f726da02c443e83a928762ac49d4802683f303cc12282bf083a20941c881f703f200840fa83db2c1e0aba0e9c0f3057e091420e8825072207dc00c81f9004207d49b680ab03a60f6c0a682ae83a7074c15f80f3104a12dc2fa81f7154a2acc5548a5f044240c43b7902883a703cc122801903ea0afc20e84b7101e206c1c8866d0cbe00ac0fd82930cce0c141d0832d08164d2c26f81d302f255f4946873689bf00840798245003207d415f882503ee4db4055841d1179102e15f841d05260c1441284b70bea19b432f840b10ba1cd426f83a981e607dc0fa90791ff6092c8174305857e10744fa8305075127d600c802101e609140fa82bf083a20940fb936d015612dc4ff880f072206c49a5910107ba22f60ed88848ccf006401080f3048a07d415f882503ee2aac9b645f580320084079824503ea07dc9b6801b015512de15f80f3048a20940fb8019004207d49b680ab075212dc2fa82bf083a0c1618281e4896f00840798245003202c405582bf083a203c413866d0cce00ac3b3886703ca052c6eb841b939606aa1d4c2bf083a28c215fcaa701e609140fb8019004207ec4fa8363057e0ea425b841b10fe21d41ec8c6b117a02aa4fac1f701e607d401188172d7e075415f841f075210040f242bf83ee03cc0fa8023102e208c55382450032008465f90491fde409482780b1097612d4826847d20860afc4fa807124a64962555c14b01552a9e0fb80f303ea202c0114a5f81e607dc8cf441d81e6107441289fe945703cc0fb81f51ffe40cc125907c883b107420d4a11824a07aa2f4d0651fea092c81445df81e607dc0fa8f9d1f4e092c7d943a981e628ac51842bf81e607dc0fa8ff3204e091c82240278cda197c00c80270e7603ec6998aab15b23d4a079ca5f142203cc336865f03ee00640fc8021005607ec0fa85df1576079456090f505660abc0bb83a107be0ea41398271057e1bbc0a58733154e202c44285e92b46375c95184f12a3a06aa1d4ca1101e62b042ef81f500320acc32f81f7104a09d405483a90e56116c2f4ca1103f203cc56090f503ea0abc1ef8019005605dc5568aa70ade17a21d4c5df03ea28440fb8abb005607e40798ac121ea0abc1ef882504ea052c1c383a90566297c0f281b10cda197c0108733110a375c0d589430bd12b062ef8a1103ee07d40a68271104a09d255dca1103ee07d456f838f029a09c22efca5f1422177c0f54a7987865aca52fca1101e607e401581fb03aa2b6c9118a5f21ea1f04a164a098fd24d2a4fdc3f521ad19c64fd83eb0ce22b042fa8a0893f7) (ReplayFast.packedGroup 6 0x1f1c1ee897b0642155252cc3eb217e48ca0aec15d14b1074e2f8807903a65b12393c727122929861f3918494bf05742428c8314b3020c0d547298e5218b441981b121f6182c17e84cf2ce6463c34d856101e20e4427f92a308de4b92528c38b00a129260fa82e094830f54b594a398dd2452a519c5a3145b1f84a0f4a2780ce287e085888791a2434402e83d50bfe47640de92c502a600ec4434a1787ee20c486490c52a8e247228bc3d705d63b3c2864215842a4d2428b4a0d80ba0f3420a892911a217fc9788a731bf6476437a80b92b7619524f0c7272d2524867398fe48ff717f41fb8ad71d6a5a722e6c3a12681143646d89e31da655fc3e68181085d139e1e4888c87270e4c9a5442d942219ba02eca7100ba2174534442b919e25fc4e88dfb295a18ea02ec42b00ba28b452c8865146629842738915148255c450f442b906a01740d88a590be610b421589270a1a173442e8a69105e253c3088a5110ca29844a184e7148117365168a328a1b28b45198a4914b217cc02e892f12b2143442e8a69125243441ea88410e0643843cb88d123b221943f4934b2b4215345138a610c7a51bc27389770a4619b45208a1714721b94108929e8a1b29645558e8714a10e4e2858dd680bb0174506417f8b6a1f8202eca590be601740bf850d14bd05fe52c86150be610b4215839313c220bc1ea85cd12421fec46b89db130243840bf8ae1145a2b72507c6910cd914364178a6887270e4c41789e0872710ac2168a590be6185449089db0a1a0e4c3cb90e113c30174534450d94b2185402e8165141e29a21c9c05d13c2168c2b7842b085a29642f986151242276c02e850d0e062b0c1c98af708864b2457585350b4e2c121c9c42b085a29642f986151242276c3818ac30ff626041c9805d1fca2194586450d94b217cc30a842b085a173446b81bd0196168c2b796cb0ff6260431d892113b60e4c02e917515f62b0c57b85191fca2bac586862b0ea61e04256850c95f729642f98615085610b42e688d7037a1fec4c0863b09c62902570c42b085a29642f986150b9a228cb2f439380ba296430a83930be610b42158b11105e0f5450785cd12421fec52f816511ae276c4c085a3037a4384420863b019652b43cb817f0e062bec9b98afe94e30e4c5384a2d87262b8202ec1c1072601740f2886314e1176e2d185da872734941c988751a6627861ea8a68872710b42158a5927ca278c30983930be620c44c985a314922aac2d487db14710e4e6928c9911ae29642f9842d085620c4309899307260fdc1fa83f1141a287c51683851a66292455595a103421fc44f04d3394b217cc64c88d7037a032c0dd81651a4a184c216842b27ca260431d88311326168c49089db10ea29a48708841295a1e5c3819373148134965198a59085a10ac9f28929197f0f1c9c94caf8f82370264cca590be610b421588310c261732648c7ed0fc600aa647c0cb2a55322e29a9602941f10b42158a0e98d7113c228866d14ae4a32628c3e729092c26110902895fb249c579d0c50fb52b9631480f303ad2b7e29a8ab5099e44d4006918895572b7c52445db8bb649c23edc46d10aa214c39f87cd1555159e22185670fb611bc73f4ae190d229c256fc5a514a12b6e3878c98953f1c0c66a4a85abee12fc222839094fb4b2c2d04a7b88121ff4a584a5980ba2962273c51d09cd297e216842b0c2a264a08ec73f024e3db208bc11d022e009a52bd08b0a720c8251bc07b2d9a167a4ffc07b200923961c088e480bb27fc02e8a32946313440154a0fa3b217fc7b749ff94be077443d8a6914ae28324fad0d111a2476451b90e08b6718742d948ab83824b1a416c82d115527be421947489d300dc213c9430cea0484587405d941e01740ed8a0d09d2290441688ab084d278690a8a26918f00dc2c4405d90fa017232cc57f1da5017602e84e914822834433887314e227d4534442790e629a202ec4e9148210b4215805d14a2219c4398a7114d220c430b88ab0bfe253a02ec05d006e19640e584cf0362180c30f805d006e17ac29e86590642211c53089ef118e16ec35d805d084e167473891d2918f133c0d886030c3e017401b85eb0a7a1964190853b08ea142c21391d31d1e1c0c01586fb1c520f2c50b8deb14d1109e213805320a6149c51c46598362250c26786030c3e17ac42391df1eaa11d42c88dd70ece196437b91d32d4613da423c4cf0c0606c430f8e9b026a477c7aa87632dca164401b85ea8d3b17fc54f44e989d221f4530451b809a231a273c4270856139a274c4e90382136428d44e9941a13a40ed89ee8a37146c520869d14d2186c4f0469d8d3a2184534469d8d3a20c4538469d8bfa0f1c1f4842d0856248449784148a37017428d85ff0d3a1c344338a3115f51a761f48a728a37109c2158a7b14fa146c34e405d93fe28340ed805c89cf0f242fd84e680bb2b7c4ff805d10e62a1202ec9ef0b862b84302886110ee2b9402e8a61108e2b6c2748afa95cb18144238ae5078e29c452483eb0bf210544508929142e234439892c103792b9653084e914812b8656f8a6880bb110c02e44e98a4213a202ed13300ba4b5a56fc9ef141e211c4788adb908e0faca428a4095b30baca5944e78e1a139c9624ac190b6105a3f0c4430fc21e5c96885d30e061f7c8c44abb88da5ba4a0794ab0a76)) (q (ReplayFast.packedGroup 6 0x2e122f3c5e72a0200da694c5f10bde34a22ccc5a1101a1662718c53b2bd651ac015479199221e44a354d87815a01dc6c34e2fabfe20aa716c66b176136f641188170dc238b4a358dbc9c5b57ac2cb859b08ee451235fd12f1046202c35f96150b3938ae25284991e4111363a7839109fe11345bd4e2787aa389a714c51d0cd5389e4f192c313d138863dd8e211be5389625f804d098d388e1948e21ab1203f2582c38d1609386e97e8aba96f7115c34d8b7a9b971f246e54c6d87d60f946364e198ebe19b45bc93769c2f168c3ed46e584221efc372942a9b9f14d42db93f28fdb16dcb0685b70fda373a6d1c45101e213ea6a9cd532b42368a2c5d47b05650e4e2c5839299870a1c6614a858b7a2a1270acc8b229d2afe4c0898911462afa225c5b708da1ba455d844b097d2a16312846d0dd22a149034ab781e2572455b4abb88da189455d80f302565b025b7d0c9218a2da669a947f27552d7e5af8b772ba22df25accb6916b257445b74e1386421ffa708c1b32a7d382e6e3859b27a214ec5bc47ff8ffe03a40134e098dbe12fa14cc299164d381e1e18a609c0b40fc19b908e9c070a2c15a4a0f88da5404a438a0f098d229630a88a49c0314a428f8c2a808326740204dff8346066c0134df992320daa59bc3eb12fe517c4c44ad987022b62599cb3723762cca6a0cd4113d5371e2e8919286d70bac1b54b798e5e1c8401547ff9b8e009a3fbc5f10bda2de2115c7ff0fee08aa4eac5b713a937de22391329beb1eec87d4de189f2378427e435190320d426f8c803101e0ca224ec00729e112469e7849d0922424a6f4c19f01e60c5c0644de7980a0dbc5f94de3a37630e26eec3210a7a4b2cb7446df8dbe1b940154dd988ea1fb42ce493f880a24fa6e9c53b0b3537463c6882a9b9f14d425b8c911b97113c82b4dc9833e072c0798dc7862e394a6d5d2391b5536f66d8802a9b731784a804db18a761e526d5d6e90b42168c3e68b068dc71894b7492090b2d13fe0fb84ff0dc65b526d0c5bd0fb5366e1b78ab98f422ae26c3c07b0b39351618b83be9a5716a4a7649f7805e21d4084484f8f9a213c16f48cb8c263102017c10903d621dc0174605aa324b5a2e3cf5d1eb2153c79c402f805e30f22dfc4430b7e1302017c1e11b0e133c0f5861f0212181446585c71a8a04d44238d9b0eba00bc7aa45c7981a2ca408481eb1b0e218462083eb13ee2f04a9d89271252431446893d30b8e48cc5eb48cb981a2ca408481eb1b0e218462083eb13ee34ac6a2873f1196249c86288550b8e22845e04d2b9652303408481eb1b0e21844fb8c4107d62f04a9d89271252431446893d31d72171c9198d2a93ef133c30f8605106606c487d87311cf64b5c065856121de3a6c5868c31078e17e44fb4d9b88de1d8c35d402f8b7e00ba6ccca811781361e594810903d630346cc83eb1b0d36664308c4082bb057416d43a9899e463c1d44d95878e27da4adc3cb0055232ea9d8bc085ff23fc1e183e704fe0bfc765401191960042481c3eb073717cc45042a1878a14a42f780db0e220e6c7f285cb09d6256c451890305410e6e1e28981131223fc45182a185420e6ca9d4d9182be54b2150c0db0e220a826c3d485184d2a1e5438ed2957f0f24aca940093cb26044c49595157d12f6a62912309790d2e1a589e49ae30faca424d5b879a06f26acc70328f135263a1827f18b22742586c3eb161926964d2928a98d720d43178c9f18d5351e4bb89ada3fe26b24f7c8fb12a90416abf93ab0f0a1ab40828153112b22544aa49bb8be218ec89093989357234486147138a4a230a084cc3f16522bdc08489ab18821c4c4788c2693572ca43898c27079226ac4dd8b9107d227ba4ddc7132ae2309a4d5cb290e26309c6548bd690d72f047b38c3c8e2726ec5c883e9149a31443698c3d10d6310430d83e90da617ec1e48a7325e210543898707124e43149c793ab0d5a1e144d549bb938e2f046288bd72b3652dc61e49ab8e9226ac4a847a98d021ea44dd89529a8b04d48ef4d33906e45da697c20521813416802801f0a811c6638c89a5934a2542654c85b1229017602e8ca88cab017432a48b780ba22da111c05d0445223e02e888e80230174008489980ba22624a8c05d12a1255602e895492a701744a9489580ba2252445c05d11151f6602e87d895bb0a2421c410995ee2ca46068109110630f456e81dd17220b346994adda5322f02084cc0d15ee2ca45eb8add1a5e07745c8810910da31046828d349a5f2ca45eb8c271a5e531446790c910da4e346204add96522bdc60681dd17222b74699c86f188134be0ee8b909a4b4c140d34c998aa6422a641d1d326fa455a588c7b10f7e0e4241ec72b28750c06868882f060220f2586c3e71a5d2bde57b81ea960b1bac8b94af79876078c5948c3f15ee2c144368c3d253250745e04b0595ee30fc5948c410c2621fc61e85290be24a6431d865d17812bde4348af695ff23448688dfb28a22b0a57bcaf7187d2bee2d187e095ef17c45948bd7188221fc3458c3c95670f3ca7d498d8b821f82384c05d0be20fa4b498a7325e2249c3408709218a5b0c9d587850d5a2632500cab3107d04f609e8a0093bf277c4c04aeb85d63b3a28bc37d0a2d2b8617982a495bb2f5c5858c3c955710bcb77876a94e3481438880e123e60e6ca23958c94d3) (ReplayFast.packedGroup 6 0x2eb22b1d639003a209c3188457047e04c410d86291046206440685bd10fe21a42b18321015a14f44eb802904f21664104850b0d96256a2b1c3d901e2572410380f50e4236c4a6686cb25c91246a2a8c4888af086c267963907fa18a400e95d703ad086e00e85bd2c7221fc5b388750b6e18c43068629036200dc4118827101a21a41ec8491026208fc53e85e10a7a161ca7f832123de094422b856301662dac10d45638bea03d414594cc892358e443a801d0b6e18c430685bd10fe2d9c1fe8629036200dc411882710d2075c2b1858d09aa135c28894cd15ca47bc22b80f50166086e8168491043503d61038272803b18c400e81e28063001c014401d806204d4b1c803107f618a433783d9050e06c45288e37003a11b48938e1f06b100c69179639003a18a407a803107b211b409895f70d1e35a47b180ab055e01341458e088d1f11b426381cb101650c207ac63103c600c407a963907b2007455a846d0c4a21d443f886907fa075c0cf92731ec639448f7851081eb03d400e4661897a312207ac46d1a6e131a018c01d0c6200c411f80a10fe250c2050c6312c7221d407a80a1047e1bbc1c78e4b04e6201c104820507b229ac6ec841f1c6103d61c7823f0dde49ec13c827b00fe082472587f107f20da465080f50f9500c600e86ef2c720e3c43a887f07b218c41aa80310142029c34794c704be451c725882b0cc6195c3308f350ffe52740ab95650f951a3eb1c801d0c6200c405380a106aa1bbc1c78273000e0814104880703c60f6431483fd03ae06643c88317264e20aa17bc3d907fa0a440cc82f71a890d5633781e280631bbc1c7827904f618942368ab5098a4c7c29a936522f2449a00ed639003a00c401b86312cee0a1c1ec8485116a078c50283552a99030e46d90c911a243444bf9166803b00c4059801d2c7221fc3189685018608fc34785290a4a307a11fc1cb03c5030eb4280c30062007401b963910fe2bd431888b503c6072c4a181311bb25c6c11f8fdd1c0a4aac5d040c3806202cc00e963910ea21fc434863116ce5a140f181cb01861a3e34794a913424a92347d02d13f20e664058693259a1672061c5f3018638b45ce43138d2627e200ec0312c7218c40598e4f003908f68f79420843732ec66384bd1989030e6668cdf097a337200ec0310c6258e443f80b310d221d40f1866f295228142128b67003a205c061946f0d1e50841cc40c38276086c3e189f9173e010ca09856e803b18c4b1c887f006202cc434887503c618a409d801d140a22d420f8425006e0f6411e8733077e0c4c41595450b2a2b94061850e862751bc3df831304a20e62399c3b30512597211ec66f295240b40cc86290f862e7c021823d077e0d646e8423d85160c5c02984b70add00c6b1c8631006259dc11e4277850e26f452d8e53040e09dc01342d987f60a1c1ec91190d3209b62ae8732847b12141438e5d071e0fec528803710ea21fc1ec88b503c628141df862906b2066417b878d0cb619a4415826722f6393c16c4031806208f413689c380ea52fc056862901e20134ae487210e5e072c6e3426d847a00c4b1c83d91386205c40586e104da36c40788d869b630acc1578b79076636c24e1c23d006258e431889d510ea270c5024dc79bb232447054a0583c6107ca8b49c3871e0f6403b8a05015a081cae48273055e1cbc8bc89b103c618a4b5c8ddd0a6a38ba11ec0312c7218c411e83cb87b22cfc40586e70dc2270c0158b7905160f2cae482b50a1603a472080f30b39270e29d81e30396270a59fc38f04f201fc0f181cb167e392c3f88dc6847b00c4b1c838f10fe21a4318823d10161b844ea862507b2380c0f1841f29ce075c20396b9076e3722727c13b13ab03c44ea423d806258e41c7863104f6081c11e89d581d21a1e0f1841f15c908f601b868703c6250c11e4031ac7221d443f83d913aa1b9c018826d1c9e584c728d3450565393e4ea8031201e09b437086e7102e58e443f863110ea0e3c01b83d9116a078c20f86290cde075c0cf8a05015a15bc19580470c1a38c415992e10bd53936102942521e9212671b85ea81eb078c0e5960c806318c4b1c8875071e21fc4ea88170dce1b8407a880b16ce09140f18407064200c410382711fea1afc198906b1092411a07ac03707b204ec45a81e3083e0074314866f03ae451c1388205040e45847a88e3101ea15bc061943e93ab58e431889d49c9744bc8f0859c93ab078c214c38f07fa10a429a93f31c9a072c4ea960d010244bca648e4b04f1393631481d7033e377413c82731c97081c0564ddd8c5245e4b5c859688530f641c788750c1a10a40e58b3f00ea02b402382071bb20abca9383b329652cfe0e581b1006e00a41038ddc88530ff4314838f10ea21fc33781d7033e08f40568047040e0acca938b3f085108f61fe862903ae19bc1c7887524f600a413c8209225e45e4717423ba25e4ec49b8823b047a4ba2048cb9f1c96024472694e917c2300c602889d17f539365ea8bcb17be22745ee4e4b97ca308c610889d18312e7e5cf8ba917622ebcb8d889c9c932f542d48bd09c8b4fb43b34e438cd62e52720d1e700fa11dc2ce4699856a1a641574e3d9a662de2701d24d0ece2de47014e3b989631345f98ab3185d38e63098b989c6b2e643098e349c6f178caf583be9c6b2e545cb8b8d1566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b40dd883f0996302c2a393e48d1f17544328a090e7e30246098c1107aa22322eac68f10ba175431881eb024a19bc35f8bde82f30bb407581788d7f184c5e98bcd0be60f1c31d89811312234445184572d3a56741b880cb06da0dcc5e58b9d0f763932347d63910ba1a3c2ea4693ad660f2a347c3c70be6049443896b3078e0f9c568841502ca24bc15e8959187218f42d185a9076e308a1e5c3cb185d1a1e5d98bd32c7e2f32329c3e715a117562ea8bce8c1b17bc30985f59ce618ea2eac85d181230542f7866b10e2304200ac0a30029173e38b8cd48b370f6c096459997ba165e5158bda8b0f0f9ca9d4457a3e62eca1e5ca8f17910e6620480eb01ca0524572438388da049455d949f1c490d662f88a4086ab51bc3df802a862744bc8a3874f0a210b66106839084ef47bc338423b8b7a1ba470d948e8437203c413859c814309cc8048278803b00740508631296e078a00ed6390142294405086312c7200740f18625026a3a6cb008c9704ee1d8c3ae8485084a06c429a83fb050e0f6443a85b7096e0b6407187c30baa15bc1ac89bd00a6261c415401dac720284528855b2c7202841fd8287003a21d43fb8b310c26086c11d86390b465a3c58a846d297a29fc37182d71b7108ee4bf89812bb2434411d421bac72189405083fb050e00741ec86310362115c09a960104ee086c14c817b062611b470789bc86275a3c5b38fba819f189489780cf2dd104b6868812c84570f6417589af28d60c5c0d1822b256d08fea6a8af484772ccc59c40a1ac7221fc05042099bb2380a096d369135503d62f78e28814302843128209008604b42db963910d218c421288b50be603d42368aef047e1e4207ac0a1003a02cc01b80f5205a250c3788b670625082600e80a12c722c5c31282090b7a11b4afb83d90c62109420f81e306aa23e40258047055e0ecc14594b30dbe08ec01143558c62078c10485bd08da1a3c3c8423d8e86333a104c01d2c7221d43fb8869014218c4b4780f5006e02cc3128875084a107c45a8209156e08f46c294f513425a240c985a105322d7c9a18b5923ca5b643678f04847b40b441183992d290826059886906aa08ec312902d047a202c41196950d261bc423a9290825b510436d40f5967a2d0c59d8b450a4619aa067d12f2cdd031e41c8892814358e431880cf041203d406382090b7a0282063c209019e58e431880c701eb0f641fc838301ea04b403f82351eca479c6638b7912fa2b82096c23f255503d63f881cb29660d9c65083b305e201fc11a95ed0be9031e06382092c72109403a80cf015a03d494a804d225e25146ea40f580ea270c056882301e9031eb1c841f006e08241ec83cb00fe44bc6f286bf025a00a466282070f1a161c2e78629018d161e4758598879758e42128209019e18c413c8823079508260678ab50c620d542ad8209225e033cb1c86312a720f6436289d51c05156e4349638841318c41aa8625019e082423a8f54841318c4b1c80cf2d0a0f6420f82090ab6012c43484cf07b227540568e032789156e31282730ab60f6440b880b13aa36c2104c62504f208242adc4750d72539a104c27904e208244058205040e18942c388230b36165c04287ff100e06646de4429847e0d9a17bc46d0ca60bda158d1611e8e0ac2067c631019e078a17bc46d0c4a51f44fc92391c8909465bf851d16e9033eb1c8631071e09440e582f70fe20444a5983b305e258e41ec83fd039621d4314801d28620c8c10388490052208cb06859b163a2cbc59382992d1e14c406742f78c6258e421483d904a2072c43a8629036204c469b832123ae14f41578599000e4b2c236860d015a16dc17b8b3e88530eec1d98251039621d431481b1026234dc190853d276a1664965846d0c1a156c21482f790165832128c3fd10ea21a431481d70cde067c69b868707fa18a40eb819f03320c5c33781b107b2135c9388251249a026c158820505ed34de43a838f07b2081c69b86bf228e00a432b80471ca134de103827101ea011c3738e5099bf3dfc09f8f1699bb168cb624ccd8dee1ae43bc8766998f462c8f382ae998b0e2493d4cbb87f234ca13bc3fb050e0f648ee89d503ae067c13b9542974308dc2424b9f850e18c48a081e2958f20d45634b6b8522066457284d71bd12bd62b98f630655273631389cc956f072cb2b83d911d6536403e89af1eca479c9b54a7d975a2e743768bb09093081ca6f45f596f217d2063c625026e462c063884894d70134024856a940b01dc03d9364876f11b43c84015802a484457289b5076d27e62369104937b0d6471b85968f231894288850f253613543c845f5862e17d213ac2752912451a3c8c6c123991e3629e83171c6d092e7fb902b049641ba399c83716f2026a2b1c4bf0ac6131a2c5ce270fb5161e2f28e308ac70134b794091986a3124ae88bee803b58e4318801d0122383410d8457ac02566210dc3fb050e16f41ec821b295e02b494a82071379086e70688230052081c31481351d361a1c2c696c081230074706821b2c7218a400e8823104e206440685bd0b6e168c43a887f10d218c422b823f0ac602cc04883210a7a275c2cc850b134211d48168b7915ea478c5d640918b1603c42c392e5134211d49558b7928de02422c5c0f10566083c55b45878c521cfc2858b6b0b4240b42c58af51d9a) (q (ReplayFast.packedGroup 6 0xb0e1c1844c84270b0c7be41758f9205d410948b594562f1a2e7cbc5273231222e5c70d0e222f1a275cc230b5230e226dc63121a511e643a801488bb037c02e4455a7a6230c46985cb12ae13ac3888c4a889b47cc6304435a18a432431284792afe3b4c2f08ce0872f03e47a743838bde184c31d898111a20e0c335892118b50e0e8f98c5e85b3076472141c38a3a312a079c3f51705033e28e851f165901f62d18af32c4d00561c1839703860f1c2f98c2d17a601f46178015171a480c2b18f430b46234441f81bb0f2e15340b28c250ade322c9ea9161124e161ca2a8bbc802b0e5c2f981c32c7201f4617861307062f4c1f38c2d002a0f1c31281b101e6049401b866f17f210d429a85b7019e11341b6836f06e62f9c5d3946f0dd609cc16c845c889b104caf189290e7e4c3c2b64435985e184c61284350e2e113422a407d802a18c42e781e4802b0e5c00a8383038630b46158bd304a21c9c617807d03862f4c1c18c2b072e30b43938c2f002a094423684db247222d21cbc871072d159e2e085668b6b16d456f44a98a4e12a224ec0071939064e2128192838713640e14277a49a09da1c9c58d07250c7618e849c923f06c463548e187f226ba45ac5bd154d227e41b8c9e91270fa4636488d803a27da42bc4af146d146e257851a909301d46b447f7850e39723c8cdb518e51e361318ca48eef098c50342ef87fe0bba2b6c3d50ad9197e37b865e8ea70fa454d471787aa4f1a349c3bb18a50ebe1f28a46816b0ebc05a468f87a229d2322c3db0c8910ee24f843a886b30bc60b8c2517ce184c2d488e102de10d21cbc1c30706005442e839689b718c4508439797a630ac1288c2f0b7a184c52c874305ee0e5c224c0ff13f5094660b85231855070e00a82510386136c22488650a3217bc5c58c211846176e339856289b70054128887108910e66aea85628387094400a838309b621c443281b1006e17bc28f85190c4a176c5e88c21184604941f383990c262eec347845d0e7e19cc0e1468f824a19bc5fb8c19089a366c5f244db84a20054224c51d0a32307a128c0150706094403e868f10e216f422486db0d26185455884da8a8b03fcb1844db8c2a17bc6268bdf187220bc1e4891519aa4bc4901892909b6151448f46938db62e0c5cc8b970c26368476d89ea8d1f1b6c2de851d05ee03fc5ca8c4b0c2a2ab2128c5bd0a3a147c11d825110ba1fa434781251395094628e851f05ee049400e8b53169a1a4c12885870c262bf217bd47d05ee1b044e546db87ce0fac1f48c628d270f9c1f58b568d1f00745be8b5307322d32343c3e51801176e00e8b2f16320e6458d40f388da0fac312812528fa143c6d5873f09ae03ccb6280a50b461304029814e83a70f240e945d58ce624a22b1c61513c6236c4c08ed3275655fc69a86390f9a1cfc0c080ff0bb50e0e604801507061464603407d8c4a11b42de95f70fd22a9ca18929b139614f429a9501141e01f43ac8b010dbe158c7128369004e046c055423b88da08ea2a3c3f70a8d173e248963887070e0c00a8bcf182613fc43285bd182a112430983f51816389c6d045a18c4a54d21c1c38321d9151e2368625219243140e481c701fe0604a3e92390e7e536c2d043839812005442e85470a32147c2f78bcf182a2c8460383f5024a51f439f8cdd0705151e00a84ff9812147460844e7a3e62f22224c5350c4a11b437491272bee12fc2248c91072242ea26ac70d2bf511562c38bbc876f054c02e439987ce173a13ac70d19a9005687696390a8e175413a8d29002a2f741e481250cde321431481b117a62f7c5e686132d5a18eca7d89bb0e7e25fc4c48bdb176643144518da106e2179c22e844d17950056092866f0d0e04945ee84911bae1024337839916d62f4c5e68bdb07ca1c34127836d06e600545ce427588aa09d42a385d50be60edc1e4869288ab09d42a385d509220b762f982dd08aa112a248c409024a1b6a22ac3e71ece33543868bbc889730ac5478bc485bb2f1c5478c2c84eb09d42ea85f30a8e0f9c092866f0c5206c41db83c908aa1244b598c2f180a139c02185b7089600dc22e874b0ef612dc16e84d51bce49445058ad722c258f226ac5b70086215c0d78a0501610b7607582dd056511762db80430a6a49c498784d5096e15a4b65845d255e1e02273c1250cde301461c844d1bce2ae45f9444d824a51bc226851128fa11d4347444da8de1d3c22684ff08b216f41c1449186b2312a22ac3e70cd633543868c2e876f5b4c6264275824a10241cc8b6b0be6151c1f3866f04ea0f2422a8bf910ca1fa45048c2b0e7e24549788ad1125a24bc3cb889f12b21ddc31e86cd0b46153441583b7184a0db416e8a0a88ab151c13a812508120e645b5866f0baa21943f48a090e7e1d643af84e71802124429a85b7096e449c16e8455149e2fba22ac5b728de4fa422a866c85bb458416e44918c62024410784910c7a168c1db90d2892312444c04275824a10241cc8b6b1bae067c2a383e70cde17541e388651412312439f8415125a24bc44f89590eee18f436685a3076e30843678baf040e028c13a45478a8e2f3a371c9bb27321c5c2e593468db71d4c77f89908a8f151cb1c46bf9812304c4dd8bb88d1f2dec27f45478d1e04942ea8d75182a304c30983f5230218ec39f898107aa23448689271261e) (ReplayFast.packedGroup 6 0x302429a85b727e62e34aec95e5297a2e9c4938237038a1a141ba830517cd13fe291863c88f317c47b3445590fe081c6158869185e184c22a887f040e21a4617801503b22e34093847904a216f45124479840e00540ec8b8d0be621fc6158869185e184c4668bbd27ae21d46164455803a2c9435a8bbc88572ef44618b2485b310140919517033e06643378287016e2dac1ef913b2a99081e103801505b210ac28c851f019e3f24591442b840e005445a847905b210ac27f80db0bde115423c82d9085613fc30988c289ff2cb42e78b3088f310ac16c801d16322f145e486130ec22604868801d0c6207ac43a85e888570b64b3a438388562c7a16cc207002a1014091866f2a2e07640cc819f08f2146428e856b0bea0e0c27f8c1f0dc6312c34382d9119e184c67945f5802a081c091866f080a545c0cc819f08f2146428e856b03b217bc24893c31f9217d4322827d180e2fdc1e291f301c220c41f588cf081e431448e83352d8515ae0918405296e307c14380b710da550a23cc207002a10140919517033e06640c081d90cde17bc23c856b278217bc30689571ce618ec3098a711895255e5db8bc9078e0f946af88310c264cdc39f863b05c226044c4827d1146229c19a81c48c1b30545dc85cf182115ae9c5913712ae1cfc60a8d5f17e911e61038015080a048ca8b866f092252dc3ab84791f921444987815927c6163457280a3029e013c029856b130e418c30684ea930f17d46958bbe92af0a1c89b80b72a860b6c39f90f5043e5ab45f98b4118091b4e1f286d2916b1d9409a8f0090db02a40a74207840e43b23f3d1f31701139e4318b96840f21a42738b990c26081c00e8b151702147c461420790ea081a2e7c6131241081e2738207172a14745cb870d0b9d1afe02184b68b9f2e5c5cc86130fe5081e43c801509ce081c5cc8613172e17bc31d89bb13024f2c5c042078a32081c5c544e7a45e139c43687e7070622d442e85ef0c2a18ec4c488a31302434435f85cf14a613545e348b5916a139a3f3c3830c2a22d443187e68707005428c851d0706307a3f3c5ef0c76260486887e6916b4e2c00a486da082139a371d1f31789139e27390ec8a8f3124afd8c1089cf5c5491786150a8e312c7f2898111a2139c30a8547002a294443a8e3a8a8f1854371897f10da146428e8547183d21b6371897f002a2604868887507f6576414386150fcf173c2f4c5e911691b8e30a85ef002a18ec7f286390a32168c60f81271449191628c8207184517d61038bba84bf097c0a745e98bde17d22edc7512aad16861f5953a8b330ffc8e245978ae655d223cc127275d11361c3822f0152570221ac3810c8910ae1f2953a87071d9416cc12728f90b0e09386a0840f049c3ab947c83470f542f7842a83370df4028407d8bd25c6a00ac19b17a617cc0d1801d033600545928bbd00fa30ac3458c2f2532081a03ec19b03460074592801510da30bc1fa8bbd0c264f4c9ee88c300fa233a115caf3119d068e0cd8bd3034600540cd8869185d081e4318c2c834717cc00a81d903362e340d1819b18561bb433589e904a2237c4ac822a8337081c161819b0a3e11e41c1422b8c2a0fcc0e481c70c7203fc11542c38336147c16c82078336147421a8bdb086a0054161801508f2066c21a81d91706081c5ee44358336147428c8479002a068c43484351b2636b42de81d905ee31f407f861507e6072433988da886b068c0cd851d08f2005462481d907ea184c28e8519040e31c433989e31b41081e2f785da833711e410384350336036c5ee85ef0dc5066e21a8207033611e45258b54886b081c0cd801d17650e0e5258b2e85b3007458c42078336007423c801510d2081c16c8bc9276e313216cc479033600544348207003a1d844c088d12cd61f9a103cb31003a17bc309863b130223448f98b188337066c16c82070029066e00a886905b2068c0cd847903b216f42f783831c7218ea1c1c97f13024314868844d0c260fd43ed433f88da10d216cc2d90bde185431d898121a2068c23c859885b317bc30a863b12fe43240cd83f3114a071c07f81810b7a55b2115c18104550b0e4368bde8457168cab6419b802a066c103801508f2066c43f8bdd0bde185431d898121a2165a103c1d91705066e00a886908f217bc0cd887f04560b64103422b8bde185431d898121a208ac6258a2b189908ae30a863b12fe168c3358c8b09b5066e00a84790c7a26040d1819b0456434443481d9089908ae00a822b0716066c0d1863d08f217bc335898107ae076463d812d070508ae0cd81a3002a11e443481d91c69066e0d1819b002a21a423c822b07160f5c31e898112ae0f5c2f7866b0c7a260486885cf025a3122115c6151c7617bc1f988a52cda19ac67f8987067e3002103c1d91731068e43f80148337005423c81d910fe18f44c088d110d200dc1038e350fe20e141fc92b70336068c17583d703b221a416194690d0a02dc728820f0455081e00a83f90fe20e142f7966d03020d9417292ab085e0fcc45280ff0c7a185423c887f130223444348987040e0d846a9420786ca0bc41d983a30c7a26048689399040e346c5598cf0840f16844d08087016e4e5c1578207004d261e31e897f106219acb6282c1123a0f5462447258e4a4dda4abcc4d21a24e64469c12d1791113663f8a2b18f9))) (q (ReplayFast.packedGroup 6 0x4161f781050f063022082c83107d60f2422e8c29147a2c942ff9299177a5a4cb3f8a73124e24a43cb870b0e0a431448288d1037606f40b280cd020a2e340d8841d17a65804613861726a621543568785060a25445f382852c11107620087432972214461387cd034219bc7c480ff184a0b24ae8821f06d62f9a082c3c90bfe5a4c49488d1037a033406a81bb124e431486483eb14e61c14385967f0c362a1c08290ce87df0fbc6078c091456292c4e88bb9083a076c5c4441da18a45449d68bce87df0fac22e8c290bfe3d9c5de83ef03b62e321f7c3c90c3629645e99151124e238a048c3af1856304462183eb0122521459640918122076c5ca40919892292c5e28c1107d6024461e841d07de2fba20ec3eb14ba573476993ab0fa65a4c49390c92afe34d40c38a0c812331245258bc518220fac04883ef87b60f2418894748123312404889f511b61fc4abf81810b650ebe1d783ef185230ac6168c09185e2fe42ff83eb07923d9c5de81db164a5a4cb3f8a73124e24a449687970e064314468894d1d8206ec0de8c2702ca032c20e89f517ce309415b854d0a9e2e9c15984a906e64c7c2dd8c17211211b441284be87df0fbc60a8c0518961b4c62643ef87de13542a38c131ae22cba2a3c45d0f0513566088b2d189230041f58c51138e036454b8bdb178a37b49a8836f050e1c0c6978bee87df0ebc1f781db18890fbe1f784d5075d13762a38ec109b9151e0ed8c3a89ab135426ec1db17fd135626e8a2b13ba228c26a870d1bda032c52581c5122a076c5e194a122262f6226ac4d509bb076c60744d586e2076c5f643ef875e076c62143af875e13741f784d5182a2cc4449948489ab0fdc26a8c13290a2cba26ac4d51802566c58f44d58a8e13543c1d59b1641151e6088b2d01b21fea1f7c4dd07de13742a38c3f0d3b1a7462645478bf6151c6008c0517ea1c341fb8a728a8f151c6208c4b25be2364515469d9ad6300a2a3cd6b181a135461e44dd972a2e245cc8b9708bb1c341f58d0a87df11741f78c01180a2fd4601870d07ee342a1f7c13907de31246268c1314ca186c1e387fb14b2032c07080df17ba2f1c14390f5175e0dcc3a985471ed10fbe1f785fb09ba30545548c4a89bb04e430d84dd0e1a13545178a2b07aa37b44e8962301be4324abf8d350a8f060c02e44dd8c3617ec4178c1118860f2452587fb28c220fc5e280cb0a8e1c0c26e949126a2071451d869d124e2a4c61a445d8f0622142dd845d1802300c5f08a2b2ba227446458bfa88bb189430d813908ba31246098bf1078e0dbc1b88a592bc6249c5ee873f220e049c0ac445d8c36222c45a957f1a6a1c3426a818317c628bc1e68ded2c46117226ac5fb0792518426a48b598222fbc048836f0d39222e46d90d111162f8cae98c10911717ec864892711b6434426a837117dd213e6218c451d8a303a3c1cc15189631344498de71a790ebe6148c2b185a30246178bf9171a17fc1d783d507d6186c6b58bbd14b251846138bd32bf6526c3818797083a2f9c8118dfd01962e9c1b9840e883b57441b7869d1849083e1c082eb0362083c671828b28d21ec420e4709aafa1f1c37d8327054a4532343c613119e234446b90c5130227749d595a70c75191641883f519fe248c3e787d305d1183618e8403851a009a188c38115d504461ed81b108020e04175937f2b120c9ca359469063a075408842bf8c5e0c443aa81230dae0d7c6eb4211881205746eb420f8362338c1c09425040a20d41ed92ef0512100c17581b128d6084410782bf08724d2c6fc8dd68beb0f6c14389f3190d081e175840103622b8c14483db28d6081a2f4c3b3074a0ca2174c2e912a508ee1c6823a82232b7408845cfa5de0e0437d914d284915ae3dd88e488ab10bc3b587f5010647c4aac439b826a297c74d43698b820da219ac22f109e5862128c88b117508ee1028e4d16260caa103c3810f7651a4ac481d508724ada0fbd3a703e900560fb93c1002907de1038455181230bc1f581f7003a2c941cd8bbc83ef081c617823b0be6081c22a8c09078e005410384551812049c0fb83eb0c2615ac5fc8251171a0b645de953b124e460c19a96b684a3081c22a8c090c262cdc74b863b0b462894128456b802a081c22a8c09024e07dc1f586132c021a845c68bbd14a6249c9ec9183066b431470b82508477081c617887103ef081c22a8c0907d6184c51e8015057617cc61683c903ee00745928bbd13e20d6461587090a4a2e3411d8c1683ef081c22a8c09185a17a410385cf184a07dc5de80150ad62fe422a8c09185a0f242f983eb0c2620c438b8e272c5e0ebc0e296c310aa2e3419a873f2b2210ca2e7c20708aa30242f98c2d0b6e14d40fb8bbd002a15ac5fc83eb0c2658bc86296c310aa1f3439f83af171a18a4b0686d70302087c65e8b41160a2f9a1d7c3eb2c5e0f24a308a170f062b0a0fbc207185a15ac5fc86130b9e309400a8287040e115460487172ba20ebc5f38ba728de32cc697823303ed15ae1038455181230b41e485f307d6184c51e8015057615ac00e8b25177a27c43849601171915ae1038c2d08aa30242b585e993c230aa2b5c207185a15ac5de85cf184a081c22a8c0907d6184c38b953a8b9f079c00a456b802a081c616856b184a57445f38435860a0ef421a456b802a0a1c1ff820708aa) (q (ReplayFast.packedGroup 6 0x1c9c52c83c5178d26f63e09548935f17cc64449ab8fae4d4a4c8c0ef0e56298c573498797fe311c3eb8c3a92af514c9a04953ac4a227c5bc4951899e181c8ba91eb226513462e0844309a246224a2c3e9122a249c49490c90392289c0e344d189a213ecab189ec92674da4b12492d89f645d42278a30862f248c18b407f80fe1442491c9231c560e5a491c493093e128479248e59e5e3a4c2468f26862f5c4c79641a7810a069a0ffcc5d03fe319a04fc0a5013e009a16fc157238505e687a838d1b6e05e491142b58466094609383ed05bd043e09282f680d301a4128810e856710040928845033a065c05b82b3056a053c0258316801f003c04888d981de39ea45ac73f18b1006e3ab801a912704649f148918c4a222e70885de89fb177c27e484f8c4a2da2007c871001d211609282908fab182c3ea4707880a048c0d8862d1d36133c38386668cab102409282910caa06740cb85de8ff71354015400f90ea303c621800f17851f5678487d3824a18b494682771ea91e0e09286268b93048c337862d1d36133c289819d032e3d542ef9005153a44cc223867e89f31004092862d0522133c289819d032e3d542ef827725e507fe0ff8c5481bf114427c40bb899e1722007c00f0122182c419885d01762e4c0d88123080a037c3149517099e1c1e2f585911ea9037e048812301be101430588330ccf18b438340df8cde311c61d83eb0c5a185ca9d8d03251902ee42e800f078e037c5ec8c4717fe2a2405d40df878e103462386671726185c06f47078362133c09282910bd6364491c44fd89f613f422884d3004d195648f91328b93384417fc6251eda3d5413b84770ca906de4689707036e172417f466797b2296462346278c4e182c41984cf251a3d54708882108ee177c27e8e8f0cda199c29d91b1158d1c0631586d3824e55ba32ac5df25e517f613f858713164cf22fdc121004d0bee1f582fa8b672114a9445718bfa3652145c28b0e010a0e1ea882f05ce059c3cd83090f3e229c1a282830445153e1f483ee8a8f0a249cb41f383e207cc48e40f387ee03ca281c74316d9137e3d1851289bb2f343eb8bd689ab0ffc117838703aa579a239c3d5144110d65d7837318050f06375838d073b32cc4a2927a868f081487a8e4d126626c216cc3eb2879034e5258c128177249c2c34091812221f405d887f012102ee6148091181e034c1ce8bff05b221c44328c45188e02eca5b8b9281770f242fd829314aa5184afd949b0e061c1c05d8bed2046032c3fd40bb87920aec1b78371151a249c10f90c9142e0d1c69a80bb0faa224432a42d9985202445e1887105b10e760698c0f185202441ce94b710ca311c1f5920517850e7604880d310ca311c1ff8c0f17260e744388287188a10d41e48bed2bca57645d5892706ea50021cecb930122303c6148bc3073a21c4622439d87d2344a069cc0f185202445ec839d188a07942398bd917fe0f045e18865188e034c5f68bff0bf62f641f3967f2d2629cc3cb89290e0637f43398bab294e2c22069c3c90bf60f9c1b782e706e22af449389290f3e1e843cd90c5121a57f48688c331d821f34afd8c3b0e0e16dcb068a3b081e06040b5816701a6088c1a244738bf6303c4328c4707822f0c2398bed02221e5cb3f4473981e0f045e1847318a22caa239cc0f10ca311c20083e72b9a5744619862d024a10b40eb8c3b033a065c30b80b710aa053c39f930f0a26056426b843914d6012402688190ae10ede07f94f2873b21c4048409586de0b9c04a42d994963112164d5e313c60db409640df885a30ea048c09110ea0edc0f583b71852310c048847301be07920c7c15d15c5037e607885d188e0fac09283c70bfa10544938929218a2344b4e8a6701be034c0c78bd905b21a8426e418f82ca303c1e3885d188e0fac20a892911a2249c4868905218a070452a8743297230ec21682bd17fe30cc62c95a102d20e745f687bb1b6e2eaca50822105920d140338011031d11ce1db8c0f18862f0c5388c2888bb0fac90243b790e602421d7c50309bd0e5e84f90b309363cba082cc0b02de2f8a06dc4730989024606d8c29188a0e5c04880db188a30a4621959b16560ebc62396212b3604121d7c86901210e5e5258bc2820b0b3408240db8122036c1cb83af18562ef438781df1bd62c921d7c091072e036c14280db072e077c3868ded01c303640708b18872f036c0ef8397075e07745c643af964a30ac4378c2f059a2c2c5e9439783be0e5c06d8b2d298a233c86483af03ba2e521d7cb2d10de312c166938d17b50e5e06d81df076e0ebc06d81df072e566c08243af81b6077c1d783b783ba566c58a43af81b60b340ef80db072f21bcacd8b30820b186c38683d5145637b4b1189d113b6037c50d90c9083255fc69a83b723b1036e6168c49020a2f1c0ef8b2f0a42036c1cb410590de313462481df020a30b45978b0b17ba0fec14395d9119e10940288ac917e104160ee8b96812302440828867188904160488105075e310c614884f13ba228c48a8bd926361b4c5ff441d82a622da1f7c5ff1ecd0ebe4338090850b292c5e241058122219c60740918122311c60a8c2f18963134515959b13ba2cc445181db11c62e62048c3af012204146168c13188a0fac1e39485165e48145e3828503b62e5a142c3eb0c3629645ee91512651) (ReplayFast.packedGroup 6 0xb74092862d251a182c41981b1041e155427c83a10ccd0a561f381250c5a4a3439f829505bb2fcc2f996c517d216945f542958c5a04947aa928d0d860f1c0d8895313e501a668380690c1620cc3148125099e3d54708847705fe177c17e40698c520f1c03e8d07027207040d881251eaa2ad49468475006e1cfc4a18069176a03bc0d087d323de13ec022814e834303bc395969115cd01f603e81a1002a0f1c5e98bd70c220a545ef886517b653ec42e8bdc852b2f5c30883c70be60fac14a8bdb0a3a2484a7d8e6717662f7410384dc852b2f5c2f9829504963a1c583898109ba234422b83db10e20c445ee42958f820a544388bdc852b184452581a31766431408881f99d822f320d0c07d1a0e06840fc836b0c5e10240928f55108a11840c0824b17aa2f5c2c291251d0d07e60fc839304960b7420081250c5a1f4c7aa84f9108a4a343618295032e5b943b385df0dfe13ec9cb844708710b76092862d251a1cfc64285f305b90e4e303840d0c621f4c7848884868f168c5ee8bd70fc2169c5e841f983620494316950f03f21cfc107834683f30494a87874b162218b47aa840105d60e0442281cd032e067437485df03f220ac25981ae83f307e4a2181d4868f17cc64282dd04972f542d28bd6841f1d3c267889f072202f42279512834301f46838435068e06844da8409106a18a42f981b10f0604947aa928d156a083c4a18845104211d423b8393080e39241aa946f0bbe19b42b890db0c66053c49e832b06da20941258c8119262b6c64a46338c5204947aa847516f218ca2b8ca0101f90d1e1a3840d0c6210b21a3c629036204949468ab5068d10d603e8d07081a06c43188491024a543c55a842d068f1cfc64285f3006e250c72482ddad8a2f7a110cc2723e62f02107c62f081204947aa8845156a26a2060c3e7135d01f668380c110ba219403e82dd0be6083c4da8571002a083c20483e7068e10d448a8a7304ea249c4978c2717f22e9c482890d12b218441b982210c761db442282c70302528a21ac01507ce30f421a8c2a868f0e349c1814d068d15c600a8c2d189230fc28e83c70ae10b7603e82dd0be2083c1f386550f6a29cc3cb870301de18bc2048835024a133c42285470cce0a2c7aa851320425a942e88295200a11143de866d03f61e5232ac4090ca90d1e1c683468cab17c41f387b514e61e5c381863381de0494b528b6a85bb18cc077946f1c32282203ec86505ba01f431985f307ce0dac32a861110d519561e385f307ce4bc456891830a9a2efc7b38c348c670f9c1b5967d135e184461f436b881220d430386550ccd01f61f3807d14121fa4a37862f08120494422875f0eb219b455a8f550332067c1aa858d0bbe0dac0a7893d152202c4195804d06da28d427d407d87ce28243f4946f0c5e102409288450ebe1d643368f5506aa163403e836b871a1b9c415407d881221140cf81990bbe18bc0928f550b1a28243af875906aa2ad40d8883512862b644da814f127a2a44195836d104a0dac03e824b175d01f6319807c86d70f1c209892f12b217cc574863b09b60ace2918c208477065c80141a1881219bc4e68a7b0ffa06841b5837f1231030668380c1056621c46fa823b05f70f9c00a8c2f1882312c2f7851d0c225b4211dc8710566184c1e38a590be637d410387bb002a300461e8ec105f6278c5d688d1047515c63088a6089cb0f14a8f42b3856621c43ea83ca88971f4c42542b390e2184c1e38a590faa112a060c0c107ce0acc00a8c2f189a310421ac61106a30f1c2f9857114e6138c8c242b389ca0acc68342898512394a08bc117029e53840eb42c98f8214e40b9835125910ace07783db03620494316928d1eaa1b0c4a98e0301de1cac27d87250b3e053a060c61309ca341c1e38a5901820b2400a8435024a0aca21ac0150c260f6c6158c3d034643147608c0102220c443e08981270e30d2159c3c70c260f6c1f382b307ce144421a814f244e2a7c3c04435829a06ba164cd0709ca03041f382c88783181c63742c9878e184c1ed81250c5a4a34159c73f05922872060c613078e29644fd8015187e3124060873f1622578c08883c10869030609283db03624c3c28896eb13ea100417582b307024bbc42282a5018226c43498a018092053a4facc03225e27d24fdc613078e29641f383c70be6184c0d881250c5a4a347aa873f0d865b14af1895306da3124b3e8ad916221cac6ef843493eb0bec6598bae938744942c247278b822802272cd07078e13944f985f3078e0f9c20a892911a25a7489c8727138527ce316812507ce04e40e084cf0a261cfc4fa80698be60f9c13f858715a2249c494890513e623448fd969d017200ec03449f98fc22eea272c139078e0494272862d0be60f9c4fc801517822f1c5de8bc90c2220bc0d190c5143a5b0c760873f176e144c2888401099621144a7819d0aee28e40e949f982720f1c09284e507ce543c39f89f5882a249c8628a1d1791139631685f307ce070413f8a8f0b0e2b444938929120a2344b4e803b01a227cc034873f2a1e144c00a8c2d184e132c617882f09ca4d4c30881ef8aee253a034c2c7059607bc03449f382aa2474418882f18990ea630583dd05fa54940d783a913e3011c8fa42fb86e60bea347c27f0d1d27563088108938f1f94ad849c3989a11e45e447278c26)))) (q (q (ReplayFast.packedGroup 6 0x21d458e8bf317de29bc5f842b784f201dc050429f80463dcc816422b80d201cc43f8be2840f26049c3407380e601a410381d90c5e10240928865108a30440c0822b10ba304c1ea829f181a1844a7d8c09099e088c2878c0b08c2270c9c3429f88120054504946f0c661efc336422b83b2219460881250c5e2ee442e8a81182630241878223251a276c605873f12b226cc9c38523181a2ad46034223906a06c44a1836a840f58e44348072828b0834b2d41439bf62b0c0658d5882232efc94c8c3481b31b8c615407380e601a406c810f0f760764438861307ba304437689e912b2112c7f28c0881b301cc03480d9002a043c0ec8c13181230340888c0b0c26389c52593871d822ee44c08bf507b60c42088c7c10c26292c0d18bb9218a0444083cec117e9036603985f300d2043c1fa81d91826041c2f9861328361cfc42a89e321a218b40928f550d8606c460889771772254c06c410f83b23052083c0890c62506c39f96c510b22a143d540d98c62506c39f96c50b46216408787aa811306c4316820f283501ce0348073020e050c103808910f22c82044c1430c62051428f80d90ec2260c4608088828b21d46044089828a02245664207828615c416e84bd031721fc604414387ea184c00a85f3031630ac5968c3d0286147c4618e67178a1f5c1038c0083171a2c33580cf1649050e61586611659041e60a8b31185e005462086110be6147c31d898111a25314045c875189901ce03482c5045613641d48435053e01cc4fb822b086a3a1c4c088d101164f7c598408b845610d45988c4b0c1620cc267862d036214a460a8bc907fa39ec87d80cb21de51b40a1407382122cc42f98e871302234486884f9189625fc86289890c2230545368c4d18722f241ea8dfb23b220fc4208533152a032c01d80cd02ca05a43cb879d0f321c0c3828dc1056e23ec2668c0514fa255444c82230116041c0c5846300e50a7e11584350be6159c3e3957d0e0627dc743898111a223fc2c583d104fe4f7c0dd8b6502ca0a7c0fe84250655162e3e390fb10ea34022b3c22b086a17cc0848e8712fe26044c190c511a243444a684f918962cc46268bc907aa37ec8ec883f1082032c0b287970e061904abc82b7184610dc2548a7c89f331349ef830f16fd10d631884350caa17bc57b443589f204242f38c4c875317cc1fa84350752159c2f796c50e8637d45e2456787ea184c2f981090b165b1467f86390e861f5c4c08c1107ae31241888c00875310d41fa85f307520f743e390fb13ee159cb62874310ea33f22b3c5a70ace2eea1d4c54307ea184c41885f302120ea4b628cff0c721d143a387430f9e1f5c4c090d10b6a0f5403c883f0f5a1ea22dacd191ade11263e08110886b0fd430985f3086a16d422485ef8c6221d442c45b58be6042403e85ef0b171694593868b186910d61fa86130be610d427c96c527ba1d0c43a8b6289f318b40d88833211614e42d18a68886b0fd430985f302120ea4b6285ef27ba1d0c5be43a98212168c2d383a9283e1f8459743a98be61a2c62487e1183d08ae0d88393003a0ea41158bc90c162cc434787031e1108ae00e822b10ea2ee2115c3f50c2617cc224822b10ea2c821d4c01d07522f241d48c4d18964a6459843a9803a17cc30983a9086a13e471386ed178913e6686868b169110d61fa86130be610d4224d3dd2d8a1d0c596443587ea184c2d1822b2d1e162c13f86132d1e2ddc55a8743089108ae2d183f50c2617cc34593df0456136a1d4cb2f0be61a2c6244393928600dc2da8aee858b0ea403482c5086a0e4c43f8c1488af133c1079357251a4b8c3d18780875318b40d8872907510e4e1fa88310ed213642f9810905ba0f5422b8e872d8a33fc03c89810e8a1d1c3e7839288af18c42d185a50b4e13e42c2872b0c5a06c410787e11b46115c94644f993f22efa21ac62d03620a4c1d481090c2213e46268645086a19562d28c388c8b0f442f986070bce3a1c4c088d121a25c1c64788408bcf168c2d387e1184513e60d8862d05260ea408484f900fa179c2f7c3f5106209fc1e885f31d0e5b1467f807912fe26044c487450fae1c5448e88d10f5a19140aa81ba8bcf18c42c2c87f10b101f608486112cfa01f227cc1b10c5a0a4c1d482dd0c5a06c4107928d05260ea408486110f8213e42d193dd0ae321fc59044f98c5a06c43f0897b08af00dc52b42dd90fe304a162c069058a00745e481b10c5a0b7454284eb1662308c9ef85251b2d10d69ee8b3085bb250c10785e6858b06c4316801d0752136456c8a85006e250c1628bc7176e0f541fa861310621da42f982dd2d8a33fc31c80790e8a1d1c3e88981072743443d6883f0d021c62162c1b1150a00dc4a18ad90c260b1416e93dd163d0b160d8862d0c262a1401b894304fe0f441fa88310be60b74b628cff0c721cfc4bf928d120a247407f82c485bb21fc3d5407da7ba2cba034c07d179601f403482dd002a0f9c5f38beb0bde18444328bef0a3a5b4216ec06910ba01a403e8d07106a049467582dd06d60e4c5f58be90c221c5c48a439387ce353cb3e8611135d0b760d88943156a2fc45f78be917ca24542d48aa080d301f41e3806917e62f9c3098a5917de0b7417fc87117e10b7630983e706a10a562898577270101a61f3807d1a0e01a414a807d1a0e0494316928d0e7e) (q (ReplayFast.packedGroup 6 0xa41c082eb036210140f583d72372102c6e095892b09041e5db8ec11791036e0838c14814f16942d38c18805300a430882f9025a18c40f58a5107ae0e2c43a80a10bde260405381350aea10140ae8e9a814f029c7678b2e814f23449ef8ecf178d02862ba85a52cfa044459340318c2217bc330898080530be4096813500620284405880305f204b44fb863103d621d41c583d7111a1014a8b819f0332029c06d94c30051036e17c812d080a083406d8c9081430be409681350c620be409689f703d621d41c583d728de22342029517033e066409780a7014220ac37086e70251028643a838b102e18f40508233136e0d52053d5430806029c1d9863d0f4e13ec3a682df064904be4fb82f9025a1014a8b8199033e18c40f5838b07ae206441180a7056e08cc09780ad00965302097c9f705f204b4202863103d60e2ca3792bd025300ac06dc55d136d029eaa1840307665622018c63105f204b44fb81eb07160f5c20281b10b7a036c377837f025204bc01880a706161ef420391b910065484648437f956a27da11fd15506f5036e4fb85bd0c620be409681eb07160f5c314888d080a036c401880b047e04d42029517033e06642ca8403088e131206dc1350b7a101ca26946f080a545c0cf954308060ecc14783ad088e165c36f80da83ef10140d8828724de0f6c0fb84308417082c1bf44038806550a2c0cfdd0b0242a2371c2f92ad604b20a2c3b3028a0eb2349c2f928e604b2347cba723e62e6a333c3d10be606ea1bfc37f2b79082e1178e5d033a0dfc0cb828d0416009a313c8330c4d198633388d10be61982333c98111a225fc86285f327a637ec67c8ec11a3919161ee87091c45033e0678e0116490e268bf914905c508461d982eb0421082e10595871361014602883d7080a004cac5815d87660572018c38907ae00c432246619bf65c1c5a743b187624d2a322c12f025210140d8827b04f20b3c10587b28c7b1574ab14633850e0f6c37946278c1615c62e4870683730a34729412d80e621fc09641858cb6195c400412d80d2092c096807310d20e2c1eb8611245e04e443a857107f20bac2f986270a8632bc319816507e6061431c85a703721984308863907ae3f941d485b58bce30ba0dcc5f3189a16d4610850d0c8223440dc46278be60f5c2ba86270c7a1914330c3a9189519161eb83a914da1954085463d98923134b3e823c8c4f18445ca8b9717322e3c71394b88b6b312462680f5185915c630885f30ae218cc34e86270b46169c1ea863d0fc216d40d194fb21924b7c600463d984635ac5fb46338be62e545cb8b9901ea19ac11e8b8d0a46168c3f08b8a8ae315c49c385a512fe189c8628b9529722e620c2c97f130243249a088d1038e4bec5368c4d030e061445b45ef8c7218f42f885ee8ae315c45c7462787e6184431c831512fe06248628c01297230122f7cc490a522cba06fc607099e048408d85df01be009a28ac8350c56145223ccc37186a11e45df45b597f235ac617457197f635ac61c4567986a3f94612412d80e621fc09644db81de20f2172cc271782292c61f412d849601a403984db05ca2e4430a8567025a30f461f851d0e1a1fca096cc3d0ace22345c8861507ae309c07785f310d20e2c2b88c410dda19ac4f18523025a362c320967c8ae318e411e8981025a36922b3c567187a03d44318c408acf223446c8c2685cb01a4125807309b62e4443a8bc107ae0e2c61e85f3187e0f4413f83f3105e25dc4e889d913b62474480841905ca2cd4a7281ba8a8b43442b144db8ace15c4039887f0496005430a8869077a15142f885b50bde136c275866b275a148c7138c188bdf0fcc00a88690716168c30a83d7156a481c07f873f0392236c46e88df120e27a48fd87db11a516d62a285f1002a21a409c88f301fe3db439f8ccf189629b40854545802a21a41de83f30c2a16d443a8c37189231342d493ad184227a42a28ab48b6b005447980ff01763db42f9873f199e31322c5c687037515c6034922e8acf01cc125806910fe21a443a8b9707162e645ca86ed13c6434418783d7025a2e02299c27f135a0c3a281c3d50c2a4f6c18a863922460d1a061c3d5018513e6065864089bb02fc01344cd971616a45c7444b8bda08f221ac70f07a6140a085c5f307e6185418a93db0c72019c085898121a210d2213c54f12890ef61c983bd084d10d64bb888681771894419860b0c4e02ea20ec62527650ff664588ce87530c4428642978c2a17c403c863912fe260450b88d1052e37ea1b5c5f1061e148c9ae434780ce10740dd41838c2a4324abd863f0392103c51d818306d5092e5e5807300d221fc5c1824b002a2f4c5eb861517b60e2c7f2897f21924b7c5e683f905d64d044348bde849721d45ee85f117b62e0c4348bdf01e60f5434391d907520ff41a3824a87fb05942f88563137a43445528bd4875321d45ee85f117be185431c81f91cd613744c083d706210dae01d805c8457027c0a741f99de251949ed4073a1da01a6034807303f207645e741f980e62f2c115836b00e60ea41eb887517ba2c6c5ef8bdb0be2184c29492990c762ecc4bf8981111a431418881f8875321a4115436b90fe08aa16ec87917b908ae0398069179d01ce11581d900e601a45f1422b80e601a4115886917c50b1635a8bb4845701cc0348be30456) (ReplayFast.packedGroup 6 0x4e1c61c417587ae05d41ea820b178235ac1d48bb684170be409683fb061e1c3c4e890d100f24324862850d2afe3b4c2bf955117f905d617c812d005221a41c583d7035e30fc5e3869d05d64ef4286817511a2199c0fcc1651be102e663a8b9717022e645c883d50e1e1dd403c8b8b0b4616943f08b8e807706bc31882f9025a00a443485f3042218540fc8bc9178e284c1fb83d5041a1a1c0b281f7037a26f45dd803b177e148c06185a902d222943f991810c6e55fc05c870b0dea1d043cc8067112907e617c812d0052084430a863103f231343ba81f7184507e62f982f9025a00a410585f30c2a18c40fc85a303ee30842d485231c2a30da0fcc3f703f108465cb8b8117324a643098b150eea05145c5420d8be20f542c5420b8a8a0c3a0fbc14503c506be014887521d9067e01490ec833300545c88c27187a2f044e98c3e82f3005411041198fce2e32073c28d0232134c07380c882eb0bac1eb845482e71c3c6f64145824e2ad2097c6310052078a054c2eb0b32001c193402981520be40968029080a06c41ed8287274e0c1409781230862296c07580e5028a0a1c20282db0f8205cc91182310f7905ce0d883052b3105161c6954c825f2944b1c4117800e5272054c0a9071a0e040cc40a981520be4096887f022e048cb1c411785f204b474d811705d60be40969395015200a411d87c1080a04bc013828d227d04be0ba82b705b60b841af8144822f0be40968e9b05f204b405481990bb61bac01487c1065e04bc0bc8015080a4d7c0ae811701f60b6c04181ab02e6097c19541998dc602a20bcd675015105163db81f4825f1a4c05441138c0e415c2e9811309ed045e3e083a5028a0ca4ad78941132a09e2089c537017902a608982f9025a02a400a8123022e08446eb914122fe0b8c1d289951be1045e08982f9025a02a4014801502461f042028e9b0c5a04bc1c0838d2a9a004c9af80fb022e053c0b9875b2c861704a1c412f85f204b474d80290152044c00a81d902461f0420281b10c6204bc105815d110a20cc0bc412f910a20cc097417987ba19141df412f8f8210141ee957d0b66173c0ae411385f204b40548113005104a6acb89808227181c0d8862d113e15c410c85e3006e17046e540a9814202a400a80cf0be61ce408486110c76260446880f90856036407085cb1eb502a601482f9025a18c40d883931d3604d43e081eb07ae0e2c08980a92a5a3fa2089c2ed059102a61eb840503620bac9ca8dc1064e562430640a18c62014643a81ea806329c45e040298052005417c812d080a00c4091805103ee1d5c00d8e9b278614440d783b3074a1b2c88e82b906aa02a40cc404b80962f22028c2f9025a00c420281b100a20a1c1ed830508624e9caa683ed0f7e05e2028c2f9025a00c40918029002a1014318805108660b6c3628e9b03b21d74050838d04164d7c00980fb01fa436c1f687b1065603de557814e8143450474d840505b6553499282eb081606641ee888480fb2ef44bb8c2c80a30be40968031024600a400a840503620ecc1d283bb1d3601441c6820b1c42004c07e90db13620ca411f87b10569014601881d905f204b474d828d074a0ecc0918029002a18c41c4805103320e04009812f01f603f433b8657030a590c992931f20364e6c44282f9025a3a6c00a8381002603f4091813903820aec41d8827029e53843ad815108fa01f405080f702523dd47c08f831ef61aac21d40f7822622ec45f89b9133e1e9432887852106492c83f40a19f0a044c45d88c502523ed495c905880fb3df408988bb225226e4835864f0f4a171c5b9878504d24292028c2f9025a00c40918e9b0712076431887bb1109012e61789bb189900c6b3a804b071a00a400a82f9025a10140d881351d3600c414383db060a081487a935f02ba49da018c63105f204b4014801500960e3409a8e9b080a01448a082e105b63974118815d0356055c86d8df307da042441b8611006207aa028c63105f204b4014801500960e3409a837f1d36033c1d983a5051a10e403e83291282014203ec029002a1eec4ea82f9025a0a3c3cb87bb081617cc31d897f13024314868819f0052005408485f3020e5c3403e40318052033c00a81b110ea23844fb842b01420384018405185f204b4025838d00a20a3c0d88405005200541199425041a1fec14682b701ee04ec1c18b2516522c9c434887501c216940184233871a01443df87bb0f6200ac41c823f102e09ea028c2330dc209e2025c2f9025a10140288403026a44fc47c83b107660e940254403835e01421d8c2f9025a10143df87b103ea55ac170828f08150e0e00a802f0c22033c143828d01ee04ec5b88b21163238fc1c1405180a20e2cb1c405185f204b409a8029002a0be40968631076206c474d8051060a10e407c8a9c80a33a6c02881ea876300a400a82f9025a18c41bfc40503623a6c009830505d60dfcac483d703d50dfe3dd863d136e102a014c2f9025a51cc01443558f7e1ec41d681f508650c7e24590b0847f1ec418f823e865b337c83143258ba2249216fd1b90815012e025913c856f0ecc1d2958884330fb4a0d419f8f7e1ec440183b080530be4096957100510666ac4958a825304a47d8402985f204b401481d90c62189c442412f802603f410c832c8253415483a889720ed00a617c812d0c62))) (q (ReplayFast.packedGroup 6 0x540e98c3d07fa177462041d388621cfc2f9861103de08ac0e996ad0427312c5598c4c83df101409181b1002a063c74d40d981a60edc0f780d918122ee45e78a81182103660f7801501b22f5c61e8d9907f9036610983c303de184410a83e7082a24a449788d121a2256406c8fe510ba01f210acbd317b624845d94213878617cc10988310c2608541f581250c5a10544d78927218a5b0c14a885483df07bc13a8c09080e30443088ab310ba304a13ac5f3002a0adc5eb8c3d07fa0f9c13a885d187d0ade092862f0c22217415b823b07ce074c6158c2d0a4657449788455182e2b442b38797061217040b2840f2d9615bc065850f095e053a0e9c1d30a3a0dc42ea8c48856f381c11dcbd317b62acc5ee41ef842608540f78c09179e03d46084215802a2f5c61e80f507f907be10985f303dd084e17d8bde83df18441e1823314f2074c5e98a591855074e07281250a3a146460084d5183d034e014821301a62f9ca5b8bb514960bfa069c123296e074c3aa82bf10be375c36b80d30302087c5a08bb717f2292c60141d3a96e048c20285f30052005443882e501a6006c3ab862d0522087c4b385110302132c88e8b4103a62ef46168bf92ba24f341a78c25174e170410a82b683a7074c5258c4d18060fac9e68d3f175d074e3088bc9178e20c41f586e92b9a068c42981ef03a508ae6178c571859084e1db8865042621c406983cd024a18b411584d281a730240698bb88457005417286110be60f9c1e5883104562ef411d8c2c84570f9c5478351178d084e4328871002a049431684d3042608ac6068c3f07fa2c34620861306a108ae3168125079a17cc308822b181230546098673034620c41fa89e3130228744298639052b1cfc14a422b8c2217cc1f3822b185e0d44626422b8c2218b40928831046608acae6845518ae5b0c31c873f0aee144c26593e5129e24a42538412845703940928c2d18061464200822b18411356200822b852206740cb80b70455084e2f980150426303461f8b0d18821154b504213824a18b426983cd0be6184431d897f1302431446884d5182a304c06d81bd07ea4604aca84010196084c82382910eee053a26ac5f30c22381a269c5f3002a2f4c5eb8bcf17be2f74146861107d6315c41895cd034618e439f82952d850a364c488a313020f345e78bdf051a2f72268c2e318150bee17d8c14831f0a1c350818e876f04b40348b84876b0fdc86490c519a607249d5911d076d0c1690183052d2507ee31580ef0c0e58941058e8f0e42037c0fd928d0ebe19b44a983b52b5d129e46789d12b2642f2245c73f18ad11561e689811262262221dc72b2c4a068220ed18f13ad0ece3958ae7076603bc811440b81ca17ea10cc7d704310a7e122829e880f005460644038c0e13f21aac62d06a9033e067809087fb005461343dd808e55da1e8c5a312450ece4c882168763196c26a420b8c0e082a1d4c0eb0c650e2e090841c871306c466143838be60242096c2f902590a26074828881cb03942a341d387d6074a1aac1b114ad080e344820285b30c3c1aa80dc847f234416c416d8c2208fa0b4c6151c4e030c1ea85ed041a48cc3438d352afe05a40b6805d1bf50dae1e6836a86ff35346748d4a86d717b40b7812886ab04344e841298c2a04a431c435387ee4f6c2bf83528697582c4e84347a5624db2147c613051d0cbe1e2858724060c16086892685d3169c4c1894d12fe25a42c193c9094d0b8e5819386851f0fac57441f38a3e0a3a04ac9e311b6260404a8638802320c41f48615078e17cc9018ad1082a00440b58167124e24a486481f311a218fc0e4805d2d39054e2f996b681bb18542f98639047a25fc864957f130223442f983d10cce5c1c06e8153033f432441883f703e6067a16cc4f92e0d0b260658a9913c5060e49480cb036d043686490c5012b1964abf4011812a20c41e385f307d218542c382d9124e2b440de90c9218a07cc0b5816701a218fc0e488530afe04340089288812b02541e383710306249a15bc3751c650ad60658d5a852f15fc7ea428f913618ea146d595127109a62948ad484bf3f7c85b857d215d08fe2d3836a847709fcb17891d15a20c0c97842339d8223541b842218b4e303210cc34b1d81084606f928c841706cc29c851483ef173418841f18b0e262c27241c793a2276c8648419038e432441781c903e60d1a0e1c3ed02660b820c1c5f3027a0fa40c181f1142d06be2678966833f55fc02e8d348333154c6e64189a5361b14a7f4175831235ac0e18a028053067c01482f914a204b201dcb910b4e2e2a014c03b0c6200a43e2404b8d5a4344870878521a220bc1ea8ac321c21eb448e86810dea0ba201dc029035e00ec02581f702ea0a146154175805206bc01d804b03ee0664308817507aa53ec5de854f181107de0cc86110be631245cb8bc7182630b41e283e90a3a46120bacb8d172e273c5c0404b835e00ec0258c2b178a292c624404b805200ec0d78869002a31d40fb81750096147461741f7971a2e544908b8081730514610403b805218c40f281af00520be4096886900762e545e28c4918960f4c28b8c011ad60a5c61e85a3017226f40b283fd23b102e66258b951ad630f431881f721a500ee0148869035e00ec63a80b902ea31045e48c4d061e1c3c3ba8ded13b6308c065895909a2) (q (ReplayFast.packedGroup 6 0x9d65da8b1d05422f9a112c86902462f8a111c123076e088c09681230496089442e861502720f9c5118bef17e217c47b38944844b048c434812d17c5088e09180690501048e4328275051e574475f855b018201f4091840910d221343188845044606046188bd5186a291421683e717f633543da89791682089438587050f361f62147cebf0ab601f4091885d17ba088c1f38ad3186d048e4348631182207ac434885d182657440918c0a851b16941b541fbaba22e3a091c07d107621a4380812303f62f3c06585331771048e31581fb10ca048a142cc091566304a103c8d1040d0a0e9ee8bb8850321a46ed42758ab608ee380807c846b00a45f88bb5163a2fbc6848b8484570a1c1ec911912fa38f210ac7e1183504be0978b1c842708d43f7836684231844465420b8c6251cc0f141efa7a6568468740e391a2356a021c1b10c0e031c02185350b6e1fb425b80e28393052c00141b7919e43240e480ff017505d60b78ba882db182c41982fd099e0e2c4484155824e2bb20a9c57103c9006e3ab801b024e5bb2091c95104160842060c0c10052054c06080690052048c5f8804b17de01f438089e117e5054e0ec8be282470304034862700f9030609180d1018201f40ec822309a1048e068807d0e020344204862f01820f3c41d882f009615d403e81252836088c1488f550ebe0604b7282e317aa0f9c48a847919aa2b443da8927125203bc072870302d60c0c486891d09f60a04223828308722fea068c0c1107606c4025807d03b20494316941b1eaa1b0c17180d11822302c4a98bb912a21c3c3ef40d1818201f4171941b0c5a04947aa86c30e7e15d40688e9b2dca315c4c68c3881a30b8c41d861100fa136406983e718ae115461c85b5147d030606886110aea01f442e870103b2088c5ee8c132cfa030206cc0ef0e620f7c87f40d183b2012c308857500fa03446098c49189a17cc1e683eb046629646018bdd2836172439f86072cfa5b12068c2f900fa182c06c8c150246168c2d3865501a2308a091c07d0c1620cc30880c10ae22f7a06cc07d0c160be42ba80d90b46169c0919681180e03463dc80d0824701f43058833009618441f5941b0ae21f4c39f92f310aa17cc16440d980fa182c419804b01b230442f9823d0ae22f3a06cc07d07d6506c39f8ef681a327b4221929d01da4ccc2b4404b90fe012a039c0cb0c823082025c0d10052012c4328bf2809700a40688be307d601f42f983c700e6012c5c28d6b17c2048c0b6962f1769012e068802900fa2f8c1f5807310e22fc41e388310c2203645da962f218a4e3c42a8ec10e7e10cc13e891d2d262b440aa804b125101ce0688072824757941d940f78b461f8401d40d18c62079403e947301a10366091840508620a1c0778ae707661fdc3a880f705b50346432807d10e2034460982e30112302a068c0d910e201f4308817501a2313417180c10bce30e2068c3e707861da4308807d09b204e40f785870182054c4938929036e169c86280d083df01f45e382e301122efa0bac61100fa17cc438828d17ba4e1c31c8a1517aa168c3f08bd081b300a403e8575132221c437585f31e7a1cfc06c8bcf182a0fd4b6285a72d02136c60340d98be601f430880d307ce036462682e308aa30e42f3863881b317cc03e85752d8a169c62b967d09b63082069cbdf18ae2f72068c52f2d862154068895f0aee1d1447e93e480fb00c443480d88063036401880d303de185400a802917d621fc03e40d380520e0c06c80310c2a084c10a83fb01a62f9c5f98bef02ea3f945f0897f070a56a2069c21303de00c430a80d3042a084c06c81ef006204e41158c2d18560b641668bbc84571854115823b15660a1211dcbc712423122115c3fb0c2a0a1caec897f1fca0b346244215842600a410a8be717e62fbc07a824a842b084c0f780310c2a034c109803103de185411d80311ad607bc1c180d902720f3410a8a3d185a30ac3a193ad086a46344f18187830e287c1a9421590620fcc30a80f5189230040d183f9070a4324862895703920b049d5421390fe03620f7c87501b1074e2d2823c831f2fbc4f08bf082db0434b05836d051d05761718c34823300a4125832f1769036698a8031802a00a401880d9171a2e445c2861102ba2e545598b970232218c5cc411981b22e3400a8b910c2205745ca8fe5130223444bf90c500522e145598b9702da3b045c382c3023105b606c8b83002a2e443088b8d00522e14018815d172a03d455984e71731057643f803081b3076401840d3842630ba03ec015187a07bc1fe40318c6207942f98029002a06c406980d9080a048c0188be317de2f9c5f583c70a3a29c43088bb529f610c45f8873f031e5ab46eb8bf28063048c2028015006230242038c110c222acc7f28921182625fc5dc86a1071243140ae8dd701b500c600a81d300fa30f401883fc80fb074c10a822b18562ef442e8c2d00fa2b2c0b689db06de0dd460b841917f21134347422b8c2208ac559892110ba2f1a115cbc514962174624421583a618441e18123005208546178c2b07d6278420a8ad1135e30b4493816f0b463a6c8628c25143a18243dc873f02b2038a10ac611042a3f94625845d178908564bf89811312431446888a323e62f2408383eb066a18045cd41d3a83a074a0f7cab3187d074e218873f0be6) (ReplayFast.packedGroup 6 0x34e034812300fa506c5e7873f01a504b601880110176030458d40bb80620044087807d024a02ec5eb410f80622c6a07bc0310445022e96b92eb08a203da018c03110fe022a07acbc70e263082045c0f5027200c40458613002201a40d8812d052a21d42f981090d16297462488bd185605744c09411021d05765418e8715f6307a096c5f30d1630d4ae8887518910466ad08c3681eb00c40458613002201a40d881d90be6046407a839310ea2cbc57f8981146618e207ac87f01e904661e685f305f20a6459381bb2ba2233c59790c50dda21e459640318c625294018410f879e0fd44bf8981218a434442a8853107e21043a387450f9e1e7c4d2403181160fd400880690362048c087803102320344a0d873f143a278c86891bb18ae30341c98c0a82330044034808b021e00c41fa81b11642574422a8a77164e168c1c98a2c80630fd4309812300622c941a88b20821f022c1fa8613002201a40918631021e04641e18a59025a0344a0d873f143a578c4f1836f11a2057404495a110e230da0aecc3d085a3002096c08b0c26004403483c314b20fd441885f3165e2cb439482fd1632032c13f81bf081d046603481231642304c068812501763032087c123006203d44388b2e82171cac10792eb1b46543c07bc03706a902ee0b680ba8117004403481b10246022c07b95d118720464091810b182a21fc3088123011603dc085810f1662305400880692ba230e41e785f1189614a4153863b0e0626044c188d121a256544a68dfb23b220fc06581650f2e4a74abc8c23086e169c254912d208d043e091810f002104661c98c40821703dc091801100d2022cae88c390c0e0f9c22a810b1882179c743410b802201a41e782f9024614d42b685b712524fcc6f384128117004403481b1024603dc62688330be604640458c1507ce042c5e488a1166203444a18c408117048c0454119824631340088069187205bc43a86531829042e00881230c6243ec39492ec81ef004403980688187081cad040738be6048c0188015185e2cc410881f2802300445c18073002248bc096807d170a030c0858b97077a17c403e8b9100962e5407b823c821701f41e6810b077a2e42085c61300962e5452c88751711030e5c283f50c262e3c0618b97054246ec44e8b9113a2168c57984cc81872e3c5c2807d2b42233c46890c513021bb49c38b9502da2e42039c275002348bc00880730216030c2f8807d02720ef408c8bd717b60b6404a8bb321a224ca08cc04b17ae01f42f8824b077a158c5788bd4821701cc008922f17ba030c2f9824b00fa04e446c83bd17662f5c025809517b6234406e8d9d1ab6168c2d3816501964fbc5e840c384962f54146836b2b422f5c724833f119d01ce1118011a45e0044039812d00fa030c1de810b00962bfc494969310fe3032085c54307aa17c441783f300fa042c04a811921a21eb428187270b4e2f92085c5f100fa04e45268c3d021619ac2d18523042904661ea85f100fa04e40c38d6b012a08d460090d118220fe41c287270476169c60f40c38c2a04b403e8119009605745f48beb1c4e030c427415d809601f42f8882f07e6574461885630c4a2dbca4c8a851d9606845df4119825a04e408c8bef17d2288c0b441198be201f409195d1023230d461887430cd608f421a89e1231a148c2d18bbf1816060414880ef07b2082208cc139030e0572039c011245e04b4039804b00fa048c5f98c412ba230e4303817f006e133c31286751c22037a039c011245e04b403e813902462fcc6258a6d2ba2042c61c85a30bce1f842748c40802348bc096818300e60464025807d002230fc9ea84e88023012c03e813910f223640b68bc117d600446064119a45e060c039812d009621c415f4073836e01cc2f98119187e31249ea82b30cd504662f9807d0586236461e8bc10dda19ac29189e3047e306a039c5f3025a01f404a88d1023231245f8866b0a4601cc6ad41198be604b403e88d903a6046443a8be283a701f42f9809511a218541e68d5b019619040e985a7183e21d452c8c0683a717cc6b585750c2a3a1c11e920312fe30046088385076906de09681b703a60afe2f98c3f186e0e645f841d380fa133c3058833025a18c40e9838b0c4a02ec70880ff0236177c01388f31a6a44cc46f844713d24eb486941d3987a30c45f586ed2a1a56820dbc5f3058206dc1468875186d06de5f781d317d1060e917812303063134917804b00fa05b415f4183825a048c0c181b7189a01f416182bf824631020dbc12d03060fcc30a807d02462fcc6268c41187206dcad0418380fa048c5f98c4d051a0f3461c88d9179221d460a82bf0306161a161c393017606cc06f42c1858201f416183c3078a2ed446c8bf08587185452c8c350bda5952160c5750c622164608844b18150afe1f9807d02460f0c62584150c8224bc61189590b4e13fa0fdc1fb17090ade5c688bd17090a865c782e31709025630a8094852b0e4c00a4291a40e3062147ca8509d50a0612588bd17a509d60918b98847720c41f986150c72333c9ed897f0582255a11ac3cf0be20c120c3c5f1079e20c41f9861524661d0c21a89e3231a1eb40c3422582462cc2111c12317bd03d60918b31165a03d4592412390ca00a40918bef044608ec42e82250446048c14082752ae208d2140cb9f0445))))) (q (q (q (ReplayFast.packedGroup 6 0x44b3e8c370b5202e201ec7030141005600a803d0416004201ec079005a01cc00a80c3019e00f4084888d0be6184c04a860702fe15b44c0863b0a4a14a4021856318e10256ae88110807b57442d185750b4e026c04a803d0fc22eec481887f180d00f6318803d0b0902562ba85f30b46004405387e115fe52dc04a803a814f15d431880a70dd221fc79e848b10b1026e2d386130b46034c04d87e117764a6460f40d38b4e17cc30985a30022034c3f08c1f04d214a40688c0681a715d42f98613002218c461a82690a522164068c65d0c75033e016807900e6005406195d10c26033c446810901a200440f38b2681a357445938b19165a05fc3ba8b22819f168c2ba941f0fc22c9a061c613165e030c4468109019e2a1407a40cf978e1ad462440c3965e168c2ba85a72cfa308422180c318921ba425f92eb08de1c6c25b8112818717cc30980110c621ad41348529178e304c31d88cd12fe26045cb90c511a206c47608d9d1806059407b8385253a12144018428802b01cc03c8015117a030c0678bbd1206062a067c18b002204f4a5b82b6818722f406183830c2600440678c2b085618ec134898127960a1200ac07900e600b400a81090186184c0088b251496068c5598b19021a2cb4a5b8b14818730b445e8b2e80e701e4016801100e6046411280c3111a042406881e702460a3a068c12317924a6462540c38246179c32a405d821a0174320407990ea01e204dc5a5177e30d435a8b2680f358e403e860b10660044318815280bb233c15a403d964e240c5df402d802200f404d805d018620c430985f3079a18e44bf898111a2356cad080cb01a600b406a83f105ce5b1448e873f04fa10cc03c402d8c2617cc31c898111a25684868807d0246038406d959501a200b460583c11819034e43a80d281ab07645c340d38be6030c3098639130223446ce81652b422624451897f218a026c01e80d31d820dc460582bd1819034e008807d01b2184c2f986391312228c5fa85a1176d030e06a803d00fa048c62695d101a6030c61c40d5807a017403e860b1066004409185711731017601e813900ba185400882bb0be60f34094863902d6059c4bf8981033e038a02ec09b007a185409c80110576048c2f983cd025218e40b58167130229b4b3888d127b60c5402e8d5a813700f409c80110576026c30985f3079a18e44bf898111a2356c6ce95a1019605ac0b3819f01aa041c0ec807980fa2e3c5cb86072a5601e2083c011057604e42f983cd12fe26044688d5b1b3a05ac0b3819f0246036c0688815181a279461f40db971227945cb40d580220aec01e81390136184c2f983cd0c7225fc4c088d11ab636740b58167033e2624451807d01b221d4008812301aa034440a8c0d0b422f0206acb890b422e02050c0ef2231026e01e80a1013601f40918c4d0186034e2f980110246012c74380c1189626045cc88d121a22afc6ad8ac312ee3054065870322322f2204dc09b00790286050803d013601f409180c3877a3102050c03d00fa004406c81231d0e2f2406089891732228c52988751829026e00880c3024630e4620836b102a2e6201ec0d5014200f404d86130be618e44bf8981218a234406d810b025a041c08480d30c0e15b2083c1231d82041c9ef8b1e8217184c2f9863912fe43145978c0327ba3b044468bc681b7184c2f9863913022624451897f218a048c08780e12b2a00b414180db111903866098c0306de00b204dc0d5014258e42f98119025a042c08480150a6a16dc3038473130218e430a804304e900f605080d52c7217cc1e6815d0c2618e44c088d121a2356c6ce80cb02ca00f40968079189e438407087030f2e026c9ee8bbd2af24a748888bbb0a4a3fd204dd0d116320c3c43f8b2c807b17cc3098639130223446ad80cb070a00441ff8631165e22f49ee8c2d178e026c143822b0e5e198c3f78239085200f20aec0d5014258e42f98119025a042c08480150a6a16dc30393f308e6468413a412d802222341ec89df1d0d04660918c4c81ef0a1c1ec8cbb04722de404dc09b01ed043e5908371163d042e091861116624f745e440f781ee078a06ac0a10be6004406a86130c7226044c488d111460f346ad8d9d2b42032c08c829900f256549508703038a2efc88c810481ef06c41ff828707b244641df80f101d20bc41858ba1004d035605080c301aa235c4ee81231bc6313206ac88d0be6048c0f78b308187048c0618c3881a722340bc40cd87360e2205dc029031d01a661089e1183d00c61de8c3e802300c400881b100d202ec14a8bd68177033443f8069019a00443168031036202ec07b816d021600c414040bb802203040874069819a00c40088069030602ec5ea95d105b902ee0188123017604e4446816d17bd02ee0188011021e02ec06940cd81ee184c41880110c5a00c403481b1025a07640ae8187111a060c1408a1b17b6136429485f3079a18ec4bf8981218a23448688ec11ab636745e680cb01aa03340b3841b0c822f7401b8bd10fe620fc1c2908b0b4e1c2c38287970f3614c40a18993086e326448489ef05d2118c447418797661ad45ed41838062004403480c317a9057600881d9021d04b607b8031002201a40968bdb179e17cc0ae416d9766240c5e7415d8c260fac567412d81ee00c4008812d01a62d4c5a889e116a9) (q (ReplayFast.packedGroup 6 0x10ea0aac24b002a06dc0f7807902aa04ba0dbc13d036e09fc0fd41b7849607640bc83c7024a19bc10681fb00f20514a0d88b52c5d05b63878d49108103660b680d9285206da08bc72d0e3d03960f58015851e0a142ff801507ce03947b381fa802b00540f740e580f207640bc82850bfe0a1400a81250c5a08940f7870307ce29ca00ac28503620a34147862d052210c43b180790bfe00544a980a782d257440cf40159d3610141438551010603940d8801507520f6c053836d022e009a148c1fb050a0a3414785ff1ece0fac09e428f83b205e2146c70100f10a16007812c802b3a6c20282870aa2020c07283a9002a19fc065820d081d08960778f552c4a053c81084af04490a0e3a193ad231a4d5451389e2850309dc2448f3084ef09a413a849f090e3caa13ac4a309420c7a134c8e51d26129424790aa84af26846c284c6841f059447741d389b201e20b5d5d1041e05ac43a81d2841f22044398d7c83ef1c3c477418f83b604a2091c3e921964bea034c069024621cc5e34123803a0464007812280d301a40c78b8111c607ce1c082eb124e07dc494418f97822edc6b58b8080d32f14206818f03e600bc2ff83eb2d264d4c539892900d21f5c386884319e907ce0ed81fa831f17fc41d83eb1a8207cc0ed818f0c2e215439f941b041e29ca0f9cbc507d63504206802f2972185c9c788550f9a1cfc12b81f3168e5214b49885b19c9095e1c0840105d60d94b49892906220e940e582e082174a6409740f587f60f5c17582df064d038e071810b0e221c3c07a884b0209092e00e80da847f4bac49d423d899e187c7d082770a2508ee301860523a508e6b7190051f4108d618e817a8457195caa9422982c20efa075c60325ad0386004880707720e9c10087030bad03363418279205a0382053c3db077e1ecc65880eb04510176066805d014d08a61d194f6844b03bc27d91e51f15026604c88ad12c2079a111c4bb009a4a8a008c011130d003e008800e84430044473421580222722108c0110451083e008892a841b00446b6420b80225282104c011126d081e0088d6683ff00445c941fb80222f0a0f9c01119cd07be0088bd883cf004429641d38022369a0e3c0110b5d071600885aa837f00442d841b7802235920d1c0111ab906860088d56833f0044619418f802234420c5c0111b11061e0088d7683070044633417f802231da0bcc011181d05b60088d7282d700446bc416980222fb20b3c0111aa105760088a5482a7004461d414580222ffa09ec011188d04be0088c42825b0044622412980223072091c011169504660088d148227004462e4111802233ea087c011175504360088cd0821700446464109802232aa083c011196904160088cd881ef004466d40f58022332a071c01119ad03860088cc081bb004429540db80222caa06cc0111a4d03560088d2c81a7004469040d18022367a067c01118f103360088d8c818f00446bd40c3802236a2060c0111a6102ee0088d16817300446c740a78022350a021c0432a39026e74882571b65025605f81472b8d02460fa83ad05c101fe34692fe80fb20dc41c802a80f300440484073a2c2328c8f24069802233dc3eb8d1080bb0044ae88d82809703bc8e94043818e1afa01ec31707a200f41cb8497214d00f625196a8807700440ff4031a25e01fc8a3402d8fca2be2014c61f0bd50076008890e803711f404b4015850e0f6c2fa8cb1055d0046014801d0036012c03e8015002205545f5401b803a00b40ec801b006200b400e807d002a00445f780c117c62fac1ac8523028a2f92018c02d003a01f400a80110c4e2fc2016c01b0c2600b42f9801d027200540088bef14462e141fb887517e20f540b482cd038e0c3c5da402d807a005400e802d0c2617cc03e813900222fc45f18bef170a03641f58bb52a760374b6889270b46043429190c517d61f6c5f2401d803600c401d84bd0c26010c00e8015002218c45da8be727be1c4c6f588d117ca1c0c4c0875725d6481c3078be8808758e400a888d003600c409685a30b4a169c0978be917ca12f43f08be680630054b1c801d10f22fc200ec01517de00c400e803b002a4a645da40318036007401d84bd2c7200c42a18015111a04b40698be6807700540974031802a004400d8613003a20ec2f8804300762d746a5803106fe14a40688cec808700742f8801b0c26005431c898111a24764021812d05324f745da4043803a00f641d801b002a02ec5f1403b802a16944468bef058a04ba018cb5d1a7609a46a5401d8be6006c309801500222fbc5f8812f0a521ad41348bb517c6007446680cd170900b60918bf28037048c5f98015805a0054018803b007a01f4008815500fa168c3f0801b002100f600a8011007600c4ae8807d02aa012c618403b8062005403e8079005a168c01e87e1077a01f400881230422010c01d85a7187a148c3ba87f306b22f0438180a1044100ee02181390022307c60d80c1007601a416c8c07059a2eea021c123196d00f601895d1002a01f40088123187230d430980431862049c0a28f6d18321cfc291877518ae1fcc5df803d1815010e00a81230062574461c8139002203040fd820d05b2278408282cd177d00c600a8079005a01f4021805d1842169c018405d80fa010c01885f30086048c626807d018201745cb404380fa) (ReplayFast.packedGroup 6 0x4e423e82450f2204fc7c0818f1ec200d40d1845f0a8606fc4b6897312e22314459899f012e1b64005877102e2329c7c141a389b213d47c1819b8ee21b644cd896101b9063e92d87c3088649ec07c40a381460274013418b802e007c058418983b6003a01ec03d099204120c2c5e90f65060e46c807882ff037410a895f00021ac20bac61f035d05be39180bd00fa57e20b5c13d02a605a41198144805b1ebc0164167830a512a02dc4c700b604120acc1db002a0a340974157898611040824129883e108c1df4105820a301c09481dd02522e2c0ab8079025205644168c2082b321ec094415790de308a08cc0291eaa021407041058232308c094815707ce0564082807882af055c5e8415990c204a20abc1591156055a0acc12902b21884369807882af046461181571715056608c8c2282af3a6c09a8765273e45fa08fc23b25e608e48ef4119823201e41f58129020b0f1c20a8105125104664398128820b210c6104101839a3e82061c5f92d3d02e60b4816f033d024696b91e52e21020e080809104ca5174082834f0106451c080809104ca02e402d803d2926164406181552422450c0d28db5004a046408f845b08b21a6cb6581e3024e1e2469180fb05a2079421082b0823f055493f878903c504661358ee51dde12846e240c38202099405c805b0122164401e834f0106030c90891431b6a044c01b80288227116ca88845881870d3c04181050226451a05cc105069e020c8a381290226060410f834f0172020c0828241184604a473a836d10e60e341c780c318d235546b0861b0231030e1b680c3068a244446f957f1715030e1ca82e718ca030c69c4113908e01e2082c0910d961b240c44101869e020c13195410572024497c8d1e81fb1e0409740b9884a024443280b903c2219c0aa40b98672219c0db4091869e03f404881db0351024607e8873069e02e489780fd0106038404889b70572099488e84c90d9606ac407881b13ae00ac2228078812302e415c8265223a1324048834f225e1b2c0418697134606ac0d4856502be090c014826c81230d3c8978265261a21dc34b834f225e4b4c0d4856528e652dc080809081fb02e415c8265223a13241a7912f010645b407e812f261a1d5c0828127029e056498792b5103632e2082c0db035204d4a3994b7174a04ea07ec34f045a00540d440b984ca0d3c10f818106da03f408284c7022602e43c380fd04ca04142638113069e087c0c0836d17ee308c0c781dd043200ba08cc3c90ea5044e1328105098e03f443381288173062c0d1821901710416132834f0106098ca7094d10eee06a4ac795410eb606cc0af843103b612fc00a800f025e10cc3c083bb1992073c6e640fd84ca0d3c23e805b04c61d6a048c4050bb6024207ad59513c5038e2ff83c7082a4bc4494879711a226fc6db40d18bfe033621a82828187186c3a940bb87920f4c08840b7825e02a6054812d10f25292054c20d025902960d08ec1018d01760aa818680b709a413b827505023ca201dc1df0075015645c8ff8807721fc02d828700aa1a141ec803b07f6049c1c282db08220d5a02dc1d90076017414287cd03fe016c097405d8fd600ea02dc1fb027a0d044bb4049a0f21db483d403b884a21fc0ef800f03b200ec9ad812d03f604bc0ff870f10d204f41a58ac28077012402a8423007500a630184cf005101561ff811e8077012401d807880930b44924403b8152005c2ef8009016e01541ff8d3300b6397410b8e5d07fe0b6c69981df001e076439f8055081a053c02483dd014a0134381877b0ff212c408792f700ba21a4110803b0d9e2fbc0b580d0807704bc7fc87730075016e05480170bbe02dc0ef800f03b21cfc02a814b05ae0d9c0c080c304e2016c20184fb02f6111c22994210abe07d43e5829f01c602ec0ba830680b709c4381877b0ff247ac14f805b041e0412061c217222209e43fc84fa816f0ffc1438685016e34cc87f82af0d32202412840a981520bc401380e700f102a605a81df03b21cfc1ff805506c60d9411782d705a206047a883bf1a6620d4003841101760e7c40b80a9252e064c08740bb830646340b340a989620a6c0fd405587fe066c1eb82eb06fa077c00781f702ca02ec3b5842f05de08dc02a82d101521e5c991881702fe064c0a68049001203f48dc8d330f92089a02ac0bb0ed608dc0ec81f7155610bc1be82eb07ae0ffc4498dff0f4e015400480f48177077c00781d9033603341af80c30232044c28b8869017502a6117823705d60c9c5ad80a8819b07dc0ef81d906fa0bac1eb83ff29ba055c0fc87f1100647c48be9213064e021416d86ff101a202c0ea869f019907e6175837d03b207dcaae87f123e107de1eb82eb1be20f5c1be82eb065222241ff876b046e201c16f417fa8920412066c4c50199030e147887f05d610bc0ef81d907ae030c0bf870f03f223ba061c2eb085e077c1eb88691be2059428b81f701850a3e0ef8284819f0054067428da8e601e2112c0c101a60fd406340c187d60f9c060415580f208940aa81b12ba20e4c0cf415582aa05a2112c12d10ea5294106812d01b607640bc81250cde05540b4801500f20514097808906de0b9c186819e841b003c06d41eb801e092a0aac155003a036c0dbc015025d05560aa8491049505561258015024a055403c812f156a))) (q (ReplayFast.packedGroup 6 0x15f42bd8fd8804b3f4c2c7857f20c1002e0d98028800f01e4016800700b236d4046869f0d960114039814f01960094897800b010e1e440fe80ef0bbe13d4888809704b6238404c853d02b6057c410874b022a03142b580c9179e28bc5c48c1301a23052064c0c900d22f22064c6db03e254ec5ee8b8303e62f7a062cbc517b607c460840998a0e49fa016c00700b236d4046869f0d960114039814f010e1e44015802d00f2177c279853f0bd6141c27a8096805b1b2c34f802b000e01646da808d008a01cc0a78025225e1784277802d08bd01ce012912f011a002c00380591b6a01cc36580870f221a7c06d861f0132477c22f80c50a26178437c802b05e6135c01380c922f20d7428082a504390326179869f00b2117c57c87b70c6a087498b835b054903163c080491659026600580db004a0264062886729990316005887d01b5026604c800b01b6187c34f805923b6001c6da8073004a44bc04686cb010e19a437b86ff27da001c11f82f102be04a408a81e08133002c06d861f0d3e01648ed80071b6a01cc012912f011a040c365808708be026437f86fd27da158429c802701920da424e80f8813300ac29b92dc804b0234005800700b21a7c01280791b6a1b2c022808709ea053c0dc80db004e187c6e6853f0ce2477a012c08d0016001c02c8db50d3e1b2c02280870f22031416882d5004a026406d8015029e01e407780e703ca44441eb87b28133001c34f80590f2236d404680c523b6187c04c83af08bd026630f869f00b2001c6da807309561e44081808d045e031416886cb008a021ca2e91d307da00a43c9853f0252177ca96893f03c10096003869f00b21e446da800b011a031416a86cb008a009404c814f01b62cb430f888303ae078204cc079004a001c34f80590f2236d4039800b011a031416a82d1088608d404c81170bb2187c0b1812f05ea292208bd27f01f714fc1f64099810e177c06d8b2d110651cc0f04025800e01643c88db50206023411780c50a0e009404c927f0b22364204cc00700b236d434f800b011a1b2c022814f064a0262012c0070d3e01643c88db50206002c046822f018a0b5416886cb008a021c012930d165900960038159029e45140d283bf004a0aa407d40c580f2025e0248170811b023434f8059000e36d400582d7012e0b3c0d5931f25aa1b2c062802a8093478c0e78048818b04cc093853f013300a406d4097811a0b4c0d5931f000e01646da869f0d96011495a84f1026a4b2c3c481330a7e0584033837b22220f5c0f0408d800e01646da807308da06ac04b8703000e1a7c02c87911b6a040c039800b263e023489780ff0d96021c0fe92cb0132046c09280270a7e019c015968b022e444437d88e1018a30445dc8bcf1c3a304a062c3c7018a2f6c5d98bdd0a9e2e0a062c5fd1782048c5c04099800e01646da869f0f22040c039825d001606ac98f808d0d964b2c04b84ab010e087c04c8025274615043c5882a8133036c07f8027026e14fc03381dd022e2cbc58c8b1b27722c8204bc0070d3e01643c88db5020601cc00581ab263e0234365808725964bcc05f8149004e019c8fa408d89b211f412286cb008a180c278850b0f0204bc8f1809901f901be2c885931b99002e03c800700b236d404b9111003a00a400380591b6a01cc34f86cb008a002c04b9111027604e423e8103048a1e440fe83250e0603140a882ed02be14fc285968b00561bec09481e1038204d4897833100de2f1460885fd17b501be39e80fd028201bc0468fd5240222a2062c0070d3e01646da86cb008a002c09d8087004e04ac003869f00b236d43658045001604ec0438027018a025c888813903c20f5cb3c88e1274e070c89740fd9e2a3c643b78f1c812f001c02c8db50d3e1b2c022800b027604e4043879101fa031404b832516f20aac3c983bf2cf2090c0f040fd9b6a1b2c022813b010e009c03380978276142c79e85090052373409781cf23c61cf40a08f18801704e402c8db50d96021c34f8007001602fc013807909e6501c96580678a7e142c4ad400b800e01646da807308fa040c122869f0d9601143c881cd0016025c03c400b800e01646da80730336001c02c8db500e63df40058fd500ce1a7c36580451e2a03f408184ab065a1e440e6847d048a4c7c93f818f0db226744cf911f1162071c96d85750afe3ebc9d2906c831f001c02c8db50d3e1b2c022800b031e1e440e681cf0346007444081ae834701643c88db5000e1a7c36580450016063c0e681cf263e021c10e87ff05520a8c0db40fd80b236d4003869f0d9601143c881cd031e187c07e8507039d025e04b813f0345073e8f1876f0ee242020e6cf811e3204fc83241b78a0e06bc93f9679045106be09c86cb010e141c0f0824303ad06ae00380591b6a01cc0cdc44300f1063e27a807882e31e048ef812e81fb141c07e400b820601646da80070d3e1b2c022807309560cb423e82450f22002c78a8f19012e117c2a181bf12e2267c36c87690ede1dc478e8f1b0dee0ab439b409789b213d40cd8f1a8017040c12e80591b6a001c34f86cb008a01cc255832d027211f41228791001641947be805f031e3ebc96d88af1162447c4cf81bf038e1b642a1854d0aea4c7c95a906b09e613bc8f1850721dd002e081825d00b236d4003869f0d96011403984ab065a) (q (ReplayFast.packedGroup 6 0x25c44cf896b13824004353867b0d46532c036c331048a0d1a035c0031e0e00047fb80631ff2063c0068fc1037e25b44078ff900063c1c0008ff7031e01e4894817d1fe2110c7a4945d1861018e0008ff700063c1c032803f1fe6000c78380011fee12b47f8803900da3ffc020854300e9010618d817a807f000c783800d1f8201840008ff7037215f410881c7200225ac8cd820f0d52204c7fc400d80063c1c00680011fee01047f884c1020900360008ff700063c1c0208ff1020a3fd401c803f1e8213840a0800d00d635fa006c00d048a000c783805f1ed6018c7f080411fea00fc7a081411e7e036c8ab8078807f00047fb80031e0e01047f88105007200fc03ac1bf12da44a40e98214807f000401f8ff6801b00047fb80031e0e01047f881051fea01d47a0800d115e447c01f81be801b00047fb80031e0e01047f88105010a3fd403a8f410072506409c813f1ed6072c285800d23ce3ff47ce82bb0a9606fc4b6896b2252269c80682150c9a192c290874880eb0414270814100df5064035c8ad12c2079a020c0031e0e00047fb806500063c1c0208ff9095a3fcc0008ff70422202c800406583863fd2020c0031e0e00047fb86cd008209149b6825922923fbc80092d304223fca020c06b00f201bc4cf804100c901be035807500063c1c0008ff7031e01e422186cd03da391ca6581f50cf619e47ff8ffb098e01bc27684f11fea43bc283805480eb000c00086cd0d561a9c7f09001010609ec8a4404180063c1c0008ff7031e110c01a803300823e72032c963116201e426c80031e0e00047fb818f0d9a006c02f8f6b00ea01947f940758a1607f2035c6cd0006000401e4041a4b63d02001c217000612bc7f984bb1ff21aa4020800100ea3fda01fc5430a96496c7ce40039fe2010410b80011fee00fc7a0806b1fe6000c03ac07501ba251a03ac04103f2085a001c001042e3fc401f8f4100d612fc7f986b71fc2099c93982272ada000a035c21700d611b4001406b80e2085c25a8ff9016201aa038c07b252d01ae020821700023fdc122891301ba267201fcff1039201047fa821700023fdc01f84e100d63dac03a80bf0a963e742b9824500e212d47fc8811225226640fa961100a901c67f881c900d63dac03a80011fee085c020803f1fea138405f854b1f3a15cc1228ff3097e09bc1338fef1fc201c435b820f129623dc93191c9130a0cc415d88eb1f8102fe05f81c480d73fd427080cb0082085c07f924300d6065400141c980823fd410b81390392052c0a68f6b1e821384035819588da3fca035c06b045207da06ed11f038d01062ba81c9008102fe88a8214808315d40018ff5042e01047f984b5095e142c7fc8ff11ffa015433e86a5032a08647a0899b017e258406e84d92b8d010610b80011fee15ec2be90011f8208b4122823306be01047f088f500e21adc10f423380023fdc2be8fc10aea49f4001422d80023fdc2be8fc10aea000cac79212842f00047fb82171fe606ac7fa42179fea00047fb81ed1c8e02340b88ff113fa3fe20fecff500aa03720b1ccef26d9043e4598d7e812b1aa404a404186620d7c0204095838e2d84107406d8a923f1c88a81be8083498c7f040218dee01b2000c64900823fc401080011fe612cc783803910463fe47fa8095133244a40e9919081631a942858ffc812b02c404a80011fe6208c7fc80411fe219f47fa80210a1622e47fe86a5042d02c67b5802110463fe40208ff100023fcc2598f07012a3fd40e9843e812b00840008ff309663c1c4118ff904b2209c7f7400180823fc47fa882308c2055c0588003000202544248f40812b00044118ff909c2025448c88b902c502564118ff9102224d48cd86a900423f8403881fc8003208c7fc86a900420914087822d133244a40fe88111e8200048c884d9012908b6122882329ae3fe2087c949133e535a058c5bd0041010601088231ff212e478388271fde09ec12c810e8043208c7fc80211e0e05fc7fa402180823fbc4118ff903da391c7fa81cf035e3fc47f99237009a1e34980807b1ffe02c47f090010f0a0914010847b0006215c32b85091932116a010c8231ff21aac2ba858d1f8200841a192ac8083208c7fc8e4706da3fd40e781af1fe23fcc91b804d260201ec7ff80b120021e1412282730d4e447436591650aea01147e0869706763fec3ee877112ea0102114c95d03cd089e35786b71ffa24647f042238fea5b8c69240cf90f204b205bc00f019e02da110c9a1269a4d640ab421f929207f2036c6c100d9044e0268112843311f4368421788fa1b520f3c47d03cd071e23e81c6842b11f421e41c588fa07120dfc47d037d083e23e846a83fb11f423441f988fa46720fbc47d08cd07d623e86d881bb11f406e4105893604120f9c4990209023e047810483e3149c08241eb892e04120e7c4950209070e25081048373123c08241b7891a04120d7c489020906ae2438104834b120c08241a3890204120cdc47f0209063e252810482ff128c0824171893e0412045c6070115058e244817e826f12940df404580fa011208bc14713e104560ed815480ff1de403f41038cd20ec207cc691044503260ed8014818b21cc0f5405780ae116c95185570d29026603e85ac812f03bc4be8952811b124c082407390ce055443481e480b31f8c6e9402d8b1e) (ReplayFast.packedGroup 6 0x46f47d080532e110016002905520c607ac78b40638c0e01e200dc1e5012204b412581590182092c2008845033a065c2ff8079024a0554316941b1eaa177c802801b095e201427d405180a22ee2030c1d90495002e440815300c2002c0a280631ad607fa031c88100c2054c00581451d82278c86888d110ea04b40ec8ac30e060f542ff8079049606f40dd80cb202e02e2005c88110ea04b4030815310fe0fe4041800b00c607fc064862d1d36075c0f780ff0bfe0f54a5c89e31bde0192031c1c110fe020c4408875025a01840f1815d027200ec06881ee8017025c43d809703be077403c8603099e02c44e2921300c6057c11d82230016263c41c87348163025c03c861f03be07743018fa123be069c36181b302be00a428a93ed00fa1d9c74780630445025e43a8153010601e409680970362032406d81cb0496042c0b481fb051201d405881ef050e47741cd87630e6604a2058d5d1033e060405f80b1028902fe17394b901ea0d22058c0790c0e10e422880f12265025e0ae8083035207fc0f18139007607bc068807480cb020c06d806503f60f6430b94b921b2278c13e90d112162b0a032c0d700c9018e03c83fb050e025c0318732812f077c03c861f03ba025c014815f034e484c7aa40978c3e17940d992130231020e03a8083012e21cc0974097989204bc03c88f11821025609a871c810704bc43d809503ba020a04ac05510de04ba048c84d00e9021661e8bc1187e0fbc606408380f22e544168c4880eb0154433806080e72f3c5d98bdd07de2f6a030c06100aa01cc0fd81ff10ba04b4432812f10d2153c0bc407380aa01840f4938b00ea2194097813903de217409681ff00e6054c30c815d10d2109c0bc407583de217409681ff01b6092c0b483cf00e6054c30c8a8b10d205e2030c055003b20d403c81b10c5e01d442e941d10ce018409681ef01b621a40bc8915003a24a40b488d121a246ec0cf891f0286422a03ac07510ce07ea03ac86710ca018406d885d021604b2030c01510ca04ba02ac08300aa2e6409a8bdf00c2305403c813d00ea32a46264083812a02146258075189a04f403c808300da2cc402a8b990c46180c20081d7033a065c94c8bc90ffe03c46fb4083827a02540428c4b010601b45988061182a02445f98375176221cc62692992b2a2f2449487f7122a2f7a048c055173204f43118091012a19bc0eb808306da01e41758100812b018460a806d166202146258083180a379c1f2837317620314626929901c62f22048c061182a0214041836d00aa2e640d8813d00f20eac1d08401080a379c04a8603047a0e4c048409580c23054042808300aa2e642008de7180a03146268373176210141f1806d00f204f4301823d01c6047a042c87d0279020e0308c15027a01545cc8079010a2f2420b892911a20254626873107be474c2aa8082812b018460a813d158201e2042c06d1662018460a813d010a21dc9ff8c4c810b312c0368b31027a4a644398c4c80db01545cc81db027901560308c15027a02145e4806d0306313409c8079108624a448a805480db0704036405580aa2f7a042c061182a01d462680850a9e312a042c08517be018460a8075189a04f403c885b0b0d021609e807900c207040ba81e08107030c61c407590e604f2036c06103c101ae26795011ce22b12032c27f1a8d018e3b191590d750186440813c80ab01e43018b3101de01540a7861f099e19947478f550b3e144c3b1809680ab049c5984019870e1fdc081822f0032572465686e116f1014606b8b20801f21cc00780508083097c2c0857f0af63f6a01fc133005203ec35d40398c92016a019c4f50efe00f2010d197122e4b5a00dc13b029e036a006c00d038606e482d400d9e2606ac78a4005800a070c0829052800b3c440468f148007000c78380011fee00347e0806100423fbc01f8ff904f6063c0028331066e3f849588ff30afa0252002c0031e0e00847f7803f1ff209640008ff7031e00347e08061000a006c0068fc1007e3fe40108fef115243749168fe100063c1c0008ff7031e22bc88f81c70afa3fcc13d89a125620964458899f03ea01047fa803d0ee201547fd875d0d2e0752002c0031e0e00847f7803f1ff209640008ff7031e00347e08061000a00cc01c8f411fe2018c7fa8065026e150c95a8ffb0ee207d44cb899d133e23248b588b1031a0de41bb9419078604fc091406580c2063c031857904b225ac4b988c91166246c0c6941906f20ddc09f948c80c74a9c0e3404180063c1c0108fef007e3fe412c80011fee063c0068fc100c240047a4833b038e25ac4b988c911660644002801a807f00847f780031e0e00347e0806100023fdc40590011e92084419d8ff3007e071c256896b12e63fc47fa90dd119222cc01c824d193606446bf8fe11f3a05440a0813f010e3d047b5804f09b900fe0018f07000201947fb402180063c1c0008ff700ca20940018f0700823e7401a803f1fe600347e0806100023fdc7fc82091fe23fd40358f4900c6006c45788b1223e267c0df81f50a9a1dc402a8fff00423fea035c0031e0e01047ce8035007e3fcc0068fc100c200047fb81c712d625cc46488b3281a01b400d4041901e0102031c24502c50106035854300c600fc7f9807500823ffa03ac0031e0e00047fb8ff9031e00347e08f49038e)))) (q (q (ReplayFast.packedGroup 6 0x259203fc00b03be04e43b890631faa3c547be8faf00be00d46bf88af223e21cc0e380a3078e15fc03f4065801601e48e9804b0c064b5c00f84ab0292019201cc00b00f2021438182010c063a3c899809f003e053c2858038814b00dc05d409f8016027c0a58fa0813f1b0c0224085801601e400f84f50c920082016c00b0c3e0fb4232841c8043053401e401f801601e401688230042187c267812700e6027c8de801f096a12b43c480eb0d1a022432f800b01da180c04285de8147304c0b98bb8810b02d48f64021801601e401680e70c061da404284cf024e1d744398817104a202c8de80210dce0fb44eb80a30f1203b407785df067a08c496b82712d061edc10e4085805a01e4039c0b1001500b600580bf00f21ae43018073005a3e84090814b02922c3c74792f300fa0292016c00b096a11c428584ad029e03ac2ef868d011233340d9802c80e7002c03c84cf0ed202fc0ed86b9018a180c09c886700ea21cc412880b199a03cc96b804b23a6014cb41807302920ef48de911d2dca02141b388290c2e2e1c5fa8a29084e300a05fc00b018a01e43018769017e031c0ed86bb23be1af409087a30296052401b8b0f25e600a443980750a7603cc5bc80730e8641a483981c31e39031e05f807900161aec8ef85bb0f4503160ef800a817f01e400586bb23be12b40a49156817706649be40b78016180c89981471f4102960168ccc814321f4005409f8016049c073809f1f4202fc0a7409d83b6002a04bc649001502263468558807701e4011d157001500562df800a802301ec03b821a8017002c011812f0022033c10680db025a05740ff80750bfe005401d80cd03dd002e044800b0029022603a8145012e02240fd4097819e083409685ff07aa01e400881ff004604bc06d870f02da2db408e81ee8113033c106812d0bfe0f5403a801103fe008c00a812f01b602243818b6d0e7e1d0c9ad81ee811301e406780db002a0a4c106812d0142008c0978011019e05740ff8075050607ba02ec0030492091c1298f0a804721fc00a401b807a3f0c9b6401583ca004606780db03b205e406780db03b2006c008820b038202dc2ff83d501220564112802301c602242078413053a24a43cb88d123b20594413859b019e036c0ac801103b2032c381801b0416038c072832b208e3f0c271822109f60362008c0cf01b6070405b8091027a00541ea81550021005606780db002a04bc37581d90122070405b80970f021c0c9dd805c812f033c06d8015025e1bac071838d03b2006c0ac873f012e0e740884097819e036c0ec809100ba033c06d81d902b2034c13f801b0342025c0e080b707aa0244112882f13c6279c453890706660b1a04bc0cf01b6005409786eb01c60e3400d81c1016e0f54048815903b20894011882f1032203404487031bfa031439f809701a6068402e811113c6279c13f8907114e4fec8274097819e036c00a812f0dd6022438180c50046038c40681c1016e0f54048815903b20894209892911a247640b290db012e1edc1c84097819e036c0e080b70bfe02440ac81d9044a103c0658023024a055443685c48113033c06d809102b2076411281c1016e2b0c12789d1218a0172011c0cf01b6076406780db012201b400d8023028a3b040aa815280bb006c0d080c71d820172011c0cf01b6070405b802307aa02440ac822506da27ac451841302f1008e06780db002a04bc00d81590112008c04b912f00b602740a58312812f008c04480cf01b6038c0ec8091038202dc1398205017604f40aa81790023024400d801100fe054a011c0890122033c06d815901c60764112801b038202dc1ea80f501ee0394011902d02aa035404b859b13c624a420980a481cb03940aa810c81ef44bc9ac805a81eb033c06d81d90036082a072c0cf01b6006c0e080b707aa07640488109020e03dc3eb807e8113033c06d81d90036039410590472092033c06d8015025e1ba40d581c3011a3c3c06780db002a04bc07180e50dd21dfc40586dd01121edc07a900f029a24b207ad3e924364212044c6cd019e036c0448115244d039606780db002a1bac09740d58036033c06d8159030e081c06a94290219038e06780db002a04bc0ec801b10ca05e40aa816a819f529409c800b02aa078a035c1db0b7211b455a8131026a072c03580c101d6474c11d80531c25030629e86b28153063c0b88f14814f3c6483281c320dd022684680f92109018603080891dc6063c6dd4089838605c46e14061818236fa00dc0910036373c0058079014e51cc0538871025a07bc053801b10e201840bc8089049606b411284151252249c8628dcf13ee04f40b481fb0c2e2154316827f0e7e4a34180870301150226053808900350186053801b294a036c03c8449138e181c39580ef1322368c97a892d070e10e4109401b80c2006c053c0e5025d01fe30b83eb217e4e3a030c1550015006e00d80a700fd006e030807f1076006c0bc407f815204e4067807e8153036c0c4812c80ff092c0b481790152067c048813d0f4217dcb3f402d8cda1df4430807f221a03bc33284470052053c29f840a804b209c407802d0049037630192f481a3133c03c40c989e6222a062c781009204ba061c64920e1030676f817f1dd902fe23885de8173170c26040b1824e477a04bcf7322b6059c99d406582ae) (q (ReplayFast.packedGroup 6 0xf1c40e89290002030c5d7401f80f200045ce401b80de0052008c009104a006c04b805b01660e3c008802f00d6013405680770049004600488250036025c02d806b009a0044056401b8012034400d851b00f6402c05180788037025c4128020802f304c3878bb8802b0784004c0a1003d001e41b853f0051000e0268044800309140048015002e00cc0008471012e0082000c03f003e00541228009006600f4222846f000e000c014801b0a7e00ac0af84ab0002005c8168425007e111c23689f726da012c7e2831921f62de4033828b11d2203c1c0804f0076020c0e6813f0ee23c6a00dc009002a0914019803d0956000400b8447004e011c074801a808f00540048245006600f422380270956000400b902d084a011c0258e1303c1013e831829720d9011e08d814e807f00540048245006600f42558017000200fc395801a807f091401a8009002a00cc01e8001002e111c2678031000611bc222803f231e001c014878f13ae009c22180dd26d900fe05e83910f0100f604b82450012005400b80218152029a00bc07b261500560048031048a44cc03880c5048a02dc06d800900021af43bf8825103e12d402e40098062091405a80bb002a036c8998009122e212405c4015812e02d4122801502960134a8d40158062005c05d80b50002091402d877d102e1a4435c86f100fa02440248825002a111c01f8ccd00ba4bcca198fc501ba05240f0804f03a204c40464017836606d4049870301b600c49798053004e133c04081b100920782004c0b5006244cc42481568003091406480870002000e0d980090bbe0382000c24501920084043930b1342133c0188001000601cc3c485df002e1d74222802c800f01f422280368007001c12280c90d96000c4d093251d360782003c2450192021c010930b00062094003819280030914064808700424c2c0018825000e26842678031095600042c480ae804309140648031010e000c4129133012e4a5c01e400181360002001c2450192000c01080338142465a010c2450006032401880db226602246d78029008e025c346802101924ac44d083ff010e00cc405800f0092018c0f08095016215743fc896f1c25018e0af816106c9011e06d868d006244cc06489a10d96021c06980730bbe1bc4411853f0cbd00860648087006212d4985818b2266177c0594003848a001c06480870062000c9859133008e02ac01880c9010e4c2c89980471b020082003c0c9000e02da001c0630006094c12a8f1880c7018c00140c9816a246405d4063ab563c3a021c0630085031604b803c813b030c4f1404f809e02741a640a981523c5c0bf9062816f036c8af8022815f447405a82d70175027e0ad8aa32386013c011409d954600a2040c121019901866e6845e808b02dc805802280772c7c02a8b2f13562c8200bc0450076005c0268d6300f202c44ff80b4808b005c01d804501b2053402680c50076005c02283bd01b1011600b803b009a0204030809d006e01e404f8a0502ee013422780d5008a37fc8a14061802e00ec0268060810314d45514061815e05340624017802e018404080370cea01e2030c079002e02c4030877d003d018601d8017029e020401a928100c2115c00f40818076005c0a7803700a64c849519683016a02c432d806100523414277803508ee032200bc14901c6020400480350a0a037c03c8031014a031400b80370bd6590423a816f003d037e0718505006a0524040800900c600dc2f5853901be01e2071c14900f2016c05d80e30149015e01a805681c702443c48ccc8077007c03c803b00621dfc96b403b807a053401d408d87b60612035c08d00d503767e1931f01d20372046c08d02e2038a046c0e50356023484b40e5a13e068c85540e380d606dc0f9909281ab00c40da90fc808b03541b086c7008901ae035909d212a06bc853406b80d642a40d290b280d7066c0e790b0801701ac00540c18182002a06ec0dd0015036e075800a817302e400540d98226002a06ad0b9001500fe01f800a81a705d400540cfa03e002a066d1bd001500a6014800a819708f400540c7905a002a062cc830015030e421800a817f211c00540bb8d76002a05acfa1001502c68ef800a814b474c00540a3a256002a04fc61d001502162dc800a80ff21dc005406f9106002a036c87b00150196437800a80bf077400540499102002a01cc647001500d6321800a8063180c005401f8106002c00f80790c0600d403986bb23be05240a59133007211bc255804904ae00c4003838704f501260058079003e00d48ef814b0d7600e4237860302923a3c08d80812266111c0138049161e187c03e8dcd00ce03f40ad84ab09b204e4025806f20d2418c8328faf205246fc3a180748097091400d4039801601e4301803523be007c0a4913302961aec0408b0f00921da401c80a701fa05fc0c790628073002c03c84cf0c3e180c05288c7001601e4228801708f65904014800f148608aa01ac00b00f200e48e9814d001600e401a8649003e029c025877120c6063c78a404b80163c6c83381c3018500d600580790072474c07680cb0096180c96b801f09b204e4221844500ca131c0a486c308e201f42ef81b300522a8c0af853f0cda0fb4036803500fe3c6c833806f048a268400d40358272419478c8f811f66079c02f8035021e) (ReplayFast.packedGroup 4 0x25c00a806908da019c02581cb026204ac060802710163892034c01500be01a401780750032003c01ec079182600f45e74069802a017c017800f078e006403a861727262964494807901862f72033d4310396012a032c3eb2726185c91d406184fe1d0c862890529722144165802f0f9a03fc04289ca808301042ce802e806b00d40304051806a137a004c00900a1018e0049518802707c40094059806a016202ec08f00250156050822a809f0284065404d814201a2025c0a105ed012601a8de0805f002401740478012146a022c0a123d500fe6f580128077035c009402d81421cd200cc0a1010500560248014802701e4048803f0026003c004803b165e030c4948019001602fa00cc009122a2c6a009c055014200d40048b2900762cb41f58617007e004c1e38a59005a04d4946873f10aa27ac451953b1631004e01f80a100122ca430b803b00022cb41e38a59162e002458d8007817e04d474d80190026001a016c0091635001e01a8009251a1d8c3ae84cf0a1e00c423887ff01c2001c0168b79088a036a01fc009258e00ea01ec09d297100ee0048b2100ca002402f805500da2cbc0638b14804b2864011401f812e445a00dc01b1759001e0d980068037007c03c94730035007e00d805f00f201fc00f8025005700045d1402580f2))) (q (q (ReplayFast.packedGroup 3 0xf8403a80190e7a002401d804c800701e40088015012e06c40008003000a008440588170d22015c00c801320c6411c7d78f1520da41ac2a6800d11da01741848785006640a410182611fe9007604b801500be009c00e80790032000c0098025009e072c01480bb1ce20102014c09700421af43d1805916f1009601b801d007201e40128003036200a4267805f003201d404b80db25e6011c0108053002606c436696f90d7a010c29c802f2dca014419186170e7e0f8c39d404781b6000c05a805b01165be2012c1b1099e00a4024809f02b6155c0788321009e033a001c003008e0092001c0b50262000c6b140278122) (ReplayFast.packedGroup 2 0xf1c03240038032304c5dc8017007d000600a801d000601e403a805f0032002c017800f007a001402f800b005e00041e383eb197e0194493873f0162018c08b801f1736006c0308b9c800b017c00580910062003c0d880a500463a3c3208045009e00b402a844700fa02ec0e883210df600d42568161077e)) (q (ReplayFast.packedGroup 1 0x2c4007800b08de1cfc3ae802f0006001c015800500ea01941e183c917e1001637280988007005402f8001017e002c017813501621cfc00780750006) (ReplayFast.packedGroup 0 0xf200540008405026a017c0d880bf016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41114 : (runProg 6 (evenMask 217) (s41114,get4 s41114 0) p41114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h103 h104 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3051,(R (R Z7510 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z906,Z4016,Z906,Z906⟩,⟨(R u93 Z1591 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2356 109),(R Z6140 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u128 (R u124 Z3309 124) 128),(R (R Z7678 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),Z4232,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1820,Z5313,Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z302,Z3531,Z302,Z302⟩,⟨Z1316,Z4676,Z1316,Z1316⟩,⟨(R Z1976 u104 104),Z5463,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,(R (R Z6736 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,⟨(R u124 Z1443 124),(R (R Z4922 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7112 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3094 124),Z7555,(R u65 Z26 65)⟩,⟨Z941,(R (R Z4068 u12 12) u76 76),Z941,Z941⟩,⟨(R u80 Z1644 80),(R (R Z5019 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z177,Z3337,(R Z7743 u104 104),Z177⟩,⟨(R Z1119 u24 24),Z4306,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z5347,Z1836,Z1836⟩,⟨Z2574,(R (R Z6488 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z333 103),Z3594,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1352,(R (R Z4740 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2046,Z5537,Z2046,Z2046⟩,⟨Z2770,(R Z6840 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z557,Z3800,Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z5846,Z2241,Z2241⟩,⟨Z2965,Z7209,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3182 u64 64),Z7612,(R u1 Z43 1)⟩,⟨Z986,(R (R Z4087 u12 12) u76 76),Z986,Z986⟩,⟨Z1736,(R (R Z5046 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u80 Z2468 80),Z6288,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3395,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,Z4418,Z1164,Z1164⟩,⟨(R Z1866 u104 104),Z5377,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,Z3642,Z366,Z366⟩,⟨Z1378,Z4794,Z1378,Z1378⟩,⟨Z2133,Z5611,Z2133,Z2133⟩,⟨Z2792,(R (R Z6947 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z724,Z3850,Z724,Z724⟩,⟨Z1500,(R (R Z4960 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u124 Z2282 124),Z6004,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z2988 124),(R (R Z7308 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u128 Z3293 128),(R (R Z7658 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1019,(R (R Z4107 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3488,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1198 u88 88),Z4550,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨(R u124 Z2663 124),(R Z6604 u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3691,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z4853,Z1407,Z1407⟩,⟨Z2179,Z5670,Z2179,Z2179⟩,⟨Z2831,(R (R Z7041 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z3881,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R Z4979 u12 12) u76 76),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2322 109),Z6062,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3026 124),(R (R Z7489 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3082 124),Z7522,(R u1 Z8 1)⟩,⟨Z922,Z4046,Z922,Z922⟩,⟨(R u93 Z1595 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2361 109),Z6182,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z141,Z3318,Z7690,Z141⟩,⟨(R u93 Z1076 93),Z4250,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5318,Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3559,Z308,Z308⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨(R u103 Z2021 103),Z5472,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2743,Z6799,Z2743,Z2743⟩⟩,⟨⟨Z531,Z3764,Z531,Z531⟩,⟨Z1450,(R (R Z4926 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2220,Z5774,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z7130,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3098 124),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u65 Z30 65)⟩,⟨Z959,(R (R Z4073 u12 12) u76 76),Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z186,Z3351,(R Z7769 u104 104),Z186⟩,⟨Z1138,Z4322,Z1138,Z1138⟩,⟨Z1844,Z5357,Z1844,Z1844⟩,⟨(R u49 Z2578 49),Z6508,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3615,Z340,Z340⟩,⟨Z1356,(R (R Z4745 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2050,Z5557,Z2050,Z2050⟩,⟨Z2775,Z6849,Z2775,Z2775⟩⟩,⟨⟨(R Z561 u76 76),Z3820,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,Z5865,Z2253,Z2253⟩,⟨(R Z2970 u60 60),Z7216,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3200 128),(R (R Z7636 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z992,(R (R Z4095 u12 12) u76 76),Z992,Z992⟩,⟨Z1752,(R (R Z5052 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z6356 u24 24) u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z244,Z3422,Z244,Z244⟩,⟨(R Z1171 u24 24),Z4462,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u104 104),Z5383,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3649,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1383,Z4806,Z1383,Z1383⟩,⟨Z2150,Z5616,Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z6953,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3857,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2300 45),Z6020,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,Z7316,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 (R u124 Z3297 124) 128),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u1 Z100 1)⟩,⟨Z1029,(R (R Z4115 u12 12) u76 76),Z1029,Z1029⟩,⟨(R Z1788 u39 39),Z5248,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3495,Z283,Z283⟩,⟨Z1278,Z4576,Z1278,Z1278⟩,⟨Z1946,Z5433,Z1946,Z1946⟩,⟨(R u124 Z2671 124),(R Z6620 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u14 Z466 14),Z3716,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1411,Z4861,Z1411,Z1411⟩,⟨Z2183,Z5696,Z2183,Z2183⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3885,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),(R Z6072 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3031 124),Z7495,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3086 124),Z7529,(R u1 Z18 1)⟩,⟨Z927,(R (R Z4058 u12 12) u76 76),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5008 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6190,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z160,Z3323,Z7730,Z160⟩,⟨Z1091,Z4266,Z1091,Z1091⟩,⟨Z1828,Z5329,Z1828,Z1828⟩,⟨(R u113 Z2551 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3578,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z4731,Z1341,Z1341⟩,⟨(R (R u103 Z2026 103) u104 104),Z5494,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2750,(R (R Z6819 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z536 u12 12),Z3771,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1460 u76 76),(R (R Z4931 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2230,Z5784,Z2230,Z2230⟩,⟨(R u113 Z2934 113),Z7174,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,(R u45 (R u29 Z3121 29) 45),(R (R Z7574 u24 24) u88 88),Z35⟩,⟨Z968,(R (R Z4078 u12 12) u76 76),Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5036 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩⟩,⟨⟨(R Z191 u76 76),Z3357,Z7776,(R Z191 u76 76)⟩,⟨(R Z1143 u88 88),Z4350,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,Z5363,Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z6526,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3619,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,(R (R Z4750 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨Z2780,Z6863,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3827,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4951 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5982 u24 24) u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z2976 124),(R (R Z7231 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3233 u64 64),(R (R Z7643 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z999,(R (R Z4099 u12 12) u76 76),Z999,Z999⟩,⟨Z1756,Z5198,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6366,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3452,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1187,Z4494,Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z5403,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z6576,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z406,Z3665,Z406,Z406⟩,⟨Z1395,Z4815,Z1395,Z1395⟩,⟨Z2159,Z5646,Z2159,Z2159⟩,⟨Z2820,(R (R Z6976 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z758 80),Z3873,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4969 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,(R (R Z7332 u24 24) u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u128 (R u124 Z3301 124) 128),(R (R Z7668 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1036 u88 88),(R (R Z4119 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1798 103),Z5273,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3501,Z292,Z292⟩,⟨(R u93 Z1292 93),Z4596,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5442,Z1967,Z1967⟩,⟨Z2677,Z6640,Z2677,Z2677⟩⟩,⟨⟨(R Z483 u12 12),Z3730,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1415,Z4869,Z1415,Z1415⟩,⟨Z2187,Z5716,Z2187,Z2187⟩,⟨Z2852,Z7089,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3976 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),Z6084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3035 124),(R (R Z7502 u24 24) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u124 Z3090 124) 128),Z7546,(R u65 Z22 65)⟩,⟨Z932,(R (R Z4064 u12 12) u76 76),Z932,Z932⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5014 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6204 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z166 u12 12),Z3327,Z7738,(R Z166 u12 12)⟩,⟨Z1112,Z4276,Z1112,Z1112⟩,⟨Z1832,Z5340,Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,Z3586,Z329,Z329⟩,⟨Z1348,(R (R Z4736 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2041,Z5504,Z2041,Z2041⟩,⟨Z2757,(R (R Z6823 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z551,Z3794,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z5807,Z2237,Z2237⟩,⟨Z2952,Z7186,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 (R u93 Z3151 93) 109),Z7586,(R u1 Z39 1)⟩,⟨Z980,(R (R Z4083 u12 12) u76 76),Z980,Z980⟩,⟨Z1723,(R (R Z5041 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R Z2458 u16 16) u64 64),Z6268,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,(R Z7809 u104 104),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z4374,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,Z5372,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6538 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3635,Z353,Z353⟩,⟨Z1369,Z4782,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z5598,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,(R Z6909 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3843,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2273,Z5996,Z2273,Z2273⟩,⟨(R u124 Z2984 124),Z7246,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3242 128),(R (R Z7649 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z4103 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1760,Z5207,Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6392,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3460,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1194,Z4518,Z1194,Z1194⟩,⟨Z1924,Z5410,Z1924,Z1924⟩,⟨(R Z2653 u60 60),Z6592,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3677,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z4828,Z1402,Z1402⟩,⟨Z2172,Z5663,Z2172,Z2172⟩,⟨(R u103 Z2827 103),(R Z6993 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z811 80),Z3877,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1528 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6052,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3020 u60 60),(R (R Z7341 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3305 128),(R (R Z7673 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),Z4210,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1810 103),Z5305,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3510,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1307,Z4616,Z1307,Z1307⟩,⟨(R Z1972 u104 104),Z5452,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z6680,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3739,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1438 u12 12) u60 60),Z4887,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2196,Z5743,Z2196,Z2196⟩,⟨Z2867,(R (R Z7107 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6116,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3042,(R (R Z7506 u24 24) u88 88),Z3042,Z3042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3079 124) 128),Z7513,(R u1 Z4 1)⟩,⟨Z907,Z4028,Z907,Z907⟩,⟨(R u93 Z1592 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6170,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u128 Z3310 128),(R (R Z7680 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z4240,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z5314,Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z6458 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z303,Z3534,Z303,Z303⟩,⟨Z1317,Z4680,Z1317,Z1317⟩,⟨(R u103 Z2015 103),Z5464,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,Z6741,Z2734,Z2734⟩⟩,⟨⟨Z524,Z3761,Z524,Z524⟩,⟨Z1444,(R (R Z4923 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2210,Z5769,Z2210,Z2210⟩,⟨Z2893,(R (R Z7113 u24 24) u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R u124 Z3095 124) 128),Z7562,(R u65 Z27 65)⟩,⟨Z953,(R (R Z4069 u12 12) u76 76),Z953,Z953⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5020 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2412 109),Z6238,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z179,Z3339,(R Z7745 u104 104),Z179⟩,⟨Z1127,Z4312,Z1127,Z1127⟩,⟨Z1837,Z5350,Z1837,Z1837⟩,⟨Z2575,Z6496,Z2575,Z2575⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨Z1353,(R (R Z4741 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2047,Z5540,Z2047,Z2047⟩,⟨Z2772,Z6841,Z2772,Z2772⟩⟩,⟨⟨Z558,Z3811,Z558,Z558⟩,⟨(R u93 Z1485 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨(R Z2967 u60 60),Z7210,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3183,(R (R Z7633 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z988,(R (R Z4088 u12 12) u76 76),Z988,Z988⟩,⟨Z1749,(R (R Z5047 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6350,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3399,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z4422,Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z5378,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2613 113),Z6548,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3644,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z4795,Z1380,Z1380⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨Z2796,Z6949,Z2796,Z2796⟩⟩,⟨⟨Z741,Z3852,Z741,Z741⟩,⟨(R u29 Z1501 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2285 124),Z6006,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2989,Z7310,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3294 128),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z4108 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1785,Z5234,Z1785,Z1785⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3489,Z270,Z270⟩,⟨(R Z1199 u88 88),Z4556,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,Z5421,Z1940,Z1940⟩,⟨(R u124 Z2665 124),(R Z6606 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z455,Z3694,Z455,Z455⟩,⟨Z1408,Z4855,Z1408,Z1408⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨(R u103 Z2832 103),Z7054,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z3882,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1553,(R (R Z4980 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6064,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3028 124),Z7490,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3083 124) 128),Z7524,(R u1 Z9 1)⟩,⟨Z923,(R (R Z4054 u12 12) u76 76),Z923,Z923⟩,⟨Z1604,(R (R Z5005 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u109 Z2363 109),Z6184,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z147,Z3319,(R Z7697 u104 104),Z147⟩,⟨(R u93 Z1077 93),Z4252,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5320,Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R (R Z6466 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z314,Z3566,Z314,Z314⟩,⟨Z1327,Z4708,Z1327,Z1327⟩,⟨(R u103 Z2022 103),Z5476,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2745,(R (R Z6806 u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z532,Z3765,Z532,Z532⟩,⟨(R u124 Z1452 124),(R (R Z4927 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨(R u113 Z2927 113),(R Z7145 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3102 124),(R (R Z7571 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z960,(R (R Z4074 u12 12) u76 76),Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5025 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6248 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3352,(R Z7770 u104 104),(R Z188 u76 76)⟩,⟨Z1139,Z4326,Z1139,Z1139⟩,⟨Z1846,Z5358,Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z6516,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3616,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,(R (R Z4746 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2051 u39 39),Z5566,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2776,Z6850,Z2776,Z2776⟩⟩,⟨⟨(R Z562 u76 76),Z3821,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u60 60),Z5868,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2972 u60 60),Z7224,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3209,(R (R Z7637 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z993,(R (R Z4096 u12 12) u76 76),Z993,Z993⟩,⟨Z1753,(R (R Z5053 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6358,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3427,Z247,Z247⟩,⟨(R Z1172 u24 24),Z4470,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,Z5385,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z6570 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3651,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1384,Z4808,Z1384,Z1384⟩,⟨Z2151,Z5634,Z2151,Z2151⟩,⟨(R u103 Z2816 103),Z6955,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3861,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2997,Z7317,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u128 Z3298 128),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z1030,(R (R Z4116 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z6418 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3496,Z285,Z285⟩,⟨(R u93 Z1281 93),Z4583,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨(R u124 Z2672 124),(R Z6624 u104 104),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u14 Z476 14),Z3725,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1412,Z4862,Z1412,Z1412⟩,⟨Z2184,Z5698,Z2184,Z2184⟩,⟨Z2841,(R (R Z7083 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z3886,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2328 109),Z6074,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3032 124),Z7498,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3087 124),Z7532,(R u65 Z19 65)⟩,⟨Z929,(R (R Z4061 u12 12) u76 76),Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5010 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2385 45),Z6192,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3324,(R Z7733 u104 104),(R Z163 u12 12)⟩,⟨Z1095,Z4270,Z1095,Z1095⟩,⟨Z1829,Z5336,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3581,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1342,Z4732,Z1342,Z1342⟩,⟨(R (R u103 Z2027 103) u104 104),Z5499,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2751,(R (R Z6820 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z537 u12 12),Z3773,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z5785,Z2233,Z2233⟩,⟨(R u113 Z2939 113),Z7175,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3141 93) 109),(R (R Z7575 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z969,(R (R Z4079 u12 12) u76 76),Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5037 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2440,Z6258,Z2440,Z2440⟩⟩,⟨⟨(R Z192 u76 76),Z3359,(R Z7797 u104 104),(R Z192 u76 76)⟩,⟨(R Z1144 u88 88),Z4354,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,Z5364,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z6528,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3620,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1362,Z4771,Z1362,Z1362⟩,⟨(R u45 Z2084 45),Z5588,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,Z6887,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3829,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2269,(R (R Z5984 u24 24) u88 88),Z2269,Z2269⟩,⟨Z2978,(R (R Z7232 u24 24) u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3234 u64 64),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z4100 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1757,Z5202,Z1757,Z1757⟩,⟨(R u49 Z2499 49),Z6368,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3455,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1191,Z4498,Z1191,Z1191⟩,⟨(R u109 Z1906 109),Z5406,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2650 u60 60),Z6578,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z4822,Z1396,Z1396⟩,⟨Z2164,Z5652,Z2164,Z2164⟩,⟨(R u103 Z2821 103),(R (R Z6977 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z760 80),Z3874,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1509 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6040,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3016,(R (R Z7334 u24 24) u88 88),Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z113,(R u128 (R u124 Z3302 124) 128),(R (R Z7669 u24 24) u88 88),Z113⟩,⟨(R Z1037 u88 88),(R (R Z4120 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1799,Z5275,Z1799,Z1799⟩,⟨(R u113 Z2520 113),Z6432,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3503,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z4602,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z5444,Z1968,Z1968⟩,⟨Z2681,Z6644,Z2681,Z2681⟩⟩,⟨⟨Z495,Z3732,Z495,Z495⟩,⟨Z1418,Z4872,Z1418,Z1418⟩,⟨Z2188,Z5720,Z2188,Z2188⟩,⟨(R (R Z2862 u24 24) u64 64),Z7091,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3984,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6096,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3037,(R (R Z7503 u24 24) u88 88),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u124 Z3091 124) 128),Z7550,(R u65 Z23 65)⟩,⟨Z933,(R (R Z4065 u12 12) u76 76),Z933,Z933⟩,⟨(R u80 Z1638 80),(R (R Z5015 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2398 45),Z6208,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z167 u12 12),Z3328,Z7739,(R Z167 u12 12)⟩,⟨Z1114,Z4278,Z1114,Z1114⟩,⟨Z1833,Z5341,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3587,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1349,(R (R Z4737 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2042,Z5505,Z2042,Z2042⟩,⟨Z2763,(R (R Z6824 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z554,Z3795,Z554,Z554⟩,⟨(R u29 Z1474 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z5809,Z2238,Z2238⟩,⟨Z2953,Z7202,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3158,Z7588,(R u1 Z40 1)⟩,⟨Z983,(R (R Z4084 u12 12) u76 76),Z983,Z983⟩,⟨Z1733,(R (R Z5042 u12 12) u76 76),Z1733,Z1733⟩,⟨(R (R Z2459 u16 16) u64 64),Z6276,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3384,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1860,Z5373,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z6540 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3637,Z354,Z354⟩,⟨Z1370,Z4785,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z5601,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6912,Z2785,Z2785⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3847,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2274 124),(R Z5998 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2985 124),(R Z7265 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z87,Z3263,(R (R (R Z7652 u24 24) u88 88) u104 104),Z87⟩,⟨(R Z1015 u24 24),(R (R Z4104 u12 12) u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1761,Z5208,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6396,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3462,Z263,Z263⟩,⟨(R Z1195 u88 88),Z4520,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1927,Z5411,Z1927,Z1927⟩,⟨(R Z2654 u60 60),Z6594,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3679,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z4829,Z1403,Z1403⟩,⟨Z2175,Z5665,Z2175,Z2175⟩,⟨Z2828,(R Z7011 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z812 80),Z3878,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1531 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3022 u60 60),(R Z7362 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3306 128),(R (R Z7674 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),Z4215,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1815,Z5308,Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3521,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1309,Z4619,Z1309,Z1309⟩,⟨(R Z1973 u104 104),Z5459,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3741,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1439 u12 12) u60 60),Z4896,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2197,Z5746,Z2197,Z2197⟩,⟨(R u128 Z2868 128),(R (R Z7108 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4006,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,(R (R Z7507 u24 24) u88 88),Z3043,Z3043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3080 124),Z7516,(R u1 Z5 1)⟩,⟨Z920,Z4036,Z920,Z920⟩,⟨(R u93 Z1593 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2358 109),Z6172,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z129 65),(R u128 Z3314 128),Z7688,(R u65 Z129 65)⟩,⟨Z1065,Z4247,Z1065,Z1065⟩,⟨Z1822,Z5316,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R (R Z6460 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,Z3536,Z305,Z305⟩,⟨Z1321,Z4687,Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z5468,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2736,Z6758,Z2736,Z2736⟩⟩,⟨⟨Z525,Z3762,Z525,Z525⟩,⟨(R u124 Z1446 124),(R (R Z4924 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2211,Z5772,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u124 Z3096 124) 128),(R (R Z7567 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z954,(R (R Z4070 u12 12) u76 76),Z954,Z954⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5022 u12 12) u76 76),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6240,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z180,Z3341,(R Z7746 u104 104),Z180⟩,⟨Z1128,Z4314,Z1128,Z1128⟩,⟨Z1838,Z5351,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6500,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3613,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,(R (R Z4742 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2048,Z5542,Z2048,Z2048⟩,⟨Z2773,Z6842,Z2773,Z2773⟩⟩,⟨⟨(R Z559 u76 76),Z3813,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2243,Z5862,Z2243,Z2243⟩,⟨(R Z2968 u60 60),Z7213,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),(R (R Z7634 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4093 u12 12) u76 76),Z989,Z989⟩,⟨Z1750,(R (R Z5049 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u80 Z2474 80),Z6352,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3413,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),Z4454,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1868,Z5380,Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6552,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3645,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,Z4798,Z1381,Z1381⟩,⟨Z2139,Z5613,Z2139,Z2139⟩,⟨Z2802,Z6950,Z2802,Z2802⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3854,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2290 u76 76),Z6008,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2990,Z7311,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R u124 Z3295 124) 128),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1024,(R (R Z4113 u12 12) u76 76),Z1024,Z1024⟩,⟨(R Z1786 u39 39),Z5237,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),Z6412,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3491,Z276,Z276⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u124 Z2668 124),(R Z6608 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z459,Z3696,Z459,Z459⟩,⟨Z1409,Z4858,Z1409,Z1409⟩,⟨Z2181,Z5675,Z2181,Z2181⟩,⟨(R u103 Z2833 103),(R (R Z7056 u24 24) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3883,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),Z6066,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3029 124),Z7491,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u124 Z3084 124) 128),Z7525,(R u1 Z11 1)⟩,⟨Z924,(R (R Z4055 u12 12) u76 76),Z924,Z924⟩,⟨Z1606,(R (R Z5006 u12 12) u76 76),Z1606,Z1606⟩,⟨(R Z2381 u78 78),(R (R Z6186 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z148,Z3320,Z7699,Z148⟩,⟨(R u93 Z1082 93),Z4254,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5322,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z317,Z3572,Z317,Z317⟩,⟨Z1330,Z4715,Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u104 104),Z5490,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2748,Z6811,Z2748,Z2748⟩⟩,⟨⟨(R Z533 u12 12),Z3767,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 Z1454 124),(R (R Z4928 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z7152,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3105,(R (R Z7572 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z962,(R (R Z4075 u12 12) u76 76),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5027 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6250,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3353,(R Z7771 u104 104),(R Z189 u76 76)⟩,⟨Z1140,Z4334,Z1140,Z1140⟩,⟨Z1847,Z5361,Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6522,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3617,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R (R Z4747 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2052 u39 39),Z5572,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2777,(R Z6856 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z563 u76 76),Z3823,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4948 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5871,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2973 124),Z7225,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R (R Z7640 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z997,(R (R Z4097 u12 12) u76 76),Z997,Z997⟩,⟨Z1754,(R (R Z5056 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6360,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3430,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1173 u24 24),Z4474,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1894 u39 39),Z5386,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,(R Z6572 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z390 80),Z3656,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1385,Z4809,Z1385,Z1385⟩,⟨Z2152,Z5636,Z2152,Z2152⟩,⟨Z2817,Z6957,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z756 80),Z3866,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4967 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6034,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 Z3299 128),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z1031,(R (R Z4117 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u103 Z1796 103),Z5257,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),(R Z6420 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3498,Z286,Z286⟩,⟨(R u93 Z1286 93),Z4588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z5436,Z1956,Z1956⟩,⟨Z2673,Z6630,Z2673,Z2673⟩⟩,⟨⟨(R u14 Z477 14),Z3726,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1413,Z4864,Z1413,Z1413⟩,⟨Z2185,Z5701,Z2185,Z2185⟩,⟨Z2843,Z7085,Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3974 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3033 124),Z7499,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3088 124),Z7533,(R u65 Z20 65)⟩,⟨Z930,(R (R Z4062 u12 12) u76 76),Z930,Z930⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5011 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),Z6196,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z164,Z3325,Z7734,Z164⟩,⟨Z1101,Z4272,Z1101,Z1101⟩,⟨Z1830,Z5338,Z1830,Z1830⟩,⟨(R u113 Z2553 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3582,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1344,(R (R Z4734 u12 12) u76 76),Z1344,Z1344⟩,⟨(R (R u103 Z2028 103) u104 104),Z5501,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2752,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2752,Z2752⟩⟩,⟨⟨Z538,Z3774,Z538,Z538⟩,⟨(R u29 Z1469 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z5788,Z2235,Z2235⟩,⟨Z2942,Z7177,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 (R u93 Z3147 93) 109),(R (R Z7576 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z971,(R (R Z4080 u12 12) u76 76),Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5038 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2446,Z6260,Z2446,Z2446⟩⟩,⟨⟨(R Z193 u76 76),Z3372,(R Z7798 u104 104),(R Z193 u76 76)⟩,⟨(R Z1145 u88 88),Z4356,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,Z5368,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3632,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1364,Z4774,Z1364,Z1364⟩,⟨(R u109 Z2110 109),Z5589,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,(R (R Z6889 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3830,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2270,Z5990,Z2270,Z2270⟩,⟨Z2979,(R (R Z7235 u24 24) u88 88),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3235 u64 64),(R (R Z7645 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z4101 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1758,Z5203,Z1758,Z1758⟩,⟨(R u49 Z2505 49),Z6376,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3456,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1192,Z4500,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5407,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2651,Z6580,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z414 1),Z3670,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z4824,Z1400,Z1400⟩,⟨Z2170,Z5653,Z2170,Z2170⟩,⟨Z2822,(R (R Z6978 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z767,Z3875,Z767,Z767⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4972 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2316 109),Z6047,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3017,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u124 Z3303 124) 128),(R (R Z7670 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z4196,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1808 103),Z5302,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),Z6434,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3505,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1299 93),Z4608,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z5445,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6648,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z505,Z3733,Z505,Z505⟩,⟨Z1424,Z4875,Z1424,Z1424⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7095 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3986,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z6104,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3092 124),Z7553,(R u65 Z24 65)⟩,⟨Z934,(R (R Z4066 u12 12) u76 76),Z934,Z934⟩,⟨(R u128 Z1639 128),(R (R Z5016 u12 12) u76 76),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2409 109),Z6216,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z173,Z3331,(R Z7741 u104 104),Z173⟩,⟨(R Z1116 u24 24),Z4280,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z5342,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3589,Z331,Z331⟩,⟨Z1350,(R (R Z4738 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2044,Z5508,Z2044,Z2044⟩,⟨Z2764,(R (R Z6825 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z555,Z3797,Z555,Z555⟩,⟨(R u29 Z1477 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z5841,Z2239,Z2239⟩,⟨Z2963,(R (R Z7203 u24 24) u88 88),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3180 u64 64),(R Z7589 u104 104),(R u1 Z41 1)⟩,⟨Z984,(R (R Z4085 u12 12) u76 76),Z984,Z984⟩,⟨Z1734,(R (R Z5043 u12 12) u76 76),Z1734,Z1734⟩,⟨(R (R Z2460 u16 16) u64 64),Z6284,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3385,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1160,Z4388,Z1160,Z1160⟩,⟨Z1864,Z5375,Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z6542,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3639,Z357,Z357⟩,⟨Z1375,Z4789,Z1375,Z1375⟩,⟨(R u109 Z2122 109),Z5608,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6918,Z2786,Z2786⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3848,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2276 124),(R Z6000 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z2986 124),Z7284,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u124 Z3291 124) 128),(R (R Z7653 u24 24) u88 88),Z88⟩,⟨Z1017,(R (R Z4105 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1762,Z5217,Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3464,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1196 u88 88),Z4527,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1934,Z5413,Z1934,Z1934⟩,⟨(R u124 Z2659 124),Z6596,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3689,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z4831,Z1404,Z1404⟩,⟨Z2176,Z5667,Z2176,Z2176⟩,⟨(R u103 Z2829 103),(R Z7013 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z813 80),Z3879,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),(R Z7370 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R u124 Z3307 124) 128),(R (R Z7675 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1042,Z4219,Z1042,Z1042⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3525,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1310,Z4620,Z1310,Z1310⟩,⟨(R Z1974 u104 104),Z5460,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),Z6704,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3756,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z4899,Z1440,Z1440⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u128 Z2871 128),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z883,Z4011,Z883,Z883⟩,⟨(R u93 Z1582 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6122 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3044,(R (R Z7508 u24 24) u88 88),Z3044,Z3044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3081 124),Z7520,(R u1 Z7 1)⟩,⟨Z921,Z4044,Z921,Z921⟩,⟨(R u93 Z1594 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2360 109),Z6180,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3317,(R Z7689 u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z4248,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5317,Z1823,Z1823⟩,⟨(R u49 Z2530 49),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z306,Z3540,Z306,Z306⟩,⟨Z1322,Z4692,Z1322,Z1322⟩,⟨(R u103 Z2020 103),Z5471,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2742,(R (R Z6794 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z530,Z3763,Z530,Z530⟩,⟨(R u124 Z1448 124),(R (R Z4925 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2217,Z5773,Z2217,Z2217⟩,⟨(R u49 Z2907 49),Z7121,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3097 124) 128),(R (R Z7569 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z958,(R (R Z4071 u12 12) u76 76),Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5023 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6244,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z183,Z3349,Z7748,Z183⟩,⟨Z1131,Z4318,Z1131,Z1131⟩,⟨Z1839,Z5353,Z1839,Z1839⟩,⟨(R u49 Z2577 49),(R Z6504 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3614,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,(R (R Z4744 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2049,Z5554,Z2049,Z2049⟩,⟨Z2774,(R Z6848 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z560 u76 76),Z3818,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z5864,Z2247,Z2247⟩,⟨(R Z2969 u60 60),(R (R Z7215 u24 24) u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3199 128),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z991,(R (R Z4094 u12 12) u76 76),Z991,Z991⟩,⟨Z1751,(R (R Z5050 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6354 u24 24) u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3417,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),Z4456,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u104 104),Z5381,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2615 113),Z6560,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3647,Z380,Z380⟩,⟨Z1382,Z4799,Z1382,Z1382⟩,⟨Z2146,Z5615,Z2146,Z2146⟩,⟨Z2805,Z6952,Z2805,Z2805⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3855,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4964 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,Z7314,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R u124 Z3296 124) 128),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u1 Z99 1)⟩,⟨Z1025,(R (R Z4114 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1787 u39 39),Z5242,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),Z6414,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3493,Z277,Z277⟩,⟨(R u29 Z1255 29),Z4575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R u124 Z2669 124),(R Z6616 u104 104),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u14 Z465 14),Z3710,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1410,Z4859,Z1410,Z1410⟩,⟨Z2182,Z5693,Z2182,Z2182⟩,⟨Z2835,Z7061,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z3884,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1555 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),(R Z6070 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3030 124),Z7494,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u124 Z3085 124) 128),Z7527,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4056 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5007 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,(R (R Z6188 u24 24) u88 88),Z2382,Z2382⟩⟩,⟨⟨Z154,Z3321,(R Z7705 u104 104),Z154⟩,⟨(R u93 Z1083 93),Z4262,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5325,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3575,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1335,Z4716,Z1335,Z1335⟩,⟨(R (R u103 Z2025 103) u104 104),Z5493,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2749,(R (R Z6818 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z534 u12 12),Z3769,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u124 Z1457 124),(R (R Z4930 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2225,Z5782,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z7156,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 (R u29 Z3115 29) 45),(R (R Z7573 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z967,(R (R Z4077 u12 12) u76 76),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5028 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),Z6252,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z190,Z3355,(R Z7774 u104 104),Z190⟩,⟨(R Z1142 u88 88),Z4336,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,Z5362,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6524,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z3618,Z343,Z343⟩,⟨Z1359,(R (R Z4749 u12 12) u76 76),Z1359,Z1359⟩,⟨(R Z2053 u39 39),Z5576,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2779,(R Z6857 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z564,Z3826,Z564,Z564⟩,⟨(R u93 Z1491 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5907 u24 24) u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z2975 124),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),(R (R Z7641 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z998,(R (R Z4098 u12 12) u76 76),Z998,Z998⟩,⟨Z1755,Z5196,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6364,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z251,Z3451,Z251,Z251⟩,⟨Z1186,Z4476,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5397,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2647,Z6574,Z2647,Z2647⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3663,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1394,Z4811,Z1394,Z1394⟩,⟨Z2156,Z5641,Z2156,Z2156⟩,⟨(R u103 Z2819 103),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z757 80),Z3868,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6036,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,(R (R Z7320 u24 24) u88 88),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u128 Z3300 128),(R (R Z7667 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1035,(R (R Z4118 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u103 Z1797 103),Z5270,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2518 113),Z6424,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3500,Z289,Z289⟩,⟨(R u93 Z1287 93),Z4593,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,Z5441,Z1957,Z1957⟩,⟨(R u124 Z2674 124),Z6632,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u14 Z478 14),Z3729,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1414,Z4866,Z1414,Z1414⟩,⟨Z2186,Z5703,Z2186,Z2186⟩,⟨Z2846,Z7088,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3975 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3034 124),(R (R Z7501 u24 24) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u124 Z3089 124) 128),Z7536,(R u65 Z21 65)⟩,⟨Z931,(R (R Z4063 u12 12) u76 76),Z931,Z931⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5012 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),Z6200,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z165 u12 12),Z3326,Z7735,(R Z165 u12 12)⟩,⟨Z1105,Z4274,Z1105,Z1105⟩,⟨Z1831,Z5339,Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3585,Z328,Z328⟩,⟨Z1347,(R (R Z4735 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u103 Z2029 103),Z5502,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2754,(R (R Z6822 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z550,Z3793,Z550,Z550⟩,⟨(R u29 Z1470 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z5798,Z2236,Z2236⟩,⟨Z2946,Z7185,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 (R u93 Z3150 93) 109),Z7585,(R u1 Z38 1)⟩,⟨Z979,(R (R Z4082 u12 12) u76 76),Z979,Z979⟩,⟨Z1712,(R (R Z5040 u12 12) u76 76),Z1712,Z1712⟩,⟨(R Z2456 u64 64),(R Z6264 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3375,(R Z7801 u104 104),Z194⟩,⟨Z1146,Z4364,Z1146,Z1146⟩,⟨Z1858,Z5371,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z347,Z3633,Z347,Z347⟩,⟨Z1368,Z4777,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5592,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3831,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2271 124),Z5992,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2982,Z7243,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R (R Z7646 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z4102 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1759,Z5206,Z1759,Z1759⟩,⟨(R u113 Z2506 113),Z6388,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3458,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1193,Z4506,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5408,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2652 u60 60),Z6584,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z4825,Z1401,Z1401⟩,⟨Z2171,Z5658,Z2171,Z2171⟩,⟨(R u103 Z2823 103),Z6987,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z776,Z3876,Z776,Z776⟩,⟨(R u93 Z1527 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,(R (R Z7336 u24 24) u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3304 128),(R (R Z7671 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1039,Z4200,Z1039,Z1039⟩,⟨(R u103 Z1809 103),Z5303,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨Z296,Z3506,Z296,Z296⟩,⟨Z1304,Z4615,Z1304,Z1304⟩,⟨(R Z1971 u104 104),Z5449,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3735,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4885,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2192,Z5738,Z2192,Z2192⟩,⟨(R (R Z2865 u24 24) u64 64),Z7100,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),Z6108,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3041,(R (R Z7505 u24 24) u88 88),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3093 124),Z7554,(R u65 Z25 65)⟩,⟨Z936,(R (R Z4067 u12 12) u76 76),Z936,Z936⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5017 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z174,Z3335,(R Z7742 u104 104),Z174⟩,⟨(R Z1117 u24 24),Z4298,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z5345,Z1835,Z1835⟩,⟨(R u113 Z2558 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3591,Z332,Z332⟩,⟨Z1351,(R (R Z4739 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2045,Z5531,Z2045,Z2045⟩,⟨Z2768,Z6839,Z2768,Z2768⟩⟩,⟨⟨Z556,Z3799,Z556,Z556⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4939 u12 12) u76 76),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2240,Z5843,Z2240,Z2240⟩,⟨Z2964,Z7206,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3181 u64 64),(R Z7605 u104 104),(R u1 Z42 1)⟩,⟨Z985,(R (R Z4086 u12 12) u76 76),Z985,Z985⟩,⟨Z1735,(R (R Z5045 u12 12) u76 76),Z1735,Z1735⟩,⟨(R (R Z2461 u16 16) u64 64),Z6286,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z4416,Z1161,Z1161⟩,⟨(R Z1865 u104 104),Z5376,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2605 113),Z6544,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3641,Z360,Z360⟩,⟨Z1376,Z4793,Z1376,Z1376⟩,⟨(R u109 Z2128 109),Z5610,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6946,Z2787,Z2787⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3849,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1499 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2279,Z6002,Z2279,Z2279⟩,⟨(R u124 Z2987 124),Z7307,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3292 128),(R (R Z7654 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4106 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1763,Z5218,Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3465,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1197 u88 88),Z4546,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,Z5414,Z1936,Z1936⟩,⟨(R u124 Z2662 124),(R Z6602 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z4834,Z1406,Z1406⟩,⟨Z2177,Z5668,Z2177,Z2177⟩,⟨(R u103 Z2830 103),Z7039,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z823 80),Z3880,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1535 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2321 109),Z6060,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3024 u60 60),(R Z7375 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R u124 Z3308 124) 128),(R (R Z7676 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4220,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5312,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3528,Z300,Z300⟩,⟨Z1315,Z4671,Z1315,Z1315⟩,⟨Z1975,Z5462,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3758,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1441,Z4900,Z1441,Z1441⟩,⟨Z2199,Z5754,Z2199,Z2199⟩,⟨(R u128 Z2877 128),(R (R Z7111 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z894,Z4012,Z894,Z894⟩,⟨(R u93 Z1590 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6124 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3045,(R (R Z7509 u24 24) u88 88),Z3045,Z3045⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41114 ok41114)
