import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s35482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 57349) (lf 57349)) (node (lf 10671546511) (lf 6346382602065745772560) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 1130531059214909452) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 8707691942095406694412) (lf 1843423) (lf 1843423))) (node (node (lf 1188989885118226438) (lf 3277079) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15637880997) (lf 8265042150715703230492) (lf 15637880997) (lf 15637880997)) (node (lf 14027399365) (lf 936838892849070116) (lf 14027399365) (lf 14027399365)) (node (lf 1908967) (lf 8781587005880947834894) (lf 1908967) (lf 1908967))) (node (node (lf 10671480971) (lf 3539277) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169894) (lf 112161863598126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223437) (lf 138001863344196) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 9002803831672416895012) (lf 7449944145) (lf 7449944145))) (node (node (lf 14295670933) (lf 783715955024183312) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508531) (lf 138552693194836) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882121) (lf 8707538817509052563464) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975031351) (lf 9076843016143592292400) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335435) (lf 1148555360443678910) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 7379481334988652527632) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 8781713105571002810380) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3195173) (lf 11476770955) (lf 11476770955)) (node (lf 3154468875) (lf 116558836432926) (lf 3154468875) (lf 3154468875)) (node (lf 1663115) (lf 137999850078246) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 6789194534027151147028) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 3473755) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010555477762724118670) (lf 8265105211006091182126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1008921229187940496) (lf 1130533262801600592) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913395) (lf 8781695104366632828964) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 900809546275553310) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 8265096220299510841420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 9076590792574226530312) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 9076861034940148318264) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 882790749048438804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1089999768121016482) (lf 6493992582353198022670) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 112711552835723) (lf 3457327) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 100067101294636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 936845487771353136) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 8707908119275567382548) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697043081) (lf 3195245) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318457409680) (lf 9150539922645040398388) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762089264516544363790356) (lf 1108013062084804712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300533) (lf 1044926379995103270) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1515671) (lf 1008901980485607470) (lf 1515671) (lf 1515671)) (node (lf 1515701) (lf 828747552714588168) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 1062924286098604040) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 1044949469739286608) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1892567) (lf 1130511268676403222) (lf 1892567) (lf 1892567)) (node (lf 16443613413) (lf 792711605648752654) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226315) (lf 3506491) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488486564) (lf 7822338316140471222316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712331) (lf 882806692436803640) (lf 1712331) (lf 1712331)) (node (lf 1957999) (lf 7674728322658879438870) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 112163608428616) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254295) (lf 6789032397843495747592) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205941) (lf 8560172052492199690288) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478020865789331144716) (lf 14227767363) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 1107970729612066824) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 6493992581253686394892) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 1071986461069115480) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 155655) (lf 139104664527069) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 9371648630159615164432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 1130538755796418572) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 8707745985290935238668) (lf 14967038111) (lf 14967038111))) (node (node (lf 1122439) (lf 3391773) (lf 1122439) (lf 1122439)) (node (lf 15637815433) (lf 9371864809538799108124) (lf 15637815433) (lf 15637815433)) (node (lf 14027399305) (lf 1130531060825522212) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 1071934784022446094) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3539285) (lf 11745222791) (lf 11745222791)) (node (lf 97318524510375) (lf 136351119769646) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750363153) (lf 1130533261996294212) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449747505) (lf 9076626836764408348708) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 900809545336029200) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 138552827412566) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 6494001586253917896712) (lf 66526963769417) (lf 66526963769417)) (node (lf 113038991888536552793096246) (lf 9002893914660080746552) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 872488965) (lf 1040509) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 98965710602256) (lf 29140078338053) (lf 29140078338053)) (node (lf 565315) (lf 1130531059349127182) (lf 565315) (lf 565315)) (node (lf 843843) (lf 6493920524759159963662) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3162407) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 138549069316126) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 1130533259983028262) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 9002803822876323872788) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 3408225) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959783715618958) (lf 9371954891426951331886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 127553751547992) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 792724799788285990) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429708439) (lf 11544059948) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 129752774959212) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968363734) (lf 8707800059272789360708) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 9298059812248247402512) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 137998642118676) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 6789149494732342476814) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3424565) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 1044931880975925296) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 7674584207470803320854) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 116560447045686) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1099008061853302892) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582258228) (lf 8707908129171172032550) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1515657) (lf 12215148598) (lf 1515657) (lf 1515657)) (node (lf 499755) (lf 936833943771676680) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 8707908112678497615880) (lf 6510321749) (lf 6510321749)) (node (lf 8121131097) (lf 1107999865461997648) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 11208351879) (lf 11208351879)) (node (lf 11208532105) (lf 7379517370382741323804) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852101) (lf 1044920335768289302) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 9002803819577788989454) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 3178821) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 9371954890327439704108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730767) (lf 138001058037816) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 8560226081394077073430) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465157) (lf 3391869) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 136352864600136) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 8559919828922833928200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 9076680886557006659632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 15033720928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 6494001588452941152268) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521933496) (lf 8781713156148537688168) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 1106053) (lf 1106053)) (node (lf 1286289) (lf 6641602564839673528336) (lf 1286289) (lf 1286289)) (node (lf 4228309023) (lf 747682759824424974) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297))) (node (node (lf 1187977) (lf 3522845) (lf 1187977) (lf 1187977)) (node (lf 1044931881714614408) (lf 9298275991627431346204) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249731208) (lf 792724804284579878) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 8781695092272004923406) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 3539287) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 9150485876150976970798) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432137) (lf 1130537660042870852) (lf 14027432137) (lf 14027432137)) (node (lf 893009) (lf 8707800041680603316260) (lf 893009) (lf 893009))) (node (node (lf 30238650327047) (lf 774708756574732316) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 8707610875103090622472) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775538359) (lf 8781587028970692018232) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1409392645) (lf 1024121) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 9150404794865009737744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 1130534357884059662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 6124994650483552600078) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3309863) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 6715398563727063498796) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1107976778201088038) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 7674728321559367811092) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015053) (lf 3195235) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719405) (lf 112162266251316) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 130852286480472) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 882796792335859750) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 11677491246) (lf 100615985488019) (lf 100615985488019)) (node (lf 171531867463734) (lf 698139315229851656) (lf 171531867463734) (lf 171531867463734)) (node (lf 1810587) (lf 8781532959386884407304) (lf 1810587) (lf 1810587)) (node (lf 9372063017957162926262) (lf 1044942872669519940) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 9150539902853831098384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284611965060) (lf 1071941933398343700) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693605) (lf 8560036925811680657422) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1062946277337956400) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 6789194535126662774806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3195253) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 139650191573046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1108015258960576620) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 828759094365454384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253979) (lf 1116992771199623222) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1044920334828765192) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9076861008551869251592) (lf 6241820749) (lf 6241820749)) (node (lf 66528305946681) (lf 9076843033735778336848) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1368199) (lf 3440913) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 116558702215196) (lf 15637815463) (lf 15637815463)) (node (lf 48933166948361) (lf 1130537656955863062) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 828740402667782158) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196806) (lf 3342661) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026184060943) (lf 7527082325669036064814) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958111) (lf 1130533261190987832) (lf 1958111) (lf 1958111)) (node (lf 140203773452463) (lf 7674593222366639472676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 6493893499862860808200) (lf 14967038103) (lf 14967038103)) (node (lf 9298276040563618382004) (lf 8781587024572645507120) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14832607389) (lf 16912769148) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 792710508485935116) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 792710506137124876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1024123) (lf 9076870070726705397868) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138823) (lf 8523800687) (lf 1138823) (lf 1138823)) (node (lf 123155906789520) (lf 9150359758868735950864) (lf 123155906789520) (lf 123155906789520)) (node (lf 8523341855) (lf 792711607997562894) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095056) (lf 1098955282677694476) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3473695) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 98966650126366) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1130511269750145062) (lf 1679563) (lf 1679563)) (node (lf 16712016103) (lf 7674584206371291693076) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898505) (lf 3342681) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971431) (lf 9298077843139431333934) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399313) (lf 138002668650576) (lf 14027399313) (lf 14027399313)) (node (lf 860209) (lf 1044925280483475492) (lf 860209) (lf 860209))) (node (node (lf 10256777031044682629126) (lf 918823944650850332) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 8265060189303468556360) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 8560081958509419560968) (lf 761931) (lf 761931)) (node (lf 136905775440087) (lf 1098979471933505592) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4630683653) (lf 1729451534465302624) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 117657408552976) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904130) (lf 792718756500865044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 7674521152677973508110) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 8264925065921484406828) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344237589254090412032012) (lf 1130504673351368752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 8781587009179482718228) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11879456911) (lf 3211625) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 136351522422836) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1130533264412213352) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 8707800042780114944038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237141) (lf 918829986596020270) (lf 1237141) (lf 1237141)) (node (lf 136901614297269) (lf 747682759421771784) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 66528440393817) (lf 8707908145663846449220) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 7379472334386467536924) (lf 15503581351) (lf 15503581351)) (node (lf 1761481) (lf 792718756635082774) (lf 1761481) (lf 1761481)) (node (lf 15906709733) (lf 9076545759876487626766) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3309881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 7822320301741961707564) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1098975076504469552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 8707655918795945803798) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 3228023) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 9150503894947532996662) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 1130538762373087342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 9002839867066505691184) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269907) (lf 13690830883) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 1071941932593037320) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 8559928838321111941132) (lf 6241755165) (lf 6241755165)) (node (lf 66527500640313) (lf 1062977062656868440) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1188959098322862084) (lf 3358995) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 138548935098396) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 1130500274499485732) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 8707745986390446866446) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3375437) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770711055) (lf 7527091332868290822190) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 936856485035114564) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 792723700276658212) (lf 7449976937) (lf 7449976937))) (node (node (lf 12147990677) (lf 3441023) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 139651667968076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 7231790284410349322248) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 1062946276331159600) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 918844286085726280) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 936833944040112140) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9002803818478277361676) (lf 8523604055) (lf 8523604055)) (lf 2072827))))) (node (node (node (node (node (lf 90117) (lf 8389566573) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 85771570872336) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 1062934733606715404) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 7674728317161321299980) (lf 17114603743) (lf 17114603743))) (node (node (lf 1188989885118226436) (lf 3293463) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 15637717129) (lf 9150485866255372320796) (lf 15637717129) (lf 15637717129)) (node (lf 15638012101) (lf 1130517866685792292) (lf 15638012101) (lf 15638012101)) (node (lf 15638257831) (lf 9076734911060837531662) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 3244369) (lf 11745222795) (lf 11745222795)) (node (lf 91277957880799342247591950) (lf 116559910174766) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395921) (lf 1044942876092203076) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449944113) (lf 9076590807967389319204) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136348821) (lf 819734301515366416) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213253971786519593046) (lf 9076861030542101807152) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 7527055287578597376016) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 1130511268139532302) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 9076861010750892507148) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 7181033515) (lf 117658348077086) (lf 7181033515) (lf 7181033515)) (node (lf 15772246155) (lf 1044926383417786406) (lf 15772246155) (lf 15772246155)) (node (lf 16712016073) (lf 7231916391796985692180) (lf 16712016073) (lf 16712016073))) (node (node (lf 44533509398537) (lf 3539291) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715651750) (lf 9150548926545760272430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1071971070926241872) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 9076861023945032040484) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429642899) (lf 1008895937332641822) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 9298276018015710412876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 7231952413996934955016) (lf 1007699) (lf 1007699)) (node (lf 140204310323415) (lf 9076897063737167347768) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1130511268542185492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 7231862345302922264590) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3506479) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 7379517379178834346028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 1130517867491098672) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 9076861015148939018260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11879456909) (lf 3244399) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9298276004821570879540) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1130538761970434152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1062940778773020710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416376969) (lf 819754099167117364) (lf 12416376969) (lf 12416376969)) (node (lf 16711622837) (lf 1130504670667014152) (lf 16711622837) (lf 16711622837)) (node (lf 1663131) (lf 1071931485487562760) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 1062963868517204048) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761415) (lf 936833944711200790) (lf 1761415) (lf 1761415)) (node (lf 15906676933) (lf 8560081961807954444302) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3522875) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827025) (lf 1130511270958104632) (lf 1827025) (lf 1827025)) (node (lf 8523735143) (lf 882787996242837526) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856315822162) (lf 7231754255613330292744) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641074869) (lf 8707746005082144538672) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164980977407000588) (lf 14362632278) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 1130538755527983112) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 7674584201973245181964) (lf 15101304989) (lf 15101304989)) (node (lf 136905708437736) (lf 1099008059235991640) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 286727) (lf 139104664527037) (lf 286727) (lf 286727)) (node (lf 1302685) (lf 86871082516496) (lf 1302685) (lf 1302685)) (node (lf 1135011022027194524) (lf 698140415144149006) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 2089183) (lf 9076680866765797359628) (lf 2089183) (lf 2089183))) (node (node (lf 9731907717) (lf 3440925) (lf 9731907717) (lf 9731907717)) (node (lf 15637880969) (lf 8265096193911231774748) (lf 15637880969) (lf 15637880969)) (node (lf 15638012041) (lf 1062939682415673380) (lf 15638012041) (lf 15638012041)) (node (lf 2023655) (lf 1098956382189322254) (lf 2023655) (lf 2023655))) (node (node (lf 11745353871) (lf 3359063) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 138550143057966) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 1071964473856475204) (lf 5436416017) (lf 5436416017)) (node (lf 893033) (lf 7674728330355460833316) (lf 893033) (lf 893033))) (node (node (lf 30238650327059) (lf 900799095143686160) (lf 30238650327059) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 139652339056726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 7231871349203642138632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113039213253971785714155574) (lf 936849883469054008) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1409359877) (lf 1040505) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 7527082309176361648144) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 1062934733740933134) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 7231790287708884205582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3211559) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1071947981182058534) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 7674674278363839266836) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 3473761) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959233624260750) (lf 9372062977818008420398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 138004279394392) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 9076590809066900946982) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 698134917183275016) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 882780299661443080) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363702) (lf 8781587035567761784900) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 9150503874056812068880) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 1044920335634071572) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 7231871352502177021966) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3522869) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 116559775957036) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1044931878828441648) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 9076536757075279380502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940553) (lf 3457393) (lf 14026940553) (lf 14026940553)) (node (lf 16308936883) (lf 123157516910646) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 1130537662727225452) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434528969722038816768052) (lf 8781713119864653971494) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101165137297544) (lf 12214362166) (lf 101165137297544) (lf 101165137297544)) (node (lf 516139) (lf 1130517864806744072) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 8781695088973470040072) (lf 6510321741) (lf 6510321741)) (node (lf 8121131065) (lf 8707908152260916215888) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1171591) (lf 3244303) (lf 1171591) (lf 1171591)) (node (lf 15637733541) (lf 7822239228152575868956) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9076590795872761413646) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 1958091) (lf 1044936279022436408) (lf 1958091) (lf 1958091)) (node (lf 140203773485231) (lf 8781587010278994346006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 138551887888456) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 8707493781512778776584) (lf 16577650899) (lf 16577650899)) (node (lf 134705544077493) (lf 936845485422542896) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537312397) (lf 15033172035) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 747682759690207244) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 6789194529629104635916) (lf 16980353229) (lf 16980353229)) (node (lf 136905708339384) (lf 9003074085033454960744) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 1138821) (lf 1138821)) (node (lf 1843357) (lf 94567664025616) (lf 1843357) (lf 1843357)) (node (lf 8523341879) (lf 1130494775464869902) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 9002947933666353479692) (lf 6510288977) (lf 6510288977))) (node (node (lf 13490069641) (lf 3359007) (lf 13490069641) (lf 13490069641)) (node (lf 1044936279761125512) (lf 94568603549726) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 8781713106670514438158) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175854093) (lf 3178841) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155279) (lf 7896125293534955274286) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206733) (lf 1107993270875504708) (lf 15101206733) (lf 15101206733)) (node (lf 892977) (lf 8781587017975575740452) (lf 892977) (lf 892977))) (node (node (lf 47830836371463) (lf 810737553593761820) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669479) (lf 138555109113976) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987481672) (lf 7231916385199915925512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140204444672231) (lf 9002947957855609290808) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 2483134469) (lf 8389599329) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 109960827043856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 738675560972320788) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876131) (lf 6493929531958414721038) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932933) (lf 3326247) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 95669054717996) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468997) (lf 1130538757541249062) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 936830092259754004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956873) (lf 3309923) (lf 9731956873) (lf 9731956873)) (node (lf 3288719377) (lf 116560312827956) (lf 3288719377) (lf 3288719377)) (node (lf 1089988771796639890) (lf 138004682096728) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 8707745999584586399782) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 900815587817930787) (lf 100615985488007) (lf 100615985488007)) (node (lf 171531867463732) (lf 698140414741495816) (lf 171531867463732) (lf 171531867463732)) (node (lf 1827027) (lf 9002893888271801679880) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 1062957271447437380) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 86871887822876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649892996) (lf 1130538756333289492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564549) (lf 8707610878401625505806) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3178809) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812916909) (lf 138550008840236) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 1130533260654116912) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 7231916392896497319958) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 3277173) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7822320307239519846454) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1130538762238869612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320629) (lf 8560118009296671146032) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 221203) (lf 13422362659) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 1130531058946473992) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 9003083039456151584776) (lf 8389369941) (lf 8389369941)) (node (lf 8121032793) (lf 9003074071839315427408) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1122313) (lf 3457297) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 117658213859356) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 1130538756467507222) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 7674728318260832927758) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879698046982) (lf 3408201) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 7822230230848925761582) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826959) (lf 1130534360702631992) (lf 1826959) (lf 1826959)) (node (lf 16040911023) (lf 6789194542823244169252) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 3359103) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650839) (lf 639585919782993928) (lf 16577650839) (lf 16577650839)) (node (lf 9150688575524852891828) (lf 9002947953457562779696) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386137229) (lf 16912449603) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 1130504670935449612) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 8560081960708442816524) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 9076897092324469669996) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 9371720687753653223440) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 1130500273023090702) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1107962482066653196) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3490079) (lf 2885804043) (lf 2885804043)) (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 936839992360697894) (lf 15772262603) (lf 15772262603)) (node (lf 15638257865) (lf 8781388850795878055956) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3359067) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105872015) (lf 8265096203806836424750) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 1044949473161969744) (lf 15101206673) (lf 15101206673)) (node (lf 7047094321) (lf 1062939679261392932) (lf 7047094321) (lf 7047094321))) (node (node (lf 10256777044238822162438) (lf 1008892084880957468) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 9150548940839411433544) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 8707655911099364409352) (lf 1007709) (lf 1007709)) (node (lf 136905775440055) (lf 1107986671322464312) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 123154966773776) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 792714906532446228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 675618015336906766) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3506477) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 882802294390292528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693613) (lf 9002947938064399990804) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3260777) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526737) (lf 138550545711156) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610133) (lf 1071984265065775208) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 8781587019075087368230) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659209) (lf 954858789453594670) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 1130494775062216712) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (node (lf 66528440393785) (lf 8781713136357328388164) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 1543626759) (lf 1543626759)) (node (lf 12282290311) (lf 9150359765465805717532) (lf 12282290311) (lf 12282290311)) (node (lf 1892553) (lf 1130500273559961622) (lf 1892553) (lf 1892553)) (node (lf 16443580645) (lf 6789194530728616263694) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 8265042159511796252716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1130537658700693552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 9076590800270807924758) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 9371954895824997842998) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1130538762775740532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 9076626843361478115376) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269899) (lf 13691543628) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1130534357481406472) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 8707529812508821061644) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 1071984262045827160) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9740205138888510980100) (lf 3195157) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 139648446742556) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 828752501791981604) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 8781532962685419290638) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 61027123585063) (lf 8264961095818015064110) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750395977) (lf 1130517868833275972) (lf 53331750395977) (lf 53331750395977)) (node (lf 909421) (lf 8560081973902582349860) (lf 909421) (lf 909421))) (node (node (lf 14295474325) (lf 3506559) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 7674512142180183867400) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511255) (lf 1071953475720118320) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960965571011592206) (lf 1008916278633300040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 85221547114508) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7231952416195958210572) (lf 6376054815) (lf 6376054815)) (lf 2089211))))) (node (node (node (node (node (lf 155653) (lf 8389566525) (lf 155653) (lf 155653)) (node (lf 12819095695) (lf 7379400270195359711248) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 882782498684698636) (lf 1827031) (lf 1827031))) (node (node (lf 9731907719) (lf 3326231) (lf 9731907719) (lf 9731907719)) (node (lf 12416589961) (lf 9371846795140289593372) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 90170356072484) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 1044913185855569934) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 117659421818926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 1130531062973005892) (lf 5436448785) (lf 5436448785)) (node (lf 909393) (lf 7674674287159932289060) (lf 909393) (lf 909393))) (node (node (lf 117110136283269) (lf 10939924496) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 123159664394326) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 7674584199774221926408) (lf 66526963769429) (lf 66526963769429)) (node (lf 113039213253971786519593014) (lf 7674728341350577111096) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 729663413244969092) (lf 1148555359906676926) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1466531) (lf 7822203192758487072784) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 936833944174329870) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 5534689832924518449166) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3309861) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 123155906297886) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 7674638249566820237332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035244958226898321416) (lf 3318163) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781442908838841073806) (lf 9150593962542034059310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1130534362313244752) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 6789194543922755797030) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 783720904101576748) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 9372081008709192351820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 7674674271766769500168) (lf 1007691) (lf 1007691)) (node (lf 140204310323383) (lf 936856480538820676) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 7896107262643771342864) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 936833944576983060) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7674584203072756809742) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3309873) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307602444) (lf 9150404810258172526636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 96767425839152) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 6493992586751244533782) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1071986464089030764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676557187077582389332) (lf 1071947978161979430) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220745) (lf 12080930868) (lf 1220745) (lf 1220745)) (node (lf 16711622837) (lf 882790748243132424) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956932425629850) (lf 1098953083654438920) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440164409) (lf 1071971067906162768) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 98966515908636) (lf 11879637157) (lf 11879637157)) (node (lf 126458200129670) (lf 85222218203158) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906676901) (lf 8707655914397899292686) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226311) (lf 3350935) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1958097) (lf 936849887965347896) (lf 1958097) (lf 1958097)) (node (lf 8523735087) (lf 8707745990788493377558) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 117661166649416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996333166656897046) (lf 7674476113383164837896) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139104664461525) (lf 8781532981377116962864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 14362001475) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 698136016963354636) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 738667310608580620) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933496) (lf 1108015258624950360) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548871) (lf 1139548161054703836) (lf 548871) (lf 548871)) (node (lf 1302673) (lf 7379409277394614468624) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 1130485979371716622) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 936825694213242892) (lf 1826975) (lf 1826975))) (node (node (lf 9731907717) (lf 3473693) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 9298113862040845713436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107132035269) (lf 1071946881670430756) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1107963581578280974) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 3408215) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 139649654702126) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510223377) (lf 1130534361507938372) (lf 6510223377) (lf 6510223377)) (node (lf 7315726417) (lf 936838888352776228) (lf 7315726417) (lf 7315726417))) (node (node (lf 47830836371475) (lf 1008895936393117712) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 7674593206973476683784) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204444672243) (lf 8560226100085774745656) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2483101701) (lf 8523817057) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 100065222246416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 1130533258372415502) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 7674512145478718750734) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3227943) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 9150503881753393463326) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 828743701202665492) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450033) (lf 7822239241346715402292) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 129752774836312) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 7674674288259443916838) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 918828892922937388) (lf 14429642887) (lf 14429642887)) (node (lf 171527639580724) (lf 698136016694919176) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810635) (lf 8560172030501967134728) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968232630) (lf 9002947964452679057476) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 9298077826646756917264) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125907840311429) (lf 1130531059751780372) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 7674593210272011567118) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1130531061630828592) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 6494001593950499291158) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 1108015258624950299) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187076642734132) (lf 9076861025044543668262) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269787) (lf 900819991971561526) (lf 1269787) (lf 1269787)) (node (lf 417835) (lf 85221278679048) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 8781713103371979554824) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077785) (lf 8781695128555888640080) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 11208417415) (lf 11208417415)) (node (lf 12416589991) (lf 109961632350236) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 1062934734277804054) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 7231952417295469838350) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961376916589078724614) (lf 3260741) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 9372080991117006307372) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663119) (lf 1130531062167699512) (lf 1663119) (lf 1663119)) (node (lf 16040943791) (lf 9076861016248450646038) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 3473789) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702591025301) (lf 139651399532616) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 8781280757807751200776) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 8560226095687728234544) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14832345237) (lf 16644333688) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 1130494775330652172) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 7231916387398939181068) (lf 14832738461) (lf 14832738461)) (node (lf 136905574121656) (lf 9076861061328427384936) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 1204357) (lf 1204357)) (node (lf 15100780689) (lf 7379472327789397770256) (lf 15100780689) (lf 15100780689)) (node (lf 4228243487) (lf 792711602964226062) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1044912086343942156) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646729) (lf 3408159) (lf 1646729) (lf 1646729)) (node (lf 1044936280432230536) (lf 95668115193886) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5167996939) (lf 1130504672680280102) (lf 5167996939) (lf 5167996939)) (node (lf 13282196222757368004680) (lf 9076861011850404134926) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44531361898509) (lf 3211609) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403519221903) (lf 8265060175009817395246) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 1130538759554515012) (lf 14027432081) (lf 14027432081)) (node (lf 7315529777) (lf 9002947946860493013028) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 7674638242969750470664) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 9076734934150581715000) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 4630618117) (lf 1024097) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 112159850332176) (lf 12148121765) (lf 12148121765)) (node (lf 42336097181701) (lf 747682760227078164) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 6789077437138304417806) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3375405) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 7527055302971760164908) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 828759098861748272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8560226080294565445652) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 3342691) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 117659824472116) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 138005219033176) (lf 1744981) (lf 1744981)) (node (lf 66528306159669) (lf 936839987864404006) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 1130485978969063432) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 9076680864566774104072) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 1071964470836396100) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 12282355879) (lf 8264852999531353325596) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276696404100) (lf 747682760361295894) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852564517) (lf 8781397854696597929998) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3211577) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1071953478740197424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 7674638250666331865110) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570207763) (lf 3309941) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 9150485880549023481910) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 1099009161364930670) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576213) (lf 8707691961886615994416) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 13423108168) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 1062934733338279944) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 7674485122781442850828) (lf 6241820701) (lf 6241820701)) (node (lf 8121032761) (lf 9076861048134287851600) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 40133315338247) (lf 3490065) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637880999) (lf 123155772080156) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 747687708499165220) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 882783598196326414) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3424585) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 1130537659237564472) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 7231916400593078714404) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 136353133035596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 8707502788712033533960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 9076734929752535203888) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117414155484147122316) (lf 17046986878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 882790748511567884) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 8707655913298387664908) (lf 8523620447) (lf 8523620447)) (lf 1007731)))) (node (node (node (node (lf 1335431) (lf 140204310388927) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 828747553117241358) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645))) (node (node (lf 5033287691) (lf 3522847) (lf 5033287691) (lf 5033287691)) (node (lf 3020251147) (lf 109961766567966) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 7231871355800711905300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175837705) (lf 3391835) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 9150539919346505515054) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556937) (lf 1130531063778312272) (lf 123709085556937) (lf 123709085556937)) (node (lf 663601) (lf 1107975676206186532) (lf 663601) (lf 663601))) (node (node (lf 10256777044239291965446) (lf 10940039198) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 9298276015816687157320) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 8781442887394336833544) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 9003056044246666379320) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 136349106503696) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 1130500273425743892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 8559964868217642598414) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3359023) (lf 112709673787531) (lf 112709673787531)) (node (lf 90671650296583557193433100) (lf 7379508371979579588652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 1130511270421233712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 1062930883168370708) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731940489) (lf 3309929) (lf 9731940489) (lf 9731940489)) (node (lf 11879702673) (lf 139650057355316) (lf 11879702673) (lf 11879702673)) (node (lf 64327135043605) (lf 1130534363923857512) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306044981) (lf 9002947947960004640806) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12416376981) (lf 1008901980485435427) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 792718755695558664) (lf 16711622839) (lf 16711622839)) (node (lf 2056403) (lf 9002947931467330224136) (lf 2056403) (lf 2056403)) (node (lf 8121147481) (lf 9003074065242245660740) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 9371720694350722990108) (lf 15503646887) (lf 15503646887)) (node (lf 1646727) (lf 1130504671606538262) (lf 1646727) (lf 1646727)) (node (lf 15638241477) (lf 7231916388498450808846) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 9150485875051465343020) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 1107982275759226928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 7674674279463350894614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013723795) (lf 3277175) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 9298276005921082507318) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 5534653800828964536328) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028021) (lf 7674728336952530599984) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 13690830915) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 1098963530357309448) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 7231799293808627335180) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554745) (lf 1099005860212703320) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9740205138888510980100) (lf 3277077) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 7527172387765978988572) (lf 15637815461) (lf 15637815461)) (node (lf 12101532530700077006856) (lf 882795697320525860) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040927463) (lf 936826793724870670) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745239183) (lf 3457357) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 9371765740242601426990) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 107762542116932) (lf 5436448841) (lf 5436448841)) (node (lf 7449976881) (lf 8707655926492527198244) (lf 7449976881) (lf 7449976881))) (node (node (lf 12147925125) (lf 3178881) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 8707529810309797806088) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511223) (lf 1098975073886994480) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613777399830) (lf 1008918477656555596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 137998105247756) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 828739303156154380) (lf 8523603999) (lf 8523603999)) (lf 2056435))))) (node (node (node (node (node (lf 548869) (lf 114852565098911132447113276) (lf 548869) (lf 548869)) (node (lf 14966579343) (lf 9150287701274697891856) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 1071941932861472780) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 8560172032700990390284) (lf 17114587351) (lf 17114587351))) (node (node (lf 9731907719) (lf 3375389) (lf 9731907719) (lf 9731907719)) (node (lf 15637881009) (lf 9150503880653881835548) (lf 15637881009) (lf 15637881009)) (node (lf 15638077641) (lf 1044925283906158628) (lf 15638077641) (lf 15638077641)) (node (lf 1958119) (lf 1062927584633487374) (lf 1958119) (lf 1958119))) (node (node (lf 10671480967) (lf 3424597) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122137102) (lf 123156980039726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223433) (lf 1062957274601717828) (lf 6510223433) (lf 6510223433)) (node (lf 909361) (lf 828752497295687716) (lf 909361) (lf 909361))) (node (node (lf 7822230220957683957892) (lf 9664225296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 136353804124246) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865737) (lf 8707601867903835865096) (lf 66526426865737) (lf 66526426865737)) (node (lf 113039213253971786519461942) (lf 882806687940509752) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 9150368766067990708240) (lf 1351717) (lf 1351717)) (node (lf 1144019320927797406) (lf 1044920335231418382) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942183) (lf 6124985643284297842702) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 136350046027806) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 1062940781927301158) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 792714904183635988) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 3375457) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651726) (lf 9298167915131978907694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718215763) (lf 1098992668690514000) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 7674638259462424887334) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224791) (lf 810742501865848876) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 9298276022413756923988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 828737104132898824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 8560226106682844512324) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 9150485859658302554128) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713432342661) (lf 1130517865612050452) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 6494001589552452780046) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479126669) (lf 3391797) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 138000521166896) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 6789140491931134230550) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844559501) (lf 3342703) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 112162400469046) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1130534364192292972) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676557187077582389300) (lf 1107976775717814310) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1515669) (lf 1008905283517022260) (lf 1515669) (lf 1515669)) (node (lf 2039993) (lf 1130511267736879112) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 1107960283043397640) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 1098992666073038928) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 12416508069) (lf 100066027552796) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 137998776336406) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 8781442890692871716878) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3547567) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 9150593961442522431532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712271) (lf 101165472350264) (lf 1712271) (lf 1712271)) (node (lf 13503584176538450182190) (lf 936831191771381782) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46731190509587) (lf 3375485) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025196665124454420) (lf 123158724870216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 630578720528236552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9002893910262034235440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 15033172003) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 698139315498287116) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 8707601870102859120652) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437688) (lf 1108019656671527000) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1843359) (lf 6420241635954756255760) (lf 1843359) (lf 1843359)) (node (lf 4228309039) (lf 738675560569667598) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 8560226075896518934540) (lf 17114587295) (lf 17114587295))) (node (node (lf 1122437) (lf 3490077) (lf 1122437) (lf 1122437)) (node (lf 1044936280432230564) (lf 9371954881531346681884) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455598217) (lf 1107975678689460260) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892519) (lf 8707908115977032499214) (lf 1892519) (lf 1892519))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 7822320302841473335342) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396644407632368042000) (lf 1098986071620747332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315726385) (lf 8560226089090658467876) (lf 7315726385) (lf 7315726385))) (node (node (lf 47832446984211) (lf 1008885487811190800) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730988573316399126) (lf 138553498501216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900403601495457864) (lf 747672310840082440) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775538391) (lf 8707800052675719594040) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4630585349) (lf 1040481) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 7379517363785671557136) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 1071941932995690510) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 6051207674188580175886) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3260711) (lf 42333143965709) (lf 42333143965709)) (node (lf 15771984011) (lf 9371954882630858309662) (lf 15771984011) (lf 15771984011)) (node (lf 51132727140365) (lf 1130537658029604902) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943819) (lf 9002839851673342902292) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 3162467) (lf 9731956877) (lf 9731956877)) (node (lf 26941189365777) (lf 109963242962996) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309215443) (lf 138004547862616) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 7674728331454972461094) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 11678277678) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058262908980) (lf 1130481580922486792) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056413) (lf 8707745983091911983112) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 9076734940747651481668) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 9371864802941729341456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964864197) (lf 1062934734143586324) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693637) (lf 747675609374965774) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 123156845821996) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 1062946279485440048) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 7674593214670058078230) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638247921714299016) (lf 3359091) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308953267) (lf 138550679928886) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 1108015261108060268) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028083) (lf 7674674293757002055728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 237595) (lf 1008906383028650038) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 137997836812296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 9003074032256896827400) (lf 6510321693) (lf 6510321693)) (node (lf 66528306077753) (lf 9003056057440805912656) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1237127) (lf 3408145) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 112160655638556) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745221) (lf 1071941933532561430) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 7674674275065304383502) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040681615) (lf 1062950677531951160) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 6494001601647080685604) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702859460773) (lf 116561923440716) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577716439) (lf 9076428662987640897544) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040563618513076) (lf 8707800048277673082928) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345229) (lf 16643981379) (lf 14832345229) (lf 14832345229)) (node (lf 9224227824150015983770) (lf 792718755963994124) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 7674638245168773726220) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 9076897090125446414440) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 1843345) (lf 7822194185559232315408) (lf 1843345) (lf 1843345)) (node (lf 8523341871) (lf 792718756098211854) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 1062926485121859596) (lf 15101305041) (lf 15101305041))) (node (node (lf 1138699) (lf 3440927) (lf 1138699) (lf 1138699)) (node (lf 1044936280432214152) (lf 9150368773764572102686) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12175328511995280900106) (lf 882796796832153638) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136904835915977) (lf 6493992585651732906004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854089) (lf 3277145) (lf 26939175854089) (lf 26939175854089)) (node (lf 96218744414351) (lf 9150503890549486485550) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 114359611883600) (lf 15101206729) (lf 15101206729)) (node (lf 860241) (lf 9076734923155465437220) (lf 860241) (lf 860241))) (node (node (lf 10256632915856606773254) (lf 10469531676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 139654889193596) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 792708307113869320) (lf 761939) (lf 761939)) (node (lf 140204444672183) (lf 1044936275599753272) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 2483200005) (lf 991329) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 116557896908816) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1130494775867523092) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 7231799294908138962958) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3391789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 7822203208151649861676) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 828759096714264624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 8707800032884510294036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697059465) (lf 3178857) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369121227842879504) (lf 123157382692916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327403610181) (lf 1062977065811017832) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 8560226090190170095654) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551422750854) (lf 900815587818102830) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 738675560167014408) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 936823495189987336) (lf 2056415) (lf 2056415)) (node (lf 66528440393833) (lf 1107993268392230980) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 94568469331996) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276964839556) (lf 1130494776001740822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6778560549) (lf 9002758783581515202574) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3277113) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 7527172396562072010796) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1130534360165761072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 792716003695263766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82814444134824463330082835) (lf 3211639) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 9371846809433940754486) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364884) (lf 1108016360619688046) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576181) (lf 8781478938181588418608) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 13422362691) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 1130533257969762312) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 639588118806249484) (lf 8389369933) (lf 8389369933)) (node (lf 8120901689) (lf 9076870055333542608976) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 40133315338245) (lf 3522833) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637733513) (lf 136349911810076) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 792723704772952100) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 8560172033800502018062) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3244363) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 7379517380278345973806) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065159822) (lf 1130538758749208632) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1144045712696983726) (lf 7674638258362913259556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10537312389) (lf 3408255) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 138552156323916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 6493920521460625080328) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040562678857908) (lf 1044931877553242160) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1130511268005314572) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 8781442889593360089100) (lf 6510338079) (lf 6510338079)) (lf 1007723)))) (node (node (node (node (lf 1204363) (lf 1148555360443678942) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 95667175669776) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 1130504671069667342) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 8781695091172493295628) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 7181017131) (lf 112160789856286) (lf 7181017131) (lf 7181017131)) (node (lf 1925323) (lf 91269867700262) (lf 1925323) (lf 1925323)) (node (lf 16712016101) (lf 7674593213570546450452) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361882121) (lf 3440987) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 9298113871936450363438) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 1062963871671484496) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577299093589848621104) (lf 8707908128071660404772) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 9372062992111659581512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 9002803816279254106120) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 9076843020541638803512) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 138548129792016) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1130504671472320532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8781325797102559870990) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3408175) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 936845489918836784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 1107966880113164308) (lf 8389500973) (lf 8389500973))) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 9150485879449511854132) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 1130537662458789992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 9076734924254977064998) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237129) (lf 1008901984982138926) (lf 1237129) (lf 1237129)) (node (lf 16711622839) (lf 1130500272620437512) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 1044909887320686600) (lf 1728667) (lf 1728667)) (node (lf 8121147449) (lf 9076861041537218084932) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 6715398554930970476572) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909065) (lf 882790749182656534) (lf 15503909065) (lf 15503909065)) (node (lf 15638241445) (lf 7674638246268285353998) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3473723) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 9371846803936382615596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 1130538758212337712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 828744800714293270) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 3342711) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 9372062982216054931510) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 882802289893998640) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33537050976269) (lf 14228414548) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564827) (lf 1130537656016338952) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 675616915825278988) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456441) (lf 1108013059601662040) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1188989884648439812) (lf 3162391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416491657) (lf 7822320292945868685340) (lf 12416491657) (lf 12416491657)) (node (lf 12101532535098593320968) (lf 1130511269615927332) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577798375) (lf 8560226076996030562318) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3490125) (lf 96217938911371) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 109962840309806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388905489) (lf 107760394633284) (lf 44535388905489) (lf 44535388905489)) (node (lf 909417) (lf 8781442902787499622436) (lf 909417) (lf 909417))) (node (node (lf 14295408773) (lf 774698305241579536) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 136353669906516) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 6493929528659879837704) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440148023) (lf 1107982273275953200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613777399822) (lf 1117015863829921888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1044920335097200652) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8560117989505461846028) (lf 15101321431) (lf 15101321431)) (lf 2056427))))))
set_option maxRecDepth 524288 in
private def p35482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39bc188827104ca3a0473f8e450fb219c484b4abd80a6088434780a9061e0c5c18f8f5d1d4a3d3c7b58cc3197e307c7b684830cba09ac2328ef709da13cc2af85730ada0d6c7ba85c50f8a232c29a853b089e3dcc2678f6f0d660b8c15d864115ba1d4c55e48cb801200044654c3192ca21ea60fc30f063e3dc465f8cc306360c5c100805304421a444aac297009e13b42798103004a05740af83ef0b8a255437c8f6e92ab07c4027866b099e115c2ee8218909321244aa4a8380a61a3c832811d021e0154848830f04e22a0c6138c29211e39da60ec4e109c615b42e24a8380a61a3c054810f023a4194848830f038206e402a807309c2138c186908908ca422c2b68a83183e30742e24a838d1e014c03980550152043c832811d21220c3c18684650ae62a0c3e187d91d192a0e02a80a9021e01d408e906521220c44187868f0372014c27084e300e60c34844908b08ca15b461185730df22a0a611cc31185e1712186c4e309c20c3c0dc851709023084611908702ba057c0cf830d0b8a07c410c4a8389c613841388339061e07040dc80a9035215b422c90892116426429082130fd6286454150998a26132410c8c2b20dd425e325835b212b1a541199093a0fe24e2848c0530d1e01542738e5d1836305c847c48108ca1384271908d8ada1714845c617098e1482841c66b009e114a83cc92511dd4196832837d023e015c02c805320f2420c8278ecea10706e40e0811f00ea043c02c805500a6413c7268f351d3e3cb4100810d003e06dc2af857320ea1f1479f507986fa419483c805700b20154029904f1c63139c71850798372070483c50758a7200240009074919705bc465858ea0ff2594450507980ea043c02c805500a6413c27084e709ca138c7278c131822389c7248e550a7241e4728848720fd41de2af858ea0e71c943d7506586fa047c03a805700b20154832904320da139c2728e311c7e09c4132826d1c7a38bc71a88a7205b1f6471d48a78ce219240058001205a1a54058893f0462213642688a6a08741940dc81c12106410c08f807500b201540298009000241cc7268e9f1e5a3cd418a85391e7641e479b868108ca157c2b990771e7d41ce188830f1d0238b47378e7d0a7209c483c8e7ea08710bc08f8075021e016402a807300a60024000849108b209c464d8e4d193a3a7c7968f350626080418584f309da14e40db815d02be0fbc2e281f1043218443eb859320e6410a841d0650152420c0e081b9085e01d4087805900aa01cc02984e109ce139427190891c92389c7278c131caa304429c90791ca241fe34084650abe15cc2b6907f1cb1422611083090d1e119413281a300a20094842c1db014d420e0e081b920ca02a484281d70216067c217807500b20154039805309c213942439083210f088418480a704ca014401250858a2e043c054821903aa01d402c805500a6138427384e509c6116424381b702ba057c83785af03e20c34841ce491c4e393c7288e5520fb14e483c430d861a0c241f75065823a047c02b805520ca047408f80750372070483e904b80b2015400680090002397c7938ea51e9e3dac27a85391ee241e47b6826b20963bda83ec1c1037241f4840504b8cae0d6c825843ea0f3003400086490ce21f6483c5081823a01d4087805900aa014c27084e709c6306c60b8e471cb63984714868f0a7211942af85730ada39ac83fc5c50f8a185c81b84a50a4141f60e081b9023a01d402a907b801a000427384e5090e396c7308e291cc6399c3ec85390c9219c483cc695205610fa83bc7c520eb163c81b9073922a2594057887b02d941c64a2891696830d7c5a0506f8b8a0f640fa506d9c720c3c767506b8bbe126428984d6a0d308dc012506789ce417a82ac01f036d224e82a8892a0cb3b54831c4e71c6541863fd8824a0bf13941934e37861e38da82ec7fb04c61a243468826a0b708841315059841e084c5295057854a0ce4193505592ea249a0bfc17502fe0092829c4e7197d41463fd860b0dea2092827c2210d1e098a826c8eb12ca2352432c95b10c940b6338902ca09705bc4769049928a21f2819c7250ed9232e819887a90ab215446550478bc2100c822c7f91025410e00680010b2640d421d504192ca23aa81fc927121725d4485490f90ea24a245bc96b116d213e427890ea05f40bc555503d91de2494452503b8bd6137281cc6a3092140de00680010876163c81ac8eb2067259448a503191922584445502f841629ea410c7fb104140b600680010c9210f434a902b91d6259449c50298e4e14ca813c6a90dad40961528322a04719fc352496f9ffa25ba4a5c6850f552146428894aa0430f8c195501f844608941f7501d81ba0caa80dc7f9080e1b4c40a488990a221cc093487592d62222429c85310e9406611a83ff05bd231e4b588c69313262401250178af614942a150158a4a159a809c6bf058540461a3900f854a0ffc1f7500d839e176c0f2500b868a0e32804c3c10edd401e3338454a00b227c497c963115120f641e892f0c5523064a688c0917b25d445e415982b20092801c5290aad25a64b58968a00325d4449489b925a226a4b9c97512e53ffe1ff82e09ffb214c4474ffb839e02b40f38ff9824e292e444896b10dd28665258ae3015e2862525c0ad016a292a7fbc49b09a93fd635983e90b89) (ReplayFast.packedGroup 6 0x3d4c3e28f80862f0c5c7a887c31efd0c5e3ec87c11eb50c4e211882684071974227400d8c9608c2005c00d023a047c03a805700b201541018ed51c723b3c83682711dd209941368ec91dba1f5400584f51dd5002e77486710c96043c00580011585080e006805700b201547188203001a015c02a84e709ca38fa101c00d00ae0154189827104da080c273831684070c4c101826504e2003403a810f00ae0154005800109ce38f46068e2e84070c4c006805700aa0c3c101827104da0c5e71e902d1c69080e189830f04aa0c4c006811d00ea043c054805700aa080c13882651c7a229c7174313801a047402b805520c50c362a3854d0b890c2e308821883e30e7483940a5814a0c5c08640a78f12187c34a400d814e07c408f807500b201540e0836f073239347968f350fae080479a81c11e5a06e474f810f00a6232c1858f370d0211942418f2f001a09f4778430b89ea3cec0298b9b20fa3bc4797830d06160432186c4f51e7641f47978b9b1de213cc276801f06260c324aac5e509b50c4e335804f043e327464d82cf04860d4c53485350a763a9479e90290b890c3679d86f91e710c2e335804f043e327464d805306260c2c08183391e7e090c0ae835307de29a4186853b1e79232e1008f3503823cb40dc8e9f193a326c087855f0ae215b40d790751e5e116427685c511962d4c29d8f3d0cce42321ccc1c1014e016402a805309ce392472783990f8a1f6472c8e510ae6307a1ccc0a700aa01642738e4f038206e471381f100ea014c1cc8955183f121c541c68108c9255602a805909ca395427184e11c92304460980731ca20a4c83e8e4b0902013c3359083173e131c29a85c514d2151c1af8e568733029c02a805909ce393c0dc8e2700ea043c2af857120ea392c2708c1e87230d1c1d0436f814e047408f805900aa391c2738f26861b199c02782cb06de090a053c955072a0e641ce8391061a029c0f8811f00ea015400580010372069c5418e6f1d0638b473e87c504e2099473f8e251c892a0e08780530016000418784f5021a09c413281db014a311c5418fd71e263ae47c88fcd1c4b19cc84b4a83988e043c5414c47988e3e2c7c687c11f29311e6238fc10f8a3f42623c7d90f863f22541c00b00022a0c7828f8d181b192c3388ac38d2a24e41a0884105622b0a541c00b00022a0c7598f0d1f820d6c3258c0c95072a0c6238c8317363472541c00b00020fbc1a082d315063ad47878fcb06b61944606c3af0466302e83f88d495071be475b8b9b1e21255618680a7023e01d402a8053209e0c3c188827104ca09b47378e811cfe39140dc8e2d173639f2186c0a70d1e047408f80551cbe0c347ae895500a606bc23284f509063dc437f8f6c92ab029c08e811f061a3d7402a8e5f0d1e08840f88075021e01cc029904f063e0c5c18d8f7112aa120c23284f30ae63dd4413881916ad25560e08f71040232fc66189551ed929a6004800115060eba186c0a7023a047c03a81b90382412a053c68f00ea01540298c0b09ce029c186904f072209c41328a68958722841184a6980a606e40d7846509ca120473d8e6d1cee39d47218b9b1c550c3612a8c0b0d1e014c19c80a7021e139c0f880750152015403981b909c2138c1868465158642242b680ad211629a40ea906e814f302c273822100a61384606904f04ca029a006c657001a000429c835b087e41341d740a7885e043c054807300a606e40d08051004a076c05382a70681296e50c8a870162296a606c2552085209e3fd882698171a3c08e810f00aa014c2738c1b182e302c8478e5c9817015403a811d0d1e014c60584650372070483d4c0b88b206e40e090808613251446b41f1823a047c054906503e20df402b805900aa014c1848ed51d9e41b4827430986fa01d4087805700b20154718820380ae015402982210d1e413c71b848108ca138427384e509c6418c6068c0b1c7e0c24138826504da029c71e8e2f1c6a422c2e28531004a38ec026820306b6389271bce371da53cfe10f804f0049394e29485c4973f115c288845497370d6c1014a8382de30c446a42038016000433887d90c9642520f8d06506fa047c03a810f00b20154039805303e2413c1018f2f1936393464e8201021a13b427981b90382004c00f8e9f1e5a3cd40db855f0ae615b422c8f3f0b8a1f1446584550cba19ac149420386fa413c08784e71c96304c60884e309ca1384240837d038239247278c1f08ca18dc34586811cb21f1454185c502be14cc2a381b70fd2080c5cd88270f022e7a541c4c721060a4a0f8ca8320ca0df408e811f021e016402a80531ca63cbc7938c9b1c9a3274100831306160c5479d84ed09e642440db801502ba057c1f785c503e208642ee8ea50df63ce2848c059023e0154541811d20ca394c726810f00ea3cbc0dc8e9f03823cb479a82011e4e0c5479d84f309da327464d855f0ae615b422c8f3f0b8a1f1446590871e721be479b865d211b113c2ef85ed0431421e33184cf089d3a9633184cf08ad232e29a854d11960d7c79e4e5386fa043c02c805500a6139c725848109c213942718e55183e119431686811ca21be472984c90a42114c1078015036d307e2408c111826423256ec45308aa2af62f285c49507419408e811f00ea043c02a8073001600040dc81c115062af472f8e2d1cfa)) (q (ReplayFast.packedGroup 6 0x3bc4879c21d00b243ae33d8ecea1d33c34041885f124a231442c896511d6433c78b87c50cb21e2c1be904f05d609c477b8b6909063c2c214802f087a129419b870705623c4c86dc6a90db1020e04080010105433e78686810cb2433c77880590102216442f8965124a23ac45888d921d23c1486a90daa1d343bc3eb8059043a1a0432c83af04a20d4c31490d321b73c2c86cc4830d49433e8758f0d219e000402b80831d9221642b9839d12ca23ac87050cf9e1a1a0432c808110b2217c4b2892511d623643eb86a509063c2c21490d306a60eca856c429005e10fa412c42310492d563838f1293a342b436a49519e1e3c4478690e91de201644e88f05010221644b2895121b61ddc3ef87e11e2e3c5439088030e8a14d429b853b1e162d5474c477790be2494458885912ca23ac86c90f300b208741438ef70eee3c5c33d824f219e0bbc78947778d021dda86dc85f124a22c442c896511d61ed486c90db21e7120c7858429005e10fc29c90d51d323c5c1c490f1837a3b2286dc059043a1a0486d8f170cf6437e12790dda19e3c4c14382ef1ded436e3da8777a1aa1ddc78550d58852435286cc059043a217c49288b104a2092c33c90cf1e254356017843f215614e48698f1506da3a62867c4f51c8a0bb4724c2871ded274602c8f0d0d02020442c885f12ca24944758951116223643eb89d11c920e0c1c28ec91e2e15cc86c4e49843a09441d786270cf63c5c3ed8f1510060d7c3a28e990a6a14dc7858b558906197472449d1a19e3c3402c808110b22594475885f124a22c43eb88d921aa3b244e883851e2e15cc87049d180b2087412889d1075e2d5433d835309063c5c8698f0aa1ab3c3402c808110b22594475885f124a1f5c42b896310fe236443088e512320e0c1d7835321a9433e7868059010221644b288eb10be249445887d711b20874340837d21ba09441d78ec90c5219ec1a98f1721b6437c86990cea1df0df41c190e121db15cc76450eb84ea3c12874d0c71e21439e29b853b1e16392474c50e590ea2252871c2ad07dd438634084650f5e120c3928f0b21ae3c5272bce5711d5437e0d7846483e707cc0c350dd86fa015c040878b90be249446c83b08f0f1e2c3138786a1b71a043ce90d98fb6119478a84831e16435e01790aaa1ab015c78683a900e643547858429005e10fc21e90d30a6a14e425a8f171d32378c2b08045033605440f58186a1ab0624340848308ca291c2af81cb0b1e066c108804d0a6a05440c350d3805e10fc85585351e2a196c3d850d18fae3c32867c4831e15433610e83831cdb39b404050cb85da093a864c31f1e25431e13887131ded431602681caa1871f4c34a50c188f63c3285fc70b1e2142f616882c707dd42ee2da84d4a17318ec37b50b785aa035425284d31e1600bc21e50b5802200643228f110c920b5478590b389a60352858c6450d29429601590a4a15f0bbc12750ad8c761db2855c4290ca642a629b843ea14f10a436b86db0c7612943b7843b0a6e3c52852c1b91d31428e30082189ca3121472850a18a5215d284fc7250cce190284ec1c51d31426e27a8f12a13314e421f509780ae066c002807ea12b0114848c1eb1e4d423e1c49074a11b00b40148de2a11724f403f9089924a217a840c68b074f019423243a5874a0f6c1d3507d807a04b47a9507b80b602640074e35843638d283ac21d20c541ce456886b92b621aa837c21d20db093c832ce5f00fd418e33a805f04a1414639287dd0f5d413610e8153070609440cd88af06f725144404185847606141bcc37b07a60de24abc62b0f0624c44b28956a097108c8285043891a1dde32e86a48ee316bc2d4841f10451b7e3bb86310ee11b6e36f862f0db525b64b688b9929a22e2816c73b0e7e2e02814c29b06093f5e33582429f9f15242e24fcd8d521bda7d1c09f01a13e6e392876e9f2f106c1cf4f958c7e00927bacf751f2e3e547e04f979eea3e327cac7d11f9d3e46472893e9f03198c8134231843600cc15d82309eeb3dd47e387cf1f153dd63ec87cd1f253dc604f810c9ea7027c06a47b18e4a1dca3d6c7ad0c6e1ec279ec2211e771a341314f398bba177c22b48e3879e239c47148d192c22342796c2e105d20a9c0694f27813e034a775c1db03aa034a1b7c52b0e610c5e18b836e9dab088c15380249d9f0e141284eb9803a190275bceb70f9e1f347cd4eb79f461f647f34ea59146254e4a289529d3f0d1c1f74e818f761ee47cb4e7b87ae0fa416f4e7784421a243204e6d84a2397e49788569cb301f4450c8a11caf259442c4e55925e24da483c961120d394602184549c9719043fe872b0b89392602684549c87003c44f8963107538fe214843c9c7b16c42e184d69c77086c1184e378ffa38da71cc4290c9211ac21e4e378e4e171271ac35b0c9600dc1194e318c9211bc34a4e2f875e22a44b188d29c5b1da440846098352182410440db8c1e109441240d781ae004c06d4e2b8a06049a713c5e50886135a712c7fb0c0e1e9c4114c478ff61e3441145998eca1d5432044bf8d5229a225dc4bb0b3212fa606c5671737213c44b4b53972220a45c748138bd6204a561c49f0ffe182c374882507ba1aca534c7f91022204c39286610c81232e0268450914f2164420c00f108220fa1ccc7fb0f1a208c2d9873083e315cc0f8436f9eee) (q (ReplayFast.packedGroup 6 0x13d4276831321b23c2c3278f111902320c087820109e6088404f84ed21b23c2c7b8831b014a0024340825503723a6429c8b4d15d640dc2c784a5122a259443d816d03ba3c9c352801508b206da575c55f0f0206dc0ae83ef066a0b74575487d8002081c76490a91e2e419403f885f124a22c486e8ef104e23bdc08b887d1c8942a683286810c46186c2b9846509063c2c3298f150e4a1ebc1be839d1de2016487f420780023c34832861f0c36015c03f885910c2217c4b288e5124a23ac43d895f11623e8c77882711dee081c78b87c50ac20e1c3c44fa38c46186c18ec38304a1081e08b8e4520ca1a0400086430c42043c6418c810442081c785864f0ca63c4478a87250c820c7474c853902a610ec0b6816f094a07741a980d70d921dba18ec1171c8a043c02281eb063a1b2c7d1506d809243ba356c49909ed000600087b50d5a43a48368f050fc23c3478a906500fe2164430896511ca23ac48c90a8a1d301641388ef0a1bb087487550c990321e1a854d0a9215643a2836c6ad00021ed434f86a30d3209c4778821d00b211945aa906500fe2164430885f12ca239449288eb123222c4128867b1e2e1f6c78690a91e29419687d908c96ab0e141c190ed1e2d23b6475853912ca24542c946ad80020f1c00086a31dee045c72280730d5a0a3243ec4f516a91ab6199870721922bfa21ec153033500060878c8319021ab478b906500b2015c02a800b1de23b247228de3044209d404f82711e0a3c3477b820109da13cc86c8f0b087a23ac4768965128a245443e80011d3201140ac40018f8a0024000853902da164c0ee830aa0cb1ab478b90dd1de241b484691011d92419433d821d04a20e140e08f04a0db437477886ad1e2e43ec8368e45022e3bdc832867b043a09441c282871e0941b687d86ad1e2e4374778867b043a043c8818ec904023dc4175906ca20743ec880c67b043a0e2487fd06504a143767678de321ba43ee3408c831902009c017802b1e163a6432e848308a6115426884c508ca152446250dda1363b3c6f182211906320404f82711dee13b427990d91e1601fc42c89651e1a23ac21e50d98cba0124241845308aa134401290d38a5a1712767c11d1d9d426e72281171d9d23be31c80248dcf206437346ad8d5a09c477882871e0a4364869477780b201fa356c6ad1dee045c08e8e451bc63c343bb8ef11cda087402c90dd21f23c2c86a88ef124a22c41278679213543e632c8049090643be26984528eef3c343568777023a378c08b8e450cfe043c6418c81040e3c2c21e88eb12ca21648778ec900ae01fa877c221073a15cc13190e1a0961eb23bbc11d1bc600bc0158f0b1d32134c18e46ad8d5a3bc43bb90d98cfe320c6408027005e4234785865d09061194229856b0ade134426285c48eef3c3402c90d30eee3c12869cf0d00b201fc42c885f12ca249447588b111b21f5c87790c780b2087433f8251075e18a41a990d3214f3c2c848c65d21b13f362b585c48eef1ddc03f4e6d80e60a324a8c1c700fe00ac74c48c58c0a1712356cf1104e23bdc08b8e4509ea1ab221ec02f085204746f1843d087e129429c831d1d31081e32e8483040d1ab637e8f12863b011408781172122391218cc1eb008a034a103c09f044201242298455004a1344262852d0b8a18141038f710c1609543d640819e1e2544311861f0c360c643da831d1e221ab478b88c51de201647368f050fc23c5434080810ca6218442f8f0b11ca2494241895f11621194127855f05d61e0c40b88191f9a3c4a736c059070a39b2462c6ad06323c34041886111ca24644af88c51e2d3b3e1388ef6918b1a0c3da861f0c361a8c232855f0b22209641787828d5b0c643da86430cfe1f6c7868f150ca6020c785886111ca24642419076866f1e34320431d8632188c30d864d1e2a1f6c3f08f171e0a020c42f89251162431c77880591d9d0c66311861b0d5a3c5c18c8ef100b2020442f892511620944127838521ba3c1218cc64321f23c3434086ad04ea3c14041885f124a231446c885912ca23ac78b87c504e23bdc1108c8319021a942418f0b005e194c78a83b106fa413c17583370e0e0ecc1588f1306a61aa418e8319214e190440587298e520fba356c61b1e1a188c3568ef100b2020442c885f12ca249447588b104a2093c1be90dd21c23c142b990cd1d911ab6041885912ca23ac110864321f23c343408c8319021a942418f0b005e194c78a87250c821aa435690fb21fa413c87087ab0ade209287ec39707360fba87dc6430c42202c3b7876d07fe14d436d84a5087543e63218f110c9e3c2c34090d8926323944af484992ca24c43154745805e14dc8558745109223ba87bc55106da1dca874c65d1e15433e00f80d892a33c3c4a886591e1a433c3da90e91e0a1f8478a82751de20164040885910c2259447288eb123242a2874d0cf0f6a3c3432c808310b2218442f896511ca24944758919116243a4778821d00b242a478a87db21d63c5a854c68120ee120c7858429005e42a283bc46521ce41da874cf0d010621844728919219e1ed434090e9209e1a8c232855f0b22412c87ac82f16d9439e29a90e6a1d3433c041885f124a23643da837d0761433e8678f1721d23c1413a8ef1043a016433d808121bf217c49288b121bd43a68678f170106217c49288b121d2) (ReplayFast.packedGroup 6 0x22164728861110a425a82ac7d300014136015807ea06f1c640004fcd820600927c8d0a500fd3c3e2ee86189d9f08748574e2f8cea25625aac7250cce43da5a0c6ab0b892cb67c888608d8b1bd418946239cae01fa000c001078e000436286228adf15bc7e64941916618ac4728934926322a44b1887b90ae01e23c5c4f30b891526037857308c90ec608b807880033c3c43d869f0f163bc44988f170cf600042338f0f0d02152403284651e0a2d5410e83b104a2093402e8e4509ea3c4c1778940876321ec3da8f050f163bc478786810002119c2a4806508ca2d541d84aeb80be4132498c549038a3c34000846710f63c3c3ed8f1521ce1a042a4806508ca1e742b58f050f163bc45aa8931008639442298a478bca155a498cf151e0a3a641bc855906be2cb243dcf051e1a291c78a87d11e1e15245a0865d1261152643d80111e1e36140008aeb1e1a11c4785865d08ce115422985e51e0a01bc764878b1de20e0c3da8c831902126471784f10b8a15240e54e2f80b2087478986790762094243dcd850f163bc47828f0f0d0200042338c83190211942af8b550c0a38bc78a887b1e2e15cc2b58f0d08e23c2c32e81cb1c93013422a84530a9e236a717cf050f163bc478786810002119c2328b551b0a2bac3da80590fb63c5c86e83b19152258c46983b096833c3c3408001167f119c35246c59e1e1b14000487b80b219ec3dd887a948f00042338f0f0d02196c352478b9e1e09dc59f8d850f161f9c7878f0d000236142388f0b0cba01c459f84670d0211943028221190632042b9856b0f1e1e743208263093e0ab437685c50d66291c843478b9e1e3c3400084711e1619740388f05167e1ed4233868108ca18141108c8319021f6c78b8b4104e213d42758ef71c8a01543c5837d070e098c76486ed0ada39dc2e287130ea2421c7884b419e1e3c4c13887071ded1e2e787807120ca09c427a8ef70f16391259fcf0f04ee2baa498c1c512612bae78780011b0a1b1678684710d89291e2a781ca8f17045c3c5807892830a2477b48db89321712440c3851c5e43723a2c96310cd1896826909c833b25d446d83ce80033c3c000805300e201bc032806b1de23b246c28e45043a18943a287b50fbe1f847868f171e2a0e2433d85610e421e244ae895f128a2394457885d110a094c0cd819d000a039c03d47458c4a01ac72280651b0a01bc76480711de2014c7248f0d022e28bc041838910b2217c78b8965124a23ac45889590c364354362cadd1e1518960388ef1043a01ac72280651b0a01bc7648053002200647828383145e3bdc52388810c4a186c314867b1e2e1f6c78a81cb0e8a092c45588a912ca258c4a088eb10ae020c03f810f005e423485b8f0b03d60344788865d0906114c1588803094a1b123a2c06f00ca01c47788d851e0a0044029806b1c8a291c76488810cf63c5c3ed81cb1e2a19e478986270c363c343da8681003a0bac3a2878d0d021ba434f86408e8b01946c280111906320437b862f093e1aa422e84f11e22200c3a28f0b08a611542f28fce91030e0c10e90cd04a2043c08888a9115e378c4b1894510ae220403f8005005e00ac0cb8f0b1d3207dc32e848308a613440f589470431291e7788f051d920e0c523861b0cf63c5c7868add1e1600bc03f885910be259449288eb116223643eb90c695bb1a048484a478706087434082511152258c42b807f005e429a517c21d022e0bb40418e5f049527360a98539007205ba4acc21d2195251e30086188abb1c943d442078cb2436a052c40306e5000678780011b0a15740e481bf1e0a3b247868681091611942af82770512023c7788ef716aa017c0e28e99014a251c826869f0dce3c5c33c89cd0f1e3c4c19986410dda2bda052c2771de2017c7828b550c0a157c2458c8319023a641038947209a196c78b861b0c5219e42b580a51e263c2c2758adc928f09dc778805f0cf64132498cf0d1e163a6429c8f051e2a0de42ac8b40840f3a647828f1506f21f44103455d8002361478781c91e0a1574340848b08ca09dc7788b55037e24c24a1d07301dd24c613b86e710fb0244517487ba1ba1c843c48783926222ca373c79d074915760e48f05091602448688a468ab315642d5855c8c4707246c2461d8cfe414218dcf711c89081e1af8b3e84030f5419040a5807214e40a9843f033623a4040c96310fd00067878081014a000483286230c3609d4778805921be01fa052d0650002188c30d810f1e0a02946f1800b02223b3c7228ef120de01fc175885f124a22c47d182511d920df45aa820120aa0432052cf05014a419434080010c46186c1038ef100b201fc42f8925116243741288f1716aa1f6c2328f150906194c7854207814a1ed483286810002190c30f861b021e081c764887b1e2e1b9c03f80551c8a18744a184f512b63c4c4ac88190f06157c18d46e790f63c5c087886111ca251c84d861d8c3618741008f7109ea0bac3738f1290f71a042b9831b8d461192103c7b520ca015c03f886111ca257c1038f17070e1e242b08f0c840f218447289190f6a1a043ed8f0d1e2a1a8c83b40a5a0ca00040528de300163b3c03f8ef110be24944588fa321ba3b248548f16814b000478690650c86043c6418c81040e3b248548f170f8a21f402c805521d23bc47228ef70442027c1008f7109e6)))) (q (q (ReplayFast.packedGroup 6 0x3a421c843001d20ee41d800e908f211c007484b9096003a441c21f1fad0dbe3fe836e84631944118460983ae1822409c7f9102505860ec81608e631ff4398481f8ff6207a411c7fb104507d60ea81f48487087c12146b38ffe1aca408c7f91021203e3fc880e901b1fe44064351844a0d42104c1d7041120563fc88148d8b182c36245498d16152242fc41f1c49036e3fd80da8c4b01c4827458f8bd6406a1cdc4cb08a50ba61f183dd074109460cf8024800f11bc1cd4001800e06fc00040a78cea0874053825080030004764858f0c4a001c02d893f1c890b8e17183d505d1163e7868007213a320c0038c8110be163c23386250d1e018c2328605000211bc7858de31e2a22cc78287d90abe3b2421e835f1106249446c83ae9bc7010c3338e5108a615342a388da927f13d4789826f0e063bda459c85f0b1e119c312868f000e018c2328605000211bc7858f051d920e1c78b856b04de3bdc003804319020004641870f0e063c44789866309d6394455e84528c4b217c3124135826a04321cbc46f072d18960038ec91de2017c00086751e0a163c2338f0d0c4a3954003458f9e1a3b2400380011e0a1f646f18ef1043a19d41c190631166239448c893f1c621a547858643090a394429a858f1cab157c2b090811e2d378e6f1826f000d378e00087191ded361604c80ee96ab00e41cb493b803e034248bc673014e423a482c6a90da923ae331906c9153106c808488f911e0f3c49688e0910b2394459487f8ea639da42fc1c9000d20fe24c84da904b3b541f747858d5219021cdc0391c6240ac1cb431b8f864374053ce550d29001e6c280012182000a002c96b1209000e6c287851de2016405388251d3243c44128e991b0a3c3405387851de241540008675206e3bdc1cd8f0b00061a5485886430c8e3c4478a8885211a01fc42f89251162423c78b87dd16a9000e4128e990002361478680030f0a3bc482a867507363c2c026821d0abe24e449b893d12ca258c49288eb10fe22a442f824f00fe020c1758007000a4234087831b033120966c28f0d00061e147789055000219d42af904d10c2239448c893f12be164434a861f107e3b242b988251e2d20fe81b8ef71b0a3c3400187851de24154000867507363c2c826886111ca24fc34a86430abe42c478888851bc6087442f89251162093c175862110ae258c43f885912ca20fc0158153001e066483d809703ee391403588d7827204323c2c8d7014d0e5e21486492131098e017807e814f000c2af8f0d206e3bdc6c280011e0a1f641cb805300b2015c02a8ef11d923914110868f0ae60c3c78b826306fa06d405388e510c2020c087800b1ee2378a1cbc78503720004348839700e20a4a1cbc00300023c3478287d91b0a3b241cb8f171e761a2c3c290371dee245c49d86710cea3c4c778831104c61e9c84d493b80020e6c85a8f0a922f00046c28f0d1d921f64001855f126e24ec49e8963128a249443f891710be164403f80830c220014846810f033207ac7c8c1f704313cee000869112a3088414947859e0a3c346c280010fb2000c2af8e99209a21844728919127e257c2c881cb0ae63c5c33986950c3e2092001c00303821e12442c00105aa134c85786d88f0b3b240018f3b1de222146c2805712a2000433a886110be2394492893f11621a5484786471e2e1e1478a4f3b8006235e81b826d1ded221682a8f0c8f0b00043c28ef110be2494458907506fa1a2c82847858d1a0e4c828439b805e422c71840038006000434882928007361400180551c8a13d44424003800636147c8800107363c5c339800300de1a3c7868f050fb240dc77b886111ca24fc4af86952162187c788888504420c4435482630dee0df440b8784910b42a400048679c6e17140af853287370004348800300de1a3c232849104423c346c28f050fb240dc77b9087212e0c3c7898e450ce2015485b8f9080073c346c28f0500021a4476483971e2e000c14943978ac22212001c0010d2201c43478465092208846c28ec900ae3c3478287d9206e3bdc6418c8120ee01fc041908d021e000c85a86711e260c4479d839b072e42f41a040039276251446b893712c6219c6c28f0d1e0a41dc041810f1d92015c03f908d0006009c8268e9900021a44038868f08ca124411087d9206e3bdc6418c8103d6431c85c90cb217e3cec175830f0672391406880f3014607dc85184f6a19715443f650c780e2088418884f109d63cec7e790bea17307ac48b88d700e21a3c2328221218e42e485f50c780e2088479d87ad061e0ce430580d1014613da85fc37d07360e5c1d790bd06a6034400f8186a17307ac29a81750886164c0128f270c22028c27b860d043142de43088e5127e42d283bc86111ca24fc000869100e21a3c232849104423c3478287d9206e3bdc85a86711e260c4479d907721721fb485b50b980021e843748e770e16198c78850b7a1721ea27e7c54f1f9d41de0009077213d42d600086952162191c7888f15213e42be35490a98dfe3c4a442c7c3070e2214053c673014d429e10e82fd049d10fe214843ea14b0874128431d843a19d418e509b8dee41de35490be863741dc0fb80e70635425e1889086a123044403e508780da08841ce8f3aa0ef043c81b8ef71b0a000400c90b5216e42fa832c00300f9029e49f895f014d) (ReplayFast.packedGroup 6 0x354c6a78d51023e4304851807d219a3a5442c88571dda01ac820907f125e2a0c85f824f214a15c42b684ed1f7e0bd417d837f0b8a19742e38e491d860d6c1168233057219544718ff312e2153440382030bd604e452450c78caa08ca860c467006237444698e23005242dc08f807d10b2410485f84831f7d42fe32b8e24a17b06041bb449b89361aca605cc0b075d42de0188dd100b209c47a6509ba13605ba469cff104e23d3433c80311ba2016413e8f23216e234c12782fd2173139c74a48d38062374401688b1211201fc2338fe508e23efc02488d2a16f3f543828ff0a16b00c46e890af88ee3f92851c67900b2046484ec2fd00fa397c12750979f7e422e0188dd108e23f9283dc48308a500ce01982b31c7541de01c835b046541ce02f8383214941262d485749c8706048014a11834605824c1c529118900c6048803090fb00ec32b84f306b623c4426823289e714e421f4031837e422c7c18eed09e63a5402d806500623fb4245827715063d342af828b05da3e841c1824b115e0dec21e90a28063422c7c180310ce23fc42728e42806313cc8458f8310fa260c7a680310912390a4c1c55f00ca422c7c18a111902260a43eceed10fa3d340e28ec315d641ca508c46720ed21f604a803180ca00c47118fe5129a09cc13486051f423c8c2ba8529209209a4791864b04e63e843ec803d10fa1a547df847508a2132c7ea48d38cba0e6a43ec2731c621f647d044f39fca00c471190730fae3bb4279908b1f0621f446a88d320fe24bc84b8a111fda09dc7a6805f04960bbc83d4a1194223c8a84bc06121163e0c1be83831e9a09dc83789831fd921f6791887d06fa425c1c18fed04ee3d3284bc3a900c2422c7c18691051e41bc4c15049927241fc508ce35214521f61d7835b214513ce04f80611aa6353c13f826905063e847a68fed00be19d418e87d9125e24dc7188fbf0cd63cfc2428e5109da13cc84185e521a500c67768fe500623a5404a90af142209fc13482831f423d341d28fed10fa11d484e4a11a15e02a48458f831e460b8c01982b3142a425c7df9073008607141d48f231d86054c1ad8a11045a0de445186672092115429a816ea15f422c7c181212139425e234909c9c871c6c7ea49838e063fc2018d0a3039200c2432c865108500c60188eed02a6422c7c181130132016c7d08e431e463e84776826905063d341d28fed070619d44c14e43806202a4113821b05660d6c171897f1c8608b2845d08b04de3d3283bc48520ed424e33a907f1272430a845cfe5212e07147618289050a09ec7f68fa11e4619d471a90932115425e8578fd5212e3a5402e81c51d860a247f68675050a09ec7d08f231c6a227c497824f05fa13947f8494f807210a40a9894f139942be7f2847505123fb2854d07f0465428e0e28ec2a12f0a2484b8feca13b139c7ea509ba092228a84bd09721331c5c7ea509789d2423637f8ff0a1170a1413d8fa11e461f643258694a0f713d47f850779f7e3f9474a805d0cea07247d087d91e2e001c1c18ec303763bb2839c1c91f41137e02c904c89b313642d684dea02700e4809506f863e1a2482d419782a6065a836c74f0c81418e45c8878a0bb0ab432050558aa2115a827c6350da940de3068208a03719d478550138a7210ea808c5df0c31401e24c84d49ff7107c1f74ff58bc220327ebc71700013e8e02f831c91db23b447349178c92245a79dc5dd0aa93c860c688409e2f19243ec80a69e2b191c3e7869492cb00d44b246538ca610fa5aacb550e2e3bea789cef90ac23c0a788c60d083a0822778cef101dd3c36021896b8cba114a078c96b01e13c2e176895a9287250c12540a389ee126405180d29e1319fc3ed855c9e0b08840124ef78c3638fa778c86b10853b2e24c84d690fb0e0c43e4ec98cc620fa763c551200d3a660328a829d03183c1044e558c061862722c49d210938be76383891e1138b61c183851d95260e10e8983214a211c4584e25895a38fa6f1c05d1c5d320e33a824e99031a1c2324b558e361c2479049758cb21a924b5d073049525962568e3892c71fb439287ea92c3198c229495d85fa256e0779073049d253e824800e929b1a3c23240e981d221024a2c05920dd24fe1fc8ffa863719d418d493580b22202499c22120b924b63ff8ff4924b0fec809492380aa38ba490c05912b1247e02f8fa2923b1edc740400d8436003247fc7f91c5907960e781e483f307440fc41ff83a207fa403c7f1100d08be10d822e845b086c1164233843608ca0f3c1cf03cd07a60e781e883c3073c0f041e3839e078a21cc429087110ee214843a888310a422041fd83a207f20fdc1d103f5094e10e825284970874125424f843a093a126c21d0499206e3f9881a91cf11bc5aa489d91ce2272448c8e7112121de473887691cb24b447f484b91ca212a430c8e510c1211e492884691fb253447e4873929a21ca47ac96111e923264b088c8916725ac459484592d6211247dc96b11f51c8e4ba872291bb25d446e415792ea055a466c9751199246e4a2895c892f256c24b490392b6240a431c96510c520ee4b1883a8e47253c391462b926a18aa47bc9330c55169e49185a691c3247c2d348df9242169a46ec91b0b4d22ce48e85a6892f23dc24b43cf91c20f3a43cc8df079d211646e83ce82af21e40ab400f908a)) (q (ReplayFast.packedGroup 6 0x3e0c8808143029a388c2568fd4895f06e405b44a79d2a00c46e8811922050be6076909683bf026412580eb03162102076c0ed1fc9065e325802d0cea015442c885720fe24bc00682331246320c852834507e60bcc17c80ef833a22d416140ed81da388c74a80311ba203bc7f690b71faa046485a81de81df03bc0768e23016e39247a680311ba23a5423d819703be043c08b81191f063f540f584cb01ae0ac41668f23005a424c00641df81de43b20cbc0ed1c4602dc0268e9500623744321864b0c8e3c8c7f9837104860b347c18117010503be7248f4d0062374474a805510ae24bc0ef8fed0cea248c07790a51f0643c40cb8fa083bf03b471180b7009a0ae46a98d4f0cba120c83d8455098a13c47e740efa11224f47248f4d0062374433a847b218503b605b804d1c923d3474a80311ba203b47f6867501de3b1c7f986471fca11ec3e69091165a1a52077cfe51c923d340188dd101da3fb433a8e9508ce424442b892f00aa42940cb80ef1f41065e7248f4d016e0e0c0dc8eec81df39247a680311ba23a540768fed0cea424442b892f12423e0c844893d21e2430a076c65d016e013483d8499016e1974026848308aa153c83d82b9015203a627284da816f39247a680311ba23a5402a82b91aa6353c761802b167e3e8405b810f00f2216442b885d01d241043a283091dda03b430d86751fda01bc7f281551f7e19742418c8109ca13c4275856d0b8a065c711814f013203bc56e82490f6a09f41d7835b1e45065e02484d108a50556015847109e503b674a80311ba201547248f4d1d8600ac59f8fa1016e043c03c8857125e25647c180ed1fda05547df814d1faa11b47f2887d04fa3c8a0aacec31c923d340188dd100563a5459f8fa1016e0154087807910ae24bc4ac8f8301da3fb413e8f2306b6197415c867d10ba0c2487f40ed9d2a3b0c7248f4d0062374405b80550056043c03c8857125e25647c1814d213103a642b8081125e216410e90730706054c314824b01d2065a05bcec30062374459f8fa11c923d340158e9500aa42bc30d8621219e3f5408c807910b2215c83f892f12b2093c8528f8305d60bcc17c837f06820ac405b822d1e4502de0188dd11d8600ac7248f4d1d2a015408c807910ba41c442b874510b2218c10e8d4d1aa20ac41668e23013202e405b8841094a12b425384af03be05540b38fbf11c6420c2d3846701da17ec2fb858b1fc908b61ad822ca15f42bc881cfd5219f139415c50af8062374485780311ba23b0c0158e9500aa046403c8859219e3fb48208fe509e63efc2418a32a2030d0413e82b11c763c8a867c0311ba23b0c0158e491e9a2cfc7d08e9500aa046403c9089127a215c497885920fe19d471a90cf08f2320c8528f231f061a541758341075608d45144b3f9d862cfc7f6909900623744761802b167e3fb48678f831c923d347f2847b09be216483f8e9500aa215c4978c8305d605341a082790562003479150f18c9609e479150d18cd64342867ce491e9a00c46e8802b1d2a015408b89311bc542768448078967f00c46e8802b1d2a015459f8079022e0a1c7c14b3f9c923d340188dd105023c8c15c867d00563a5402a885910ae410449782871f06045c4ac908b0c363fcc32d87e11fca2cfc0188dd1005613cc56e8fbea11719541b18079114208ca724d0f11fda3a5484e8f8305721a248458fbf04ea3e84724865d22020d6c1ae8ec31fe61544026848308a9422e8788fed1d2a42747c182b90d1209d47d0826b1e4644040188dd1005e3a5402a909d1f06045c8788fed211601ec42c907f04d63c8c32b80331c4643c47f690cf0cae3922867c353006237440178e9500aa42747c1811721e23fb4845807b10b241fc820843f1c7e14d42528fe509e63b0c022826b1e4638ec15881eb219e061a880c0311ba200b408b805500f2216483f88d31fe6196c42e83090466195c7df90ff89061a943da83b2a1f7217418483aea1ef182c41150f1a13a43c20f9c04503e543c638c8f82a1df012422850ed8062020c6e850eb8c9600ca874c66b009e115a873c7d70765427684e82711fd9437e30590d8a13b0ae474a80311ba2427486f80311ba201541328f23005a01fa84ed09d04ca3c8a84ec2b90062374484e90df88f213947ea509d85720c440188dd10d12192c016885920fe08cc1a9826d1f42234c7f98e351d86189403884f1213a1bdc86cc41f10454276317863b057213ac27884e50d2200c46a98d4f1fca1f6484e8c81092201347e784570eea17ac2e290d582b614ca84ec2b909ca3f5442e907110b241042af84590b22140471c909d1f7d434e31d862f0ee5424601480552121002e0058082a1a3013c22a509ba13608ca865c4a51c7d431e17e8c82a18312047f8508d927a422404142b9857242347f650b98cae13ca85bc65d091a3fc284ec04d1d8d3fc6024839a9d9f12f446fc8fd11bd39261358f228f17197483d44ed89da1e2a524c6791d9d257633c892091a70d7486342b985723e0c3838ff085733fc40188dd1216e234c71182711e9a19e415c8a491d2a0264088895c949300c46e884e7215e3f5215ccff104e23d340188dd111a6388c85b82b91faa0bec85c4571894a153632b8e3e85f719e4014811121390ae67f882711e9a19e41438fa104fa3c8c0188dd111a6388c01490b71a9a) (q (ReplayFast.packedGroup 6 0x80c36d8a7f8eb6155a327ccc5197e047c23b808310b6240c65f8cc503aa16e42d886130c322a0456d80b50a1d03a60748a7f199e2fbc3278cbb00862ef40278c77004e331455f8477197e139c60b80550222427255fc043177a013c63b802722d608c2327ca7f17de333c07480270c9e2afc15d8c770082012c5de8c39198a11c40aa8ae191e221840054abf8b62170c21784dd14fe2fbc66784b501d20f5c1f482e5157e012c61c842f0b6216fc5708cc4957f16c42e1842f09ba29fc5f78ccf096a03a401383d707d20b9455f8bbd18ee12d43278231114a41e471f8ad788e2331255fcc77007e30e455f835b039232d255fc3d707ca2afa52cca1514b202bc56b50eb89ce30aa53fc71301d229fc0478bd494ff1c4c1eb83e905ca03a48758d071806009c8b08c8b009629fc69b917909ea1c0c6a251798e260f5c1f482e501d243ac683802718064584645804b14fe34dc2398c4f1856015417c8d2c94ff341c53f8ad988e234b253fd17b10b241046278d0703aa16c42df8d2d0aaa404c29c84ad1a3e121c56c80b514fd458601988a52112002c1d8846d22f143ae6018027009e010c026916119162f5462790eb22f745ec696517d80ae01e28bdc00b076211dc8bccc2b22ef139c68f50eb9806216442b907f125e38ec875822d0c3634dc6778275194e01644ac8a49185613d46a2517588ce020a55fcabf03920dca05cc099022602e2570c5550a722b8284ec231213a22928b8c4b508e638fa8b5c8a52112002a8b2ce3f1caf395c03e516389ce348a09dc13b021904de0ed81d7026d3c1623d8cfc81d345bc07483d707d20b940ec83df03b645c48b191651e0a0c8a8b2d16103b2076c4d2916b22ca35141778f05194d45964d2916503b2076c25884b522ee45d469182ef1e0a326a8bbc1d903b63c148b9517583b2076c0eb810d0a32009431984530dfa342a8b5cc030dfa301a8b0d17522c2300a8b1d17101d20f5c1f482e50b8607641ef85b103b6136c01282210646458c8b989a522ea45ac601517585660adc6455173a2e60bc41768caaa2e7170c2dc85b10b7e30441778c22a2c7076c0eb9162a2e303a41eb83e905ca170c0ec83df0b62076c0eb8ccf17de335463b91710576136c0128221064632444d282fd182e458e28a810c81d30f5c1f482e50b8607642d881db22c6333c5f7916f22e2137401282210c6603a28b8cc77057607640ed9165096212d465f8cbb004a08843198453091e1234148516f83b2076c8b6c21f004945ae5f58be517d20bb415a89a4a2c71c4c8b151699cbe01f28b2c1d903b626b40125163a2c607640ed8025043e18cc8b28d0701d3170c2d8916701d2114a8b3c48509060a428b2c3d707d20b9410f8c8b18060acc2e185b1085e13744d684ad09ca347a09bc1370219458e0ec81db1e0926960ec81db134a00928b0c2b517d123fe2f3840311fd457e05a81e6a2bb09541dd8294a2b7198c3308552a2b31ffc8abc6af0b89455611182210641454e2948554a2a30dc489e514f8eae1d9c32045f58be617d45c5514d8c6e18b43b945b58b9e452a162c5bb0b6a15d2160c2c507920b028a5c3f9015a079a8a4c5f50bee2aaa8a3c5e90eb6450a8a2c25b0749450e2048810a28317bc885513f8c761dd289ec6690485095e12b828ca2770eec12d828c86531e543038822864b0ca41ee8324a27318140d18574a26f1e54362513580d61192899c255074944c671b8532a23f1e9c88f512f82f61552174c25505d20c8a896c6032257108c83051298e860d92893c53102c144962d58574a2470cc414d86c1016a0b0a890c549129a0e8288fc1af07454476250908481df0a6c077511b8e5614ca88cc7fb1305445e18291159136230a889c2550645444633486651029443e14d83310585443636185d7100d442e2049044a213095c01251078eba2042882c66121b5440e3bf838ca203128407b9084a1ff09143bc83a484bf097c7cb50f1908e23da876c7ed219f1aa433086d4a16b17842038603083e411441190610d923e82849c0c3212542be152833b01fa1bd42118326a13308d41b950978d061a92849c0bb004941be3ad8fec9fe7198c22a485590aa24227f6c4071fcb17844084fd58302155a7dfc5dd0bc22d8c39c8b6a9f7b234444b4fa18d0a29a27c1c52d02c13d3644889089e4705e41bb4eed846a0dd2763c16306f121e643c88c106013b0e34287a89d3338dc3b94e9587c60b82724c5290aa538ae1ee82e09c47167c25e4dd1920e14fa6a9c345033935461f985d1016a35360b581e8967f0b7c517c2a90da9247e2ab855311c701344b048b584aa0c82431c0b101ce0cbc0ff8e2b0ca721cc44c40338cae00ca310c48b1d31169e32d865d1f790ec602a83b08a9f41dc45080828a7b00ec469903d215505661e386a480cf019c0ac44f18066047472c42b98c36093a018c2b909ea00c2268c06920dd12be325802d10b2215c83f892f001a08cc64183f3053612ba262c02d023a3964875400b801601fa257c67500b2320c8528345081e129e18288c110f10e5e3018822863b00bc31190aa85f300ac8268e57072d02de29e8652806302dc0e3803081db19d43ec8e3080633e8417c80311ba23a5402a80ed1f7e00bc253807d10ae24bc42c907f208239247a684af1dda0e0c18e891f049628bc7f68e3f05d6) (ReplayFast.packedGroup 6 0x2b744a6878f19631d3c3984beb97d633f42368d1697d711c423b8cf897d304dc09d871d0e0e348a570c61904312b7e2a481ca89e304ec09b84f117922b842788bab026e04ec5e4812120d22b7c8098e3c95c31c245ec44f1826e04ec515906901d219642e183e903b20f5c2d881db09e22fac02c8cb117d2135c4e1807d10ae24bc5248ae1180d2fa665884f117d6016409b813b145607640ed8f3f20262fa4603807d1cbe2922658c4f117d604ec5fc8137145607640ed846d17ea3cfc8098be91262301a278c13b09e232c464d8477193d32c609b813b145613c48348cb12026355469184771a61404e1eb83e903b6076479f82df027604dc1ef84f5029e0c844714d55805204dc09d8a2b126132c60148137027628ac2e185b109ae2b7c6588931193611b464b493180b224c45244cb19a4611b46854adf81d219641f481d907ae076c57044f1826e04ec515906901d219642e183e903b20f5c2d881db09e2135c56f8ae18d521b6457082de98ab1d3c4084adf805207640ed8adf043e00940258d5500b201f442c8857208224bc5248d231a16314425690131a612b7e0148adf1936325c63a8033806640f485f4adf8052016403e885910ae41fc4978a49191a00cc68544f1826e04ec51590690d0203a41f481d907ae16e41ef81db1e7e120c16f909d09e2016402b8cab18ea31541598549104e32c440c8ade89e319642788d5599361c2465544f1805201f442b892f03b6076479f8a49191a13c432a828d1aaa1f84352509d890613d40a78a32a0d304ec1b8813703b2076c5ff8bd11a36328c8348d031e7e0a42834c7091a76016408e8029095a11b403e885910ae41044978e3f0c3633764908cdc9aaf139c6134abf852e0eec312413b86e204ec09b84e50e0e34ea09dc3e907ae2afc09d49c3805200bc5fa413b826e41a409d84e7138504ee27283e907be04ec2738326827704ec09b8a7f8a2a238e50f8331142504ee07483d70b621b6c408848701d2076c0ec86590db218f401280270c6a238c27283e907be0f9435287db0fc204ec135805109ce0c9c82d81b9074504ee07488e320d2139409b83e907be076c0eb83230276270c3838d57195630bc33d8055124229fc458809921122fec5fa847100f929fe02a8f0a91c719642d885bf09921234471844f0db21b6c31a8a7f208541a62728bd90e0e04da7cac70717b13c163f0881097d300b40148be899bb13d46134b2d80964542570c21f20d12afe16f821f03b2076c8344ab78e062f62542c4731e09298e42c80788f0b198c3c24a2b824604745fc49c3822e04745f247858992436a005c02900150dc638c813684e70dc40c341c38d5239da09bc0e917de04dc6648cc5038632d41398bbd005211ec00588592112410483f893d0fb2270c65d8649215603b47188a8119b23244337867119ba198439282210f0a33524e1c1d903b63cfc4e18c77004a192c11086950cea3242139c137038609cc1c9c21f04420a3a139c137199233140e18cb501d209cc1c981d903b600921c9c043008200fc65d8c7710fa30e2139c46f157e2b820e1c137038607640ed8025043e08840e482908387331409b8cc917de03a42dc85bf004e28ac55b8c9104e633740e185750726119c4a643939456298c54041c399ba070c5de847b00162cb454042739456009c139868d177a11ec5428cbb0726070462c4ae188ce11bc23a8cbb197e2b6e331864e956f2adc23d846f177a2afe0218cba956f19d45158bef2186298e0138939127a41048448a6300162ef2542c267001631dc42c904120fe42ac21f823319b214d41a986610fba1ec21c9c05708f628ac01380170b720f7c027804d18ee30e48268859211241fc49e823306c633645408cdd0fba1c941c9909f0f561aa48304a818ce61f0434a4a63808600fc65d88e7187128ae324864b1976013c63b49c3809e013463b8e35187125160ec81db1f29193e2648452826f07640ed8137004a087c1eb83e905be18f411081370c9e03a432c89450db2121c8b38e3c928b0884648821f18ee0f5c1f482df0c7a19640ec81d507be16c41f286d70d4a20443f087db0eb61d7465a83a119ba061c1c28c3906b6270a477c75b1021193e0ec81db11dd04de3278cbb004e03a432c83e907ae331409b86a9128a2ef4020803f05be31dc61c86d90cae14e4252844111e2213414590771969251609b80e90cb21aa432784e500e6331465d8bef197e38f451586d9046e014209bccc50c9e32ec0138bef026e2ef42388945197e12b45158c3915c2404a515c471004e012c63b8ae1217d25163278cbb198a04dc5de847119aa009c074865917de0fa41eb81d50b720f7c4a2804b05be31dc32b800b10b2410483f90d71c7e10fc71d823319b2129405a853506a61b6431d877320c21f6c66e88190d462a124a2c64f1976331409b8bbd08e233540138bef1872014400588592082055430d826b1922251417e84e7182d04de662864f19762fbc1f483d70b6216fc020803f05be30e42aa8539145609dc66a83e903aa0f7c6488323026e305c17e8ab714c602340568a249457193c65d803f00822fbc65f8e3d095a31dc61c83e907ae0f7c1f281db03ae023413b828b064632d41b9810d06b6305c08a8a2a8c9f03a45f783e907ae013c16f84830d02010c5de804d0b6216fc32784c92086))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac09f8033180601242238ca717aa0c3c0988c2b00aa04640468c8b005a2ea40e6807d032e0a1c69b444783b2076c110807100490c3e38e8cce827f02346458d070cae00ec27c85b10b8613540988c2b0066300c0ea81db061e043c09f8bd508da015403e826d10b20ac482080d9008a313c18ac1551a5904fe1f483d703aa076c01e813f05c20362187c4f90b62170c26a8d07026230ac0468c8b0066300c08a8eeb056200f45ea811908da0154136c6570076396471d41318066300c27c826d199e04c408a81db03ae01ac19c810c84db02340198c0309f20fa41eb832d05c204bc08ac5c303aa16c40ed80d701a2012426a408d8066300c0ec81db043e011c0128053011a045465380331806011c27c85c303aa16c40ed806500d601bc5ea8c2b18da04641368d0709aa00bc06c82cd199e0bb438d807d1a6e215c497824b07060a04677426d80de01ac0328bd500a630ac08c8c6d011a0454653826d1a6e19d48668cef04f21c6c667426d98da30ac65383e907be0f94241827d0502333c1908cef073e0bb41c18af6811b04d4032808c822b01c4046c03318060186023916e806702a40468c2b006609b40308ca700d2099407440618066023461580a900c234dc035827d01d101860308bd5023e00a402c807d10b24104019808d185607640ed89651a0e01ac79f403380c22f54014811f011a2ea40e68c8b006634dc23c8115194e0164380807d098a12ba08ac08d185602a40ed81d700d203a418788d68067322c0198d0704da0fa405483d705ce0452136c061026b28ac5ea411580c22f5432e811f011a30ac27c85c30b6202a426d81d50906114c09d8011027203a2019c06117aa00a408f846d006642fc66788f104e22184653805900f901860468c2b0152018409a80e9062a3514380864a811b09b45ea84f90b8616c405484db07d207641eb81db00ca03a42238d07095a0454314808d004a0104173411584da2f542458a42811b13e42e185b10152136c1368bd5088e341c256806501d204540ec81d503b618a4012808d0c970a2469b408d88d6023409d462993f20a242358d36888f01940218447090a18cc229426d815218a41368071017109b61368cef0c5200a40ec81d5145609941389091191634dc42c864b208241fc11990bf11a638d41a98d071a92313c0268551030d09b613686299456424472f8099022a01546538a1918da0874014909110b2215c820907f01d60bb46678ab1214a41d43148d371082054c1438c4f19de2ad413e8c8a956b13e42e185b10152136c85f88d31a0e169c026907a95630e0c677828714871c5c69b4a19994e00a402a8a2b2122216442b9041148624bc852837d1431290e30d86750cf634dc6a78549090638946834a2b88ee34b250cc05503b2075c03781b70ae600c486e81c119dd256e17e867912b501ee233807a81d708743a2892f049e092c0758629031620ea50bc5fd03fd04d60ed81d700c204d40744a15997e348c5248c9a940f28645034a0f941e28540888115179128565d5811917f1283e5d68be5023e30924a1c4b5156913c605c84f100d62eb2278cbbd017201c45dc82ed07be03741f48321175604dc1eb84f105ca2f5415b8a0f029e1bf42728bd889e302e422e8a1509e219643408bbd017201c45dc82ed00de2ecc1ef80dd07d20c845d58099026e014c1eb86a512862f0414087df077a0b7c5f083891561250e1768bb30706250a50ac4f10cb21a045de80b900e22ee4176806f17660f7c06e83e906422eac09b805300220f9415882b3176e0a041218bc1073e0d4c1c18a1d0496053c457848706121a943da83ae89e302e45de807117722eac04c813700a6406c5e84137826e052c2788113022e2eaa278c0b909e201ac5f24a058056071c5f344f1829604dc08e8bad00d602e20a5c065017104de05c8bef00d6305c0888065177902e627880b9026e07540eb814b1403144c10c44f18172023c0ec81db09e218cc01244f183b2076c27880248c9f017478544f181d20fa41eb821f0c7a13c2247c6630086123c3274137817204dc11081d903b6023c01249a5835e1e741d14981984e0bb4651497f98ea0bb4607444783b2076c02180248277290c50280b5142904de09d80b903b2076c09b821f0082009209bc44719362fe405c813707d20f5c1ef82df00020acc0998321184a0bb404689a4888f2fe409b8865184a044c223486587d20f7c0ed81d7021a13d419144f185be1b62223cc9b17f202e409b83e903b20f5c1ef81db064230941768981004a010416f80010566283a1b8c3c10519059e1eb85b10d4a3c14146413b8e3a04da05cc13b06e204dc2238d1b01721c2469d40b9826e04ec1b8844717a2346c5ff81db03b213c41108025004e1a3c07485c30b6202e426b8d03095a00cc64386a90cca39dc11083d70b62099c11b86dd19d629a44088d410e9e1efc5ba403388da00ca05cc0e90d520dc42238bff03b607642788221004a1a3c09d813707d20f5c2d886631e7e39dc16f8c8704360acc05c86dd14d2346c2dc85b107ca16fc6a087310e9e34a430c86130f7a2b9a05cc04d18962f445158bff004e0754252844b09ea053c6138a17140225fc02a80990172059c432444783b607642788221004a04ec07483e907ae0f942df865917d21aa473b826b05be1b6436b8e3d088e) (ReplayFast.packedGroup 6 0x13d4491cc25022e45a449142f9816e26243148a19192232fc02c8a43008a0be461c4a43806613340ec81d503b604fc01280d9021e087c158826d18ed286651091731432015446b811700f9235e42b892f1906235a510c0dd14331c0c50c40b7931218a42238047016e2884521807307d20f7c65f84e71561290e51081171485288627a84e5197e23c608b8c24816f18a42238045131202dc61c8c450e06139462840b7888e18a402389890066020c42c904120fe23c405b8a210d5213940008d27001a198415886d8956b139465f4a21888e011c03983e907be2884558c327157d290e5108a190e06305a510c0dd14321c0c8294a198b8616e42d885bf22c6308a4c4c71b0c5226240248045197630e450c8c1700aa0be617c8cc4943313d43808cd49313290c314803303b2076c2238ab1094a134c50c8ab515b201f442c8857208224bc5108e3918fa325c10f8923004a01ac4c44ad983b2076c0298059004a087c63a4ab5888e01cc1138290943300cc0ea81db021e048c0688a19207a2882558c447148618a40ea81db01b23bac158810f15620034452908900fa016402a812f18212ac601981db03aa036416d871b18ed290e31480330e362682515cc7d1882199416d824306d20a52478c4a511e22802510c4a5099a134c65f8e391975286601982b105b6003463b49a183aa076c4d04a0585620362500c4cd09a633e24c4c1d503b630844c48c0e9343009c017802d197631dc4c4c4d313030b6c06c495d94d2256e2dc83df104523c63248e3e8c5302e403980710c520a42426c48115b5192e33c8a49049e0bf460b4629817201ac038806f00a604dc0398033052a18a4272887b0c96335465d8c91182e33245f7847305f5192e426864b185e1c0c613464b8c96215c49788d71246257469d48d799461c0c655487b890212ba426c03308ce12bc4e1884d10f611cc64b8c5f124622c4844917c90f721344e18bff18d2328c4c0887a909b309c2398c208c5301cc05c8071052a01ac0378053026e18a442688d7184e11e461248d791ae11e46318bf9193600a404c89a091af2ffc6348ca3130200a443dc09910f52136035806f00e2014c4268bff18d2309c651898111ad2136029807100de01ac38d84c5984a318c5fc8c9b0c9600a404c82ed0989192e03e9091140918a66648717197d12be26490828737121c27b431585aa133406b42738dfe2f420cbc13d010a02e209fc4cd1dd5021e32c86d880c307640ed863d004900ce03080331a3e021c2448bd4810f021c68384af010e341c03084670066347c0cb804100962f5462784871a5a34dc473813f039b23c44308082827f065c0208bd5008e300c088813f1855065e03080331a3e065c2438d36832f01840cb809517a9065e0438d070c92087c030846703b207540ed802f004a34b402982f9189e01fc42c9041087e435c29a82731a9103a60a280e8810f00cc68f848100c30184043895a81d719541b1909a810f018432583151a0e018400880331a3e021c0e68bd5005a00a46458c030cd60e6a043c3151a0e01840198d1f010e043c0748c0302222132043c061011200cc68f83151a0e021c0748c03013218a4653806100a62f544c48857032e03aa4c4c06100a601e2043c629194e0c54683806100a600440198d1f010e2f544c48c030132053466789a185da21ee075887a931342dc1cd81470cd60a424b2c4e50655065e17e819692b701ac61548d78052424404c84c581d6215a18ac06100e213146678ca7039a2f54017831500c2014c0198d1f07d20f7c035806f18560c8463682ed022e01f45108857028a03ac04c8c02898b0184262884d80ca2f52262c4c5194e18a60388060898b018431484c50c9701bc6364629862a34b421785b10b7e071c62785550a722d8a262c3151a5a12bc030805319de0e0c78b827d1a6d12be18a80611916195c0178053002207640ea8d2d00fe2164820907f087e13cc1198535189e0d4c0c34315839a2b645ea430f85da0e0c1d88e5f049507360328060827f00cc8bb406180c234dc0198d1f09ca1bfc6a24131a00a38ea08ac03b0a9a23c44268e3a81d301242658eea811b0fa41eb81d503b6034c06b804705c101860198d1f022a00cc68f808d216e341c01780e9199e04c462780611916195c09f8ca704ea33bc83b88a521120ec4875413f811a03a40988c4f00c2322c66780331a3e016409f88e9125e29240cbc4e51a8904fe0198d1f216e341c32b8314826b087c0238024826303a40198d1f07d207641eb81db008a04c48b682e0826307540ed80d10a2a0362074c0331a3e42dc683802f03aa075c0a3827d050e322c677865701d2229483c8315189e01145008eea81d3195c0ea81db1c7641dc1588c4f008a0342046c0331a3e300c07484e709ca30ac6a28099011a2f54088805504e2256c653411597aa02361f483d703aa076c141828901720b840a0803d01a100ce09a80331806023427c83e907ae04c4170813d022904c60988135051234dc23a8d2c8263076c0ec8033180604fc024813500ca009424281311856023427c83e907ae075c4d0813d022a262417080e7067226d209ac033180604fc0248131185602346458ba9039a2f54016811900aa111c653830f19de04d403e885910ae065c83f892f1a6e234c86e8add1a921f6c6a7430f97aa)) (q (ReplayFast.packedGroup 6 0x1964340846703be014c039826d050239ec0b38a7f0db509b613684711262342a136cc65061e339a0efcc11126230ba06cc0b7088e036403584f281b301f4233803311d603642728bea81b3170c2dc84f7006602dc09a407d85f602dc019800307d207641ef81db01b22484223848709ce0c842729173136a0094029806f026a0f7c1f4832122e626cc4db813700fa216442b892f0e8a1c1c2e185b90b6216fc6038cab1846077c63740d9898a02dc223857109e602dc22380d900b2015460840d9816e0bec47881db03b215c40128061128a1314001803321f2036438e8cf881b3087c001803321f202dc22382fb005e01f442c8857208224bc31480d9094a153471f897f0571036605b8447000600cc87c821f0c5200bc03e8857125e1a0417d865900e607540ed80d90daa0ac40b3826d08b225fc127824b0d4619ec1be87af191d18a60ea81db18ea2564314826c8ae31314001803321f202dc22382fb07d20f7c029806f00d623c419088d70ae20a044ae802f00fa215c497871d1429257662f8c971a16338433c90cc91af007434086590d521bdc320845d11ae1a922b8c8f10ae21c2467c8a15005e45a22b8c1d503b63234685802d04da01f4158885901b241042b8495998ea325c0168e570a99131605b82fb017204dc4ac805317f2111c037806b0052326c63184c5184a0c3c67249598e3a0bea490c02d005e07540ed864b138631f42668980863f076c0eb831f00d20432478c12311e1235e2dc83df188d192e2468ada85f702dc01982fb198a11dc2388cbf109a32ea17dccc511ae01ac60b80b7088e01bc62c8c9100b2087403981d70c9604dc5f780830052026417d885919aa13940a7846308ba2914506898b1e41192e46b83df016e111c1f4806b06420074648805900061a0401986590b72268487c807f1976216442b9041125e42ac3258cd919aa1aa437b86410e4a208a46bc0b7088e324402c8003006607640ea81db017200944d090f9043e32ec63b865715ae01fc42c904120fe153471d8629894a281205bc0110172012405b8cbb15ae004405c8045016e30e40238c77009232ec001862904ea32d443e8cc48c5302dc00880b9004e000c039803305f2324465f861b19aa428c2798c168c371a0400880b907d20f7c2a784f5064105562dc83df20c102de00880b9000601cc01980b7048a0be40aa44f3825e21920aac0590d02011c0228049004e005c019865917d613cc0aa8c33188a048c03e826d10b2215c1589041125e153452484a5040e31420aac04917d6016402380270066413442c8857208224bc52486290246186c0aa8e3f190a34c4252826d0562081a30dc0470066186c32b824f191a0bac2a74629800242e468b454f802e19641eb85b10d521bdc4ae86d5019a1b5a279cbeb00b200cc6208c7d19f2048c82689312116215c6858d0f125e1aa432087251a2619ec49084f5184102de0018681002200cc32c83e90b720f7c2df84f3016e121c60f90670d4a18943ce81af0ae902de27980b70006004405c8047008a01242a7812304ea235a2a7c003002202e402380b709e60124013862904ea153c041885910ba4104184895919c242e463d4959802202e40248045008e235c2df85b10aaa256463e85390b7216c430c861316f925661ad90e68a9f33f46428ce70cae153a491c65720ed18a605b80110172011c0228c330092310432b8027000600cc2e181d50b72020c42c904120fe153471d84a50562081c31480d691af33e4622800119ca21f468b44f3816e000c00880b9008e0114024802700e600cc64b8c3518ea195c17c8c9b0246020c42c904109e6327a314c12f09ed0be634080110172011c32c84870d4a0f1c14640b7816e11c464f80030022119c541868101720124019865907d20f7c1f28beb20ce1a943128275134902de00880b90092325c00880b9008e012463e80451882000c2338681004e00cc32c83e907be2fac13a84e720ce33843528c210c4a0d6c3da83b106fa43ea001c0330c52000c23388eb150a000c314803308ce23ac05b8d02826b051409f40b788e234a2001c0031402328c02c8629199202dc681802f006607540ed8135002201ac17c88d7184e01f4643885910ae0b6c820892f01b225642528ef6826b000c31481d903b6248c09a8c86924718a450080031946332402c80b71a0600bc4c4807d10b2410432b88d7008a248c6254a01800618a466480b71a06111c02280471896321c32b8989010634a442c904102a9262609181171aae346a491c4f31a51235e05b8d030cae00bc01981d503b60be403e826d10b20ac482090cb01b10be60878123027e346a05bc03303aa076c02484d301b23bac15882db190e02dc2238ca2816f00b4087805900fa216442b907f125e38ec524861b19ba34ea001c62900e600cc0ea81db131202dc013802f005a00ac2238a011456036446b82db000502de4c48629016e0be450c84470092139467c42f98c5202dc17c8447009232ec3818d0a85f318a44c480b700660be446b8d230e0632fa17cccbb192e288402c8cbb1842045c17c807c91af198c86042f9997645cc46b40b7931218a401981d503b602dc17c801100a601ac49184cd09ca04fc06c810f05620b6c03e826d18ee25fc46b4923997e248c64d42f9816e262417c8a1989ca326c02c8ab509ca) (q (ReplayFast.packedGroup 6 0x10ac24b49ff867227fa4d9c3f913a122b630089b28a9f18042a74865880622b23d6c3fd10c915c630587ac862b177c2b84147828e0c522d3c6590b4d281623890d694030fec88647b79d6e1edc3e187c11f31268630689a085f7199417d41df8cce077a4a6c5ef2285220e038894c809f013c44149ff88461bc412c902493a317648af49c3a10623ac16f49bb880606043b48376936f09547cb49b58c0643624d9c4990a2613da4d2c5d52295130e2ec84c293431084085820893171a2c2b5846493133b2426b498197fa2fec2e2497f836a3c424b2c34707fe42624aecc0d03f9194e0ff86530251256627b85ad0c31251619a893e926315dc80a48b5883622d2490c60f084a208a478c5a90b661d8c7ea48d7834e10741cf48ad8eba203a43ec3e307a608d4170486b87fe3a541ba48658bb6079a3d6c6ef0f26207a2b8c4990a26136a223ca6d015e2d821bfc7ad0ae2111c5b386030846109454e840d07a241141bf8b6a907b1414093437f95fe28cc073861909f2144c1098b6106fe29b435e87828f5b111c5b3860308462bfc2128a9d1466039c20685ab0b8e178c2ef85e114da2d845b580af07fa079c443900103fe07e42fd818916ca15d43ca85b990622da22b8c44716ce108c57f8425153a28cc073840d0d6a15c45b085b90b8e17742f185e116c629b45b580af07fa079c4438891200225c40ff88070bf61ccc3a18fbf16ca2cbc5b483c50c371e543f345b9888e2d9c30d857116c21ad42118aff084a2a7451980e7081a0dfc2dc87838bb202bc314c12710da21bc80088fb1c4607fa30dc44716ce180c27c86188b8701a479e45b9842629b22b8c44716ce180c2a7c5df0a26186222ec45d09ed13c60268fcf1fe5111e519842507be0f443fd86110a9e182c278844709f2140c5b084990bda3b2c26d81f50cc63f3c0bb84548a9f109418544f1884a2a74206842315fe28cc07385f703fe2264439889510ea0f441bf812709e229b42da80af158e2d8441a8b6b0a9b1b4c40944f1884a2a74206842315fe28cc07385f703fe2264439837f024e02a43059001124e27541e884f10c2a20d441b8b6b16d217bc88591430cc21d6c3a78b630aee2d943ca881f0a7b1a1c279c6e90c8113c62e385c903ea05ec5b144c582f607d2261c0af03cd111e54e840d08462bfc51980e716ce17dc0ff889910e6111c2868a3288bb01ac7b84447815228cc211837f024d0cde3c9833686ff2bfc1998a32863f1094740430f86fe0bfa17dc04705b6090a17cc4990b8a131c27b42b98986133c2e24273825e4252136c7f50fee20f20efc04d20a9065e3108605091619747288f0d0bca14a446d41678bca12644c1414b8cc227420a0c6730f6e1a5209ac363046501f609a8bd900fa09ca09ac4e500fa04d45e8413f8706029a09ac717179101f6001827107d20f7c03e84e712ca000c019807d090e0a1c5e086590d021a943da8bb909ce2eb402e84e517b219e417e824f115e246c09a806f0a92307c5f0855f070a432209acbb900fa139c5d6803309ca2f6417e805d0cf2093c455907f0006121c1438bc10d0209f45db86590d4a07542dc83df07ca16fc5d9839f0706297c0a68a1d026a00440138c1f11a62f743ed8574826b00cc325813f178a2eac056805280fb01f427a8bd90e0a2f2203ecbb9175a017401985b90b8613dc354807d05d61bd4001827d176e05041438bc1179a04d412590dd07062f842a48bb2826b2eb45e48033115622b44358135178a43e45078d85175504d62348134828300cc233848308ba11645e28141026a22aa0a0c1d903ae093c125867b06fa2f840db87ad0fbe2ecc1c18bc080fb01f42418bc5179a119c01986a917921a0432c80030b7216c413e82870d462edc5e0853d17ba04d445590dd17c21c9430c86410fae184c4ff41358076410483f854d00a61294158808680fb1a0401986a900061bdc40b88d70cb21a9464082870f6a1e542af8bc117c20e1486e87830f0d000e01985c307d207642dc83df03b6000c03e84f1177a2f340a08bad026a2f240a590f9178a11a40b38bb906420bb40cb81df136a009446b84f683bf05040b3814b026a00cc0ec81db032e09b410f81de84db000c03e814b09e200cc87c83df02820fa40b38321177a2eb45dc82ed026a065c13681c7051909b65e28bcd03b216c42df81db1762155429c89bb03bf117401241978b8616e430d84f682cf000c03e8bcd026a2f240a584f1006643e45e28469088e09ac0228bb7176221f413a8bc0829701f4001813517922ef438d8bd0826b05041f483df20be000c03e84f10066052c0b38683032e153c09a41979f2a2ef20b3c00300fa2ef45e884e5156d052e0a5800300fa00cc27884cd177a13945ec870317a2121c0ec81db0cb21a0417c8061004a1b5410f8166829701f400184f10066004409a414180d6050443284e702820c7c03e800317b22ef43848bc88283000c03e812f09e101f60cb807d029504560e4828e816f195c08a407d806602dc03e81d50b7216c40eb8ae081b306fc2ba40b7802200f405c407d828204fa029c03b0cae38ea001c0b7000600cc2e183e90b720f7c22380d9017201ac19088d709ee02dc2238033000601f43258053192e11c464f405380060bec03e80b7088e036409b80b900de01ac01983df07d20c8446b864b1242) (ReplayFast.packedGroup 6 0x223445c89249b0b30e415e430f912a226442288c1061d344e3bc87ea955f224468949ff882a105c557459d911a22e4160423f8b3a08fc4a6859d07fe08d46c2825b0d921d9c3ab875d13d22e3432089ff1aa936162ce8769047e17bc1ff820b02f22df45838d27154a07d45b980e7082a02a419986290d6a450211fc2350b3a0f044f48a75047e163c506837916e60d2c0b181810a0a17640578c0316fa223447e8d850d6a1b3c36484bb0c8210c422d8b669b0b167411f8e38992f1dfc611c52510fb17ec4ae425b854a0ce4170423f8b3a325c08782190b3a397c5c689e907fe361453a8b73015e043c1e0859d0a0a08643b48b7d0baa397c5c6823507fe08fc1b9816302fa06e46018f2d111a0cb4439812701ba0c7c6aa423f8b3a27a41e0823507fe0f6c1f1887d067220ac5c8823f078235146118293011e096a6a2c6e91a89308e5ea867f1846453a72fc3c1046a1674087875d141a311c1bc83db069227a46f4cde904313966525812a9caf3dc40088f269ca303740934e3987fe203a712cd55171937a60dc8d0a84bf06ac12f4d858d9220246aa8d5792423e8406d4d5590562e426a7c1c505191a2634486f69a93182c83088230dd22ee26a2c6ef229d35061ff87670d9e203a3c1c5050f05300e05781e297c30ff4261459d97c216742118b528b3b0d4c5c78c0317c20f6c1ff8235141a0dcc399816317c22d4c5838425154a039c20683dd171e0ffc1a9810f10fe06040bc8d4116ce2df453a8887111622442e983fd2002241c4b881ff100e167435a85450a860b841738471065a02a46734d4182c605e453a8d3b87fa403269bc52f0f1e1d4c6134d318c0e44aa696c6f50655349e1ff8179019d348e1a3839e9a3f10c47d24d1392e2201a687cd9f1006366a685c101206d33be1ff8cee9a0f362472381111bd133e61f182de99ab039c5524be199aa2f845c74cef8482196c1ba4ceb8a661712673c7ad14960492672c7790fcd3386305857109e6418266ecbad124133661548c2284b7075c0df81c5206e04041a481610b7a0fba11fc1d70ff601a44b2834704b605cc11f4cd593d22e3c4188b53171a182c83088230dd20cdc667c76119931a7c3f64cc58d460a4a65fc6a316cd2fe607382510dca2fe444c423f87fe0fbc11f817d1da932ee120886a996b3ef41c74cab9be2365c0888e60994f0a5c14780631e79303e2118c0e99471e5c49041b5836a0e8a3a5cea50e9501a6307842500d1303606d8c0d0dc203741824c9f8f4e209a64dc6e5222d325e201854c992318144414c8f8ec606041bc4c8d80e6072a607c6f10dd6303a3b8c7970ee22042645c75d1299321e11a8378990b0ab461146298a0a17443144c83893e1ba435944d184760de2034c06909a22f5263ec3dd05cd31ee12a88d698eb05f41b94c6f83822682636c1b7039531a635187ec98cb10c425d4c21844a30820d4c1a913412fa61ff82410ec20dd2128c5fd17d106960d2825098c71e5c87b4bf991820c1a067c0cf17f1317e3a98376847f0ffc1f78373047e3b5262cc2410ec20de2444c60b20c1041e44488988203041c0804bad95860cda515c10f043121fe59b8b5318062eb443f8acf066a1afc5ee834714562e1414d8c4b112a22fc6208aa501b6235c0d386e1048a0c7c06e8302976710540ff4bad9696412c43f8acf0d7e0cd458383410536103c6258895117e2eb45d9892115492ece20780e703f20bfc1c483831eb52eb643f8acf13d22ecc3748bac97670cd435f8b070536312c44a8c4f01b61e545528bb31709312e1fd8875116e2adc16186c314ea02a45b9840102f22fe2084c1091f9930be0ec8349201d21fe61786e9189608d443f8c4f90622e3243fc0950d461fa4149876110fd30be627860b07fe41841ed8235185e0dca628c2ff079a0e3a627c0db0dd22484625c9e9175b20c45c68bad066d041634e8c1081ff041407f4c47847e05f41bc4c45912a22dc42282bd0686089c1b94c4181ce10545d54c399172223261ac0dd063d24ce0d389a0820304040124069a10e24cc034831e89a31344499806d041130ce14c83ee975b1d845d64c2f82f2086207fc0ff004930ae2e98806984f0d2c3984c2586961d4c1cc4c23893e1aca610c3490049305e30781a5041130363078c0c98231d843f24c0f87fe403c80f834b0c8130360dc820898072f8459b4ad78bca110c56b855297f317b40fa4bd983022f625dcc7a517712fae80f905d07dd2fa607381fe974306540fc4a8b9516130c5d046318c6218b43d74be78092115a5f2c60b103d2f8641883c517192f768258b0697b3110c2ac4bd58c1e10944134bc18de219025dcc7a10c812ede825834094ff14ac2a946c38d8629fa5d9c0e717552ec6154849a975b1fb43f3869d066d2eae2fd81fe975314447134ae78dd6126a570c6e101b52b6e15486b295b306542fd81fc95af16ec26a4abf8302156255bc5db22952ad63208a8504c20e82558c34714192a163c8879b0c8129fe05882c294bf05e420081f4948b08d414b4a438c0a13da431c41510c503c602e80f091db11bc476498989322622498c5f3126105063238140826b195409a4a2b883e447a510c53122712866044913a942b14a48974a0f88023c8a506c3ff1dd9137e23d84de845b00dc11641d380b2431a0abc1d302ad1c8e3fa8722892f)))) (q (q (ReplayFast.packedGroup 6 0x24ee3ad880c90a7427c26c41f394ea027459b8b0703e6214c46180dd1276103c5f8493b853626f42cd88bf15c20c122cdc0ad10ea3c842cd914a9187070418f485383e6043c1a089bd10a60f2a1abc0ad07f2073c8a581e10b360d5a429c29b015a0fe406d86e11276103c4f48b4b1872130c5b98a5f07a6069c46b831f048a037418188bf118622dc4298c34987324ec2078b4b053602b41fc888d10e622e461ac2c30e22069c61a8126927724843bc80db0dc20a6c05683f9039e24ec8a581e10b363c8445f88cf060a037418f8189034e0d5c8058b4a92770a6c2128887111a22f445c8c0d057a24ec1ad8359196e06720f9c09d166e0f2c0f983c71c492fc61dd8b4a83e729d458380ad039e043c1a089bd05363dc47ca85eb187230ec0f98bf106aa37aa61dcf71053602b44d2914b0b2a166c790897718762df21abc35b06ae418c15e4c3b9ee22e4471286e510361d6c67241f3815a073c1f9809d021e223445c82c30d6a2034712875b03e624ec0b58b7c92773a8461d835483e7011449d81f29f2b3dc414d80ad039e0fcc08780d717e237ac1aa84c316e50d561f983549ee3105c5c84c39853602b41f989bd0bd6204c40886b5058622ec7fe89a516fa1d6c7124b5ba21e30e44e84afb96b62bec2098b289e430fe40e78875116e21140f0835905790f2e1e58a2a98c71a8c14a4c4f916a0f8c4db4bc1883e318a1e5c3cb171d2ade39987ec924b0a3c14a8f3f0fd9159e1a689b6879729d462783c707963c5a205c52d0a560d421e5cf71013a102c0eb8b53084a036c490878d124a3614567856707962f02492c7fb203e24945838b4b159e0d141fe8ab71116232421b869f1e422df478887ec9ee3328c5a94355910e22340ce88b906a93cfe020913c86ab0f341aa82bc9aab23340ce82991342042c0c48321048a0e2a1e5c35d1aa90e561ca8320860f1d441b74303860e0f2c1814f2d8cbe0b8a791c1af0c0a42822adc9e916e62df419b84490ebe156a790c16b22513c5e04e8b369e231d7c3a884369e1b196c3ba4f0b8ebe1fb2782c3f50baa05ac0f24ea5844e1ad41704ad988222b626aac0ad156e200c2ce4c7b832a17ec1c68fbd03f92f0635f8748955f40c41b2474d8ebe19023a4c5db07fa2abc3d6461f8042005c0694567959e02b453a44d18e9a187c3a444378dd62f0211fc4590a410276752823f013a25343ae8b8d2096355211fc10f013a086463d823f1b0a2d2c1e08acf14ea02b42108ea508061fe40eb901f11fe2df44d2888d1172159c40884d1101e10dc2d486b506920b0407f8227041206e41bc4567847e2b3c75288ff16fa2694443890b013a1d745c689a10352412c0c48b850ace2e4263dc3c118f53bde6fe87d31bfd38e601f828c97d7407c0858e3917d531d611d8c749c7306cc71c4eed8bfa10640fe4a178832285a2adc5e509ba16ec2ad4eeb8a0a02c409546c58c1e042c4d084990dea1b14764c4f70a221522763c7331d8d3a967528b528c7718ec31a87ae9d6f198436b4ea5a096027273dc2ab223939de24f898282130424190911d2211394e33286d69c7309641924ab5868e1d843a98ab49bd31ffc87141b38dda1bcc32041b1836606c40124c7b868e31ea6c2c335159d326e2019106991b313c5c74c4b8bca394a622d01f0bde45046ab86a901b5297e2f588130d8e355a04ec3c1013921fe29885c48d87144444146298cca0dd222ec0b10c51027604e840103aa1b0c3fd887f0bde450422e842501b6407c3548d5688bb21fc04e894d228223fc36184cd047e26f44f48b7d0c16351422e44cd8bde297a22ecb07154a105407386b5021e02a43148b730932133422e4a0f86e619a41bb487f813a082c11f8b07137a0274552841501ce08fc5678b8f0d7e0a6c1a9810f02f221fc6258b6710de225428581f90252062464646c397221b0c04e894d0eba27fe4158b8c8d871b0c105809c8d8708fc04e8b0713fe2b3c3618aa503a20a6c5078b8f17220d0c3f883fb138209424dec9bd160d1b0e399809d080208fc0bc8b8f160e2b3c5c887f107f626f414d84170d862dcc2f6820b03ea2a9405481d1188a094255cc0e7157130ce2eb86bd100d2ae664d82509383226c1e74063851e0a5c031905a813b027453a48e591ca12f24dec32f159d027604e8de9080639dc47f880f10221ad42f58e391cf51d160738628886f30cc6c2409d847e2ae419a80ad07f227044de8de9080639dc1a988ff101e204458d86b50b8e17ac4d28b15110e22342828873117223f44a284bd025612ec16182c10b42027402a802d086e0f34113837906ea058c1a38afb0466227c3a2883b01e6062c0ab4e3987f202b4197829b1c723a0661c82c29bd337a453a44d182fa1342123c249048e43c26c2c3f906ea0ddc11381631b0a07826f4c1cf1cee08fc5c78b07159e1fc41fd8ab7015a0cbc14d8887111a22e415e822706f205f40b98e8106ea0f444f4810f1bd13a563cb83a29d030d0c1a3819d081e2d2a73bca751cee39ec05683f90ed2100c5838b7d134a223445c910f0d6a1b044098b729cf708fc56745678efa14942bd85f90acd39de11f8b8f160e24965678ab7065e0a6c056892494031b0470841b5868e06d24b6c5e509a91b0e1fd8a0112da1b0a72fc68b0f552d6e207841716b538e61fc89a51515229e453807e924b) (ReplayFast.packedGroup 6 0xb2e10580f2858f101c62a4109880e0fba079c109209603ca0f9c1bf063d03ce53a810f01e608620aec333160d03ce78b80f3021205740f983d10c1e208c0e7840707e22c1c5c787f105960e3c5b980691696130c1a2840f110e06741f884c3111a21cc057840713d22c1c1998505107a323409580dd05e61e3403982c71a0d0b2e2038d5300d2101c1e8860f104632344f483d10f1a0b1c16586d119c10b2e3c689e905c608e467042c7878e0f4416b828f0d3e33820f9c09d166e057407982d305960b4420381f3171e2dcc05786bd191a1d246f383c706ba38020f9c15d01e60b4c16582d102120f442038d5500d232344f483c70c1e418441186850dd2337434f8293037e1fb4477885282bb29d40878219058e057408480f3013a2cdc1c78b4b068a0fd45b984c3110e2c1c0e7810f06a20ccc0f943519242036c5838b4b081e2cdc1a2842503ae1fec5c787f1033a0a641f7872d06a2007c00a80d305ca0b7c35486650da90e3e5578b06858f043c10c815d021203cc2a682c6871b0fd41c642c7960e0e3c5a5840f013a2cdc1a280690c1e10940eb87fb171e129c5be85e5058e037460b88c3063e06fc24c828d033e171411b840b10490b1e04e8b37071e2d2c1a28b07081e2e3c25382c716f9129e2ed87f107ea073c3a18f0502d6221c4458891033a23244b8829915f50b1e1c785e501b61b845c787f1160e2d2c207809d166e0d14307842503ae0fd40e787fb06660b1c253438f8a9a354a0aec10f02ba08621c6c3cb1e0909b6010801d0219057653a809d02ba2cda0d8c4250ff6075c80f8c9f208904a603980950b3604a20aec15d036203cc084832d07ea2c1c5a5834503e72d2c20789eb13ce073c21287fb03ae407c4008817013a153406d892116e61de405784c30a0a221c44688cd10e620f406e831f0dd206241c6838f03e624cc179824910720cdc0ce897d0c8609b20d8c0f3160e042421287fb03ae407c0ae832d13a20eec2c78b7d03623c122c7c4250ff6075c34441b1834e0c7c06e858f0e66328c5c68425110e222c45e890703622df40b585d5202e2e143d38bd514560e922adc79521410576087821914ea027459b81091aaa057407942c785320fbc20588da82bb2e3c4908c8d07ea073c212832d013a1fc45838b4b081e0d140ae829905920aa416383cf108a3ff445f8f05098630342ad415d878e24843c68069084a1fec0eb901f07de0d440ae831f01ba338411c869f052601cc6738d578fda02a433082e69aab04246a9cca31919327e3648d5698df103c6a94a8b8c1619045dc86ef104d28ae12286e1060526863d390a0821304245c8472f8e5e14c41a84109821228aa499cb37171a0eac5a54343869e0e82113c33904aa106c812410981e604242038b5282171084085915482133894079822714ea10840eb8339054a2d4c3fc83ef203e0d0c16f823702110d0e5a9854d0bf2073c499809d166e0fd45458343110d042621089a102ba04221a1cb4b03ae108415287f907de153419c810f06860d445f5c01f002a034a1a1c413068610843f9874f0e5a35541d487e686df0f941b7483d866620f239ec3330e792a2e1fa8f051515089e1138a2a95f7201c75283668d13407c0d84227844e3892276c7f90bce14a42764227960e2e445f580f314ea027459b83f516a6101c2a68b730986222c464888d10e6073c3f98b4b068a2bec443819d0bf22df40b580af021e0ccc3728505024e04ac179807318de089c351820316ce14842188f5c844f0f1c2038227052a0a5c36482fb0d1237da637c4070bf22df42a68b7316960d1463782710d46080c5b3852108623cba637c3c7080e089c1678c3a844f0f1c407873306ce089c61dc625052530d6203854c97d72c1c0798b53080e1534557c33313a3107404e8a75166e2dcc1fa80af098614144468873024e03744bcc1a7206d23be2749036919f1e743f545f98bce23ba2a3c3330a0a39421e5c16b155d06c60eb87f90c1a17ac24c85c50b1e1b4c2968547036240ea188c03d01a506c606680c10362342a161c245060503ce0798ace83e7027459b83ab068a221c44688cd10e6049c06e831f0c1206248818b8481e703cc53a415f86aa0cda079c1f3021e30ec0af82191b0a07dc05683f905d6027459b89e713d62dcc5a5834513a217643608505110e223449f8873117223f477582c1058612f402a822901e5057e51581f306220f2c61d809d209631bc71289a103ae1fe42f584990c1a17140af8421021645541aa85f903660d4419383d517d517e63a7872b0fcd0c4608783110431166e2858b66862330ec0f9904b06210d562f58c34862307cc21081d7065a0f2c2f587f90c1a26840858499035206242e2852306222e4404e8b3703e61fcc5a58b85068a104c3c085f90b360e341aa829906561b8440d8979109e15a21aac0ad039e0d522cdc8cf11a2166c4bc82990d87327c40d431189320c4436184f699cb0a3c79f8294996f1d6c3f34c3b821e30ec10c4c9f8dc20caa61dc93303e530e60d3831e90d31e6c1ab429d8e4a1eaa079c29d0b4203cc4d08869031221040abc16502ad07ce0f98a2a986b1b343ac880c9573107c64f43578bd6204c40886c70d9a41b21aac35506ad1cf620a8ab88e6b1cd439e862a97e305ac39f836495c31a0432041f383e62b3a4dec75b0fd9)) (q (ReplayFast.packedGroup 6 0x16ac398454d9e0a13ce8728ad889df006c0088186894f1d443a644138932032428a895488171094477438d8bce182c561880d208a16641e886ef20c10d9e2f3893a860702d4360859d13650b462b8860b05a21b1c56142fb8bfa40044b988bd03fa206c180818921fd0b461ab815f07a2208a165c0b50d822d6a164c94d220a4502161c6610db109762f38599102107b639f838c82531b942fe81d1068a104c3f9833105ae0a6c4bb88950251057612a80fd064104a645f881b094e0c02079c661227e1b52065c6590cc21f92002c0050252412c0ae40bf84ba0a52002c09d059600140f682c301e6032c4a691410cc20754094860b0bde412c08782c9103e1ba437780bf145639ac73087bd171902fe2778e37017d0b2633085ef081207540ee87250ee614d40bd81f505f60b240e081c905a228ac7148e331c8239846b88153006e015c0b68c3110b201fc233847111d63972168c5c309da187414842c9994e19fc3528941012a421c0e542c38252182c07981d50ff6107c41190610f4a1ba406584090bde407c53441f98cb2409a0f6c09d0196001409481f9209603cc4a691410cc2043c1a081ed0ee603cc4a685ef03aa04a4305881f09d638da0fcc0f3019625348a08661000a04a408787250ee62edc0f6c17b0a990496334876e819f17a450a40cb800a323205fc26d0c810016094904b000901b6334877480c71994121400580da027409480f3000a25348a087590e9e018c4b883c70532043c09482cb019e001434c8125017e182c06541258252396c735860b103e1ba40e186411c8e0e144e740cf84da182c2b880cb89e6207a031c74f0eb217bc20487970f261f743ed806305f607d40e28b2d052a1b2475c8f3c80db00141658a2b019625c45a583c7019e396c7358385070e391c719806d05a2416a067c1290196182c27a881e81970b2c00281290f2e1e545a583c714aa02745158b07019e396c06581250fb639a43128e47070638cc0dc8b3706be38a2092c7930f2e0e4c73180630dfe1c2c11c8e671cca1aa419b40cb983230541e38e5b1132230420780cb0fb639a45c78805159e0a6c18740cb9cc6032c37f82c2819f0f1c3c987950f2e170c46382950d4644d2065c3c712490016094904b000902de74180b71cdd001600282cb145502fe4d180e7137d0016092840b000a0f1c079810f068210144be894d22821b242a6874f05aa0b240b881770fd61a6475c911d13d20092002c125000a0f1c04e810f068225c416580f302522d2c583840f0fd61a8c13e82890d3e0d9c194860707ba032c0d186e9017d032e3f382c5039642840f68774817f10140c481b9035a033c36a830305ce21b406580bf200200940fc89a286cf0f1c09282cb0fd61a7c13e86a3160e0014079810f0682101409487fb14aa182c3748899104621cc1ee8303019e12640b881ed06cd102e27a800486071b5417380a9024e20f420541ed83aa07b471b87e685330f1c3f54125859628ac0028129103a1fec079810f068210140ea901f0f1a25c43708ce10d3e25743ca83c705962d2c583840f14aa226443988c106060c141228299052601cc6ab812494ab2c1c5c28c411549257610f8239059e2eb2463c09521010d9e20281d50bda033c24c817b19d50016094800517c902de1c28e4c800b043c1a08971059603cc094878d0f2602dc5158004816f0f1c202897d129a4504364854d1d721f6c16781c51e7a0a4a002c1290f2a25c41658b4b170a00140ca8aa4800b25c45a58b07081e04a43ca8b850ef20274087834105620b2c0798b8f14aa058c0bd8aa5166e2df462085fb068a0fdc2e987430a4a22544ae88c7000a25a42bc83670a8a30cc05b454d880a17bc2a6914094ab03cc0878341080a033c09487950ef20f1c04e897105962d2c5838b85171e103c3f88aa5166e2dcc0e88c41068a0fdc35e85d7112a226444b8869108a25a446088d1100e314455b835d06be0bd413e8e9a9457335458349e78dfe1bec74749d1884a07543fd840918891e0e20a80e70f0525f63678759101d25c65e0812892830a3c14680950d4924ce1ae835b1d5123be0eb87fb203e297a466cef90fa63bea461c3c10476023c1464869882231ea429c3f50baa353241cc1cf03a22952412c35b0001159e0d085668e7b1d8c85e472d880a033a344c2a508360efc542826106460e9416a81b903e9194e0578e590985166e073865284a3105c128458f8e660e322a6c2d503e9129e1c481fc88bb08744a0824c8817142c5cc438f8bd2260a1a8c53102c20f9c2e242f38d16392a16bc29b07e6211211fc3f7100d04a60798b530596389455289e9172245044a68661081217bc04e874f078e04a411f86c90672190434c8259052a0a3c17d8350847f2e44552841922822534330874f02520b5c5a583c7081217e45be85fd0d6a043c5678d8505e62dcc36c845d0c6a1aa435580dd047e2e143d98781032a14944ae8579197e1faa179c9e908120d5c34c83c70d161faa16bc4090bf22df44a6874f154a27a48a0866104aa106c16b82f30366089a1a8c1c503e90bce5b986b5159e361436c845d0d520ab480e42d7878e10241ab886905a31a643f54129878e10644f48b070666039c39e825117f20a6c44c8245159e21cc36481290c821a64168423f847e290a169c0cb03e90b4614a82cf0525) (q (ReplayFast.packedGroup 6 0x1a2c49787890f5624dc5e3813f8f6a38c45e741338ffe17041f685b70b5e087c0998ca518ae32cc02b868b05e61e243348c99195e098c6508a1d10b104ce02c813f0cde1a2c6a18c731f4622c44979089126e04cc23d8d3484c711cc131413f80b21ffc3fe87fb043e1e2432086430cd2117457b813f15fa1eca09fcc731ab61f3c09f4afd8cea01643fe85b70ff616f42ba87ab0f6a04fc34a8c6118e2319c50e893895ef11746828d3f005e01fc42c8d2b143b4104502445d88ba3414326c4711a55117623d84731a0104ce005807f1e2a30240158d5b059a2cb4629405f80820a54340821f00820a5432f87ff0ffa1902020c7ff0b820fb42db85af043e09ec02f845d00821a2c17987890cca193427281328c9b2c3c680846b1a3104ce57b846f197a04863878d08808309a41f383e104fe06fc1cf845d00be119c13d804107d616dc2de821f00ca15d4640832315fa353409981c502c2009404f864d08ea32846638ce91a6a34cc5fe838505de048450e4b0f88de11d467d4afd88ce01942db85bd0aea3204232862d0cde0fac2e083e709ce07140b08025210a3fc457b846f1a2a318464c8ce3188615845754af7998e1c0c699491b89ca33ea326ccc309131c0c692445d84f60a0c6668269194a017c13f81bf08ba32946768c6b08ce122427a8d3d0cf207146958c4d15d6157c2b090811a8512266528ced18d60e0c1f383e1073e119c1f58321091234f40e28c4d0c9a19e4575855f210119363fd8afd1032350a244c7ff0ffa16bc10f868709ca1e243208d1d1a0a19948038d3909562be222ec2ef0c99017e141826904f609fc2448ccd08ba24bc6768ca500be06fc635405f80be0e0c524824b0c9b246c69e448984d209fc13d845d0e321222247c68b0ae61eca244c92f07c20f9c6498cb90cea3e8c62d84890742337c1c290dd049a017460d8cb919be1f0c3fd8cc7091e32f424284f516ae1b9466b448f800e06ec61e4489925e32e4247893920823e8c62d87ff0b820fb42db85af043e331c345854905e61e2424486650cd232f46618cd30c9a336a247c21f091d117613f827b04d20a0c10f893708ba33346498cb9091f2bdc66f8cc70cea3c5466d87ff01da1f6465e90b1213e334c342848f19ae1c046614af78cea1f0c34a90b10c92334c65e8789091e330c474c7010d0e335a22ec8e90e3211723c4c7ff0ffa087c33586408c9b193429b84ab087111761418269194a09fc13d87ff07d617041f685b707c216bc2de821f1d52341422e8d4305e6190c3328669047234ac2a98d391a7e14dc8558439006a12942558c011a3a41f4244832118520bb4587445d850609a413d827f1d5234142148ca519da1ffc3fe83e107ce087c3bc867b070a0e8457b86410c8619943348d391a7e1eec390845d1a7a1e2448dc2ed09ea30a23c4cca5070a19ec032824d115e246c3c4855f012a320222ec2ef0d4e117257bcca5070a0fac1f08687064634f4177809515ed3aa66528ced0ffe0fac2e087fd07da16dc1f085af07ce087c335848505e619046a183a10d0e0e141918d3d05de2bda752c70f1951352e3878f151a953a6e38d8d249d1319243238d109d070ad471d4de5856a379273dc6671bd539c64808891136539ae33a86949cd31f6c7cd439587c60e52607c7fb181d399e20185e1220d2af624c8abc9ccb0f941ef839e9cbb0d747d64e598e263e3a728cf8508e23692727c1630ab139362dd85ad0aa5392e2ee85530b6716cc30c4e478bca154a719c14d02861362714c90f0c2937de2ef90bb0c3137ae2ee90029683456c36a87ff1681379e69d90e503f9057e1b389210d8e057a410c4231041126e363849a9b7f1b343b288149b570fd40f24c038bb2300a642c3c718d125f6203897c974310445d045678776159a573c2ad15cd04d601b81348207040c73d46ed8dda32121f4c3e900061ad41eb82e49b0b00b40004d5780de448265dc65b1975231e6d5846b1b7d22fe45f8e4f1d120bbc73048bf918e22fc7944d5587f2079a62ac3f918a9323e1e28c8e958326cc560434982e60d226a9c66708ad2ece0738bb29a9b16dc2e084f69a0f01bc2324ceb8d1e190266acb810aee2e22655c04908a504766558cd51ae604746eb4a1594861192269c4d31429339e15786b299bb18b42324cd58226045c6b34cbf880620524bccb6d0b062e0a20ec41d12f1327e1ed83d106e9305e10f8c1698f717bc40a4c5587fa2b4a628c4731f4931162e7893e982f088c1704c158b9617245b743498a620d22606c2b5056638425fcc65d08a92f9e2e685c917011df63be8781170d2ede53d8b79015e29025d6c403229e20520f9c1f304312e663388aea92a3087c4a84a55843e29525adc453002e19022c4cb650b122e1a57dcad913c52ade54989b314a52846062802486930d245084aaf8086114a009c01300220432546c5cd0b9e17245464a5f96ea2b444d98a7694ab08841464a2b8cc6113a50ac66317cd273e44981fc937f1fec1a38ffa934705f40b9810092e3199c3b647938f262e1c2c28b7a92bb02bc52b493b960a2b6457a492595b228b2477c5cd0b962dda463c2f105da3d1245fc2fd1ef50dc611a8370903b37c415d8ef8900b3ca41c18ed68f4b19e457547938afe15dc5bf474d8be6158a30ece711b4e04446fe40bf877e024434c80be8b3b) (ReplayFast.packedGroup 6 0x21ec240805f8cd60fac1ec85af0b7a43447f8855705ca017a21fc43f0e3623a221fccc30d0e1222076c059004e002c13c80ed08f611cc6638a4915ed03b6013800b04f203b438c843e83c722440f1443f8cea016465e802f0c9210fc66d891b0d2a1f34663443f8c921ff43fc836b0cd21dd409285350f6a10fc8158e6a81db009c00582790f1203b434386ff19ad0c6e33587fd0ff20dac3ba8551187a137c66340ed80b2009c52480ed143a3a6a099c36b024903b6013870f00b229243c4868710f6351a02fc369009d009e013800b050201045e98ca504f233340768d1d00be1c2427a8d3c80bf002c1408279199a01045e98ca5004e03b468e805f0ffe0fac3fe83e10b5e1fe410f83211852353417686870f12190468286650cd208f469c90071a7e12ac58b8b190e762bc2076c05909ca139c69e8c290cf2292408b88b10c9e4224832402780160a040208bd3194a016413c8ccd004e3414017846d1a3a139469e8a491162422427383b11851009e005828104f2009c1e0804e80bf0f1c00540278f1233343438d3d004e300416d86fd1a71009e3c486871a7a33341f583d901520b9443d87091a39002e00580ed004e1fac2db805f043e16bc3ff85c107da0bca02fc669190a1522013c0ed0266009c02f800b0ffe1ff43fd821f06361e2468284290c82190c3328669047234e469f848f0ae61ea2247cca5043a0f843fc83e70742350c33d838521e61eec390888516ba2b1435c862a86371a2c01380ed194a017c1f083e70742350c1c287bf0ff21fec5af882916b90b3e4188b6a859b2d1459783ab16d103b610f80ec8267009c020821f17a603b632f80838ffe1ff4570402780be002c0208691052a04cc0138bbb178e020c02e8baf122e029e27a8bda8107010433a87fd0ff6020c49b892f21ba42945f1837d091d020e02080ed179d009e311813300821a4414a805f0016087c0138c9900b2020c879892f126e0b3423c8cfb09ca343437c80a6859b19d485880a790b23422041c7fd0ff6345416685730d16152432187b308ce0df405340278c46010434882950c9211cc013904112721a54735867110b232b465484e50e1a3272013c05f0c46009c2398649059e422449e8e6b01050b3e02f8623004e0b3c041ccaf140a3282013c4730c9200bc3ff87fd0ff219a418d86730d2a24e449b893d208224bc84490ad1c7e43cc29a84a50eea08ec11a86dd1952009c03f808317da01540878f5318250c6e33484730c921ffc2e087fd07da16dc2d7821f0c820bcc3378695127a422418d46238faa017a18dccb3059f016413142cd8ffe17041f685b70b5e0bcc68a41418c4642b2099c66b00821a4402f87ff0b820fb42db83e10b5e0f9c10f813317760bcc1d08be30f860e143c4868717b616dc335821f0b5e1ffc2e083ed05e62f8c3fd88190fd62d7a099c05f00821a4414a88590f1219ac3ff85c107da16dc2d7821f05e61a1c0998d590df200c2099c7890d0e10bc0998d47195a191402c8afd063504ce335842f0df21c045878d2121e643044588c05211200a4697847b0eed017e020805f19c61e243408687052a0504676405f8ffe1ff410f805f19da197c570405f992a087c00580411786016402f8cf70d220a540998687028333cc37c885919e104ce324867b00822f0c2148059043a1ffc3fe87fb043e19043328669047a33c467a87cf0e4224e449b8849125e1a9c1278cf305d61bda02fc7ff0b821ff41f685b70b5e1fec2a485730d160bcc23387b30f52190c34f837d0f6a029c676400b80820f841f3839f00be09f40058bc3192a33b402c8675028233dc16782cd19c6246c32487fd0ff61a543da8859129604cc678491b927a422413142cf88e6338c166c68b0f110506020800b1786325402c8c5d00be09f4676908f116224bc8448937059a246c0a08cf5165a413461f42cd80be09f40058ced059e0b343868cf08f9f1ff43fc864908e61a540a087b5024a33d2166c05f04fa002c6768c9518ba423c455904100822f0c16782cd19e22fcc01387ce923711ec67447cf923604ce37c8cf2804f00a432291708017017c13e81330f9e002c652805921e622ac4589089176a3414214802f00fe01e42368d1d18120d4c61680270cf6087489e82431a7e190c33287211a72212435384e51a7930b60238c010222306e2738c2898131efc49a4bb584fa329487988b12112009c0278353126a1f14695402784fa329402c82cd180200a403c8111023e30a42738d1c8017017c099802710b2002c37c8ca8801721643e187cf00b243cc45890890df224d41a9800b04c63422005c859009e0b346028029001601e423c811116af34842738c2c961f327464c887b1951009e099805f0f9e1f0c3398859004e32a462b8cad0c8a1c3402b8b0f0d2a24f4844826312352c3e239891a90b31ffc3fc8858804f016486e892f126e22c484487c30ce624d41a98b0f063601fc00590b10c86009c12182cf059a3012587c05921ba22c4844826315fb11ec57b491b8d0e1e2448d4af79a0234cc50ec6870f111f3e13e804117a62eec5da87c30f9e245c3438bda922f1ffc3fc86f917ae21661678e528f9f01043ff87fd043e1e245e3891708d62f2c320866517ae1be422ec4e517b504ce02f827d07ce0f841cf80410ffa1fec0998bd317762ed45f186751f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc110821f05261f6c4068b0f8a9e1b6257bc9c50046005c1e885f9030e085c1e885f915ee2c3c5888afb95f62722588c41b13c6261462089ae961f225443a8afc95ef17841e885f90bfe186457e888720022bda57ec9951e0a277a57bc22107521b9c2068633002e2bdc4e4899513ea277c2fe816b03fa0e0c2a78517173e3a744ed843113a91b9e0d786e695ef1e5427287ce95e30cb438f464b8bc20d9c3ad85590fda155c32585b28ab7181c2ad4ae183aa1fe4204901e958b0d6c6058e34957f0f441cf4a8193e220cc4f64a5d8f461f3a50ec08f046e0a32508c7691c85273e12a8390937f02c40578a5c83870c9c0e183208033006400880d2931b06541d5877f0822402a4a5c57b192d24e61339083191d24de1a383b706ed246e3f885d31165126e156849a922f145441f41718bde05c40fa48e98cb640ca449c7a30f3e190243dc6010aea13942d5861890d317dc5d94859815a3a042da48498f2a1d3c29e87ce8fd3126476447cf8c0e207a161c5ef2282253438c82c28f8f17843e1c517128d1f062f085ff0c320d9c3ad8deb1c92013442647bb880620423d4c6030bc2208c25f906088bf17540b5845e826300b402c813121491e2633f86a50fbe0a323c0c38707063caa3bbcedb070a3b323bac005131916c640885a90b62208c80f83368e7700bc236805922c91c6e3e583b280cf027c02280668e33101c163897d208a1b2432044bf8d0a12fc82247158f2e26d2384c6a90d0e1902013c0550052009a381c5250be61592380c5f7139e185236ec60b093e1ba427b44d38f5e26fc3d440498092134c22b866710291ae63038795103d1ade02184508d2b19fc3d44673828a035a337c3e307aa0dca05ec0bd142112ae33786731c1a12ac7024673896212d47d2466f9f86385c2568fb28c9f1464248464d8436195c01d90f08c93180c40f42bb883e4182159c2bb05663dba323c0e71ba9191609c812f0171188e71481e685970fe416545c1820e07fa2dbce291e09166e0ca8c2285df0efc177455191fa24aa2a1c4072089137e2128328895f400456c448f91261852244c4150b3511ae2ea873f202d117e7828f4d0a8511760fe90e51e0910fe2f680c703e910e62f7814507db10240fa43eb8f5e208a1b5c5eb19350da6201837685df0d1c20f8e94859b0d141d5877f10d109e61e18c8683f703740fd42678ec62afa132c5e1128d09362f08e54839b1af405785051c2104fe0a68145017104ce3ba87ec824b194474141238bfe1862090c1bf1dcd03b615a8052814f0acc70b40798c0e1712036c18718d9017e3929087073a412c3d940418c5a18d436c4027822201e2005d03f0c29001e020800704d6002c3478789004e017c3268bd280bf11cc2378bce804f2f1c682847b1a01002e013800b000e0994135821f00da199402f80ed014e045c3878b5681db333468e81171835017e10f800700da1994013826504d6017c66680a799a6330c37c84e519ad017e003826b0016009c10f806d0cca19a402f80a71a3a1c3c69040a7814e1c3c38184e51a8d029e0178d3f1a560734855405f80be001c132826b043e341465e806d0cca048202fc007043e19ac0364027800e087c013866900d9009e005800704ce09941358041043e009c347806d0f12190c11e805f0e1a33346828c6b024600bc255805722c9017e27c868f00e212442a484650fd2017c0d782cc80bf1c34676402780be009c005800704ce0994076866519e2334c0538d4a81db001c10f806d8ffe1ff4675405f800e09ac3ff87fd043e34e434786650c81009e003826b04ca009c00382650ffe17041f685b70b5e087c02f871b0ce6337c669866505e5017e003826504d61ff46668d390e1219940e18d3c804f1c543868ccc8017001c132826b00821ffc3fe821f17a61a3c320866517ae1c3c5df40078082002c13c802700be324c5dd80ed193232843ff85c107da16dc2d7821f000e32cc17986651d49001e2398649005e1ff43fc86730f822a040038939186e41041b48489215614d40368cae81db017c00582791926009c3c486870e0632b2053c1232119017e00583c70082009c33a80ed001609e45df8125126e24bc6f18baf014e04fc49c813317be191c5e7824d08ce11bc23a8bc7179612bc02f424d97be0df418d8be30e422f3c820821d0ffe1ff42d787f90b7a087c12687890c822f1c2a98665085214dc5eb8849174e1adc21c424d86fa0c6c5f18bbf07d60f84343832317b60934177845f16210c6e3fe87fb1cbd09365df83eb07c21fec1918bdb05de2cac3c08b22814f093417780a6827f010400580ed027e009a092c041001603b40138125027f1ed409987c717bd04ce3fe87f9026504960768041024a2f1c335800b04f22efc01386750ffe1fe409f90b117ae1c6c36a84c9179504fe0768041024a2f1c0058279177e009c233871b0e1e2f2c2578bd6824b0104005827901da2efc01386750c9204945ef87c70d2a11ac381845d1795049607680270cea002c02087fd0ff20dac09f812481db03b44978937116242244559041004e002c13c831b091e10fc3c4431b8636123e24784df197a331c5028cda89bf3a2402c84df04c634443e68d0089bf39ac23d84730e062bda247c7fd0ff20dac33487750a6a122438c8cbc8913192423990ac8637122438c831a8913) (ReplayFast.packedGroup 6 0x1e9620d8ab482bb0cf40ae473d883e2a2a39dc65919751b161e2873c8c8f0efc46741b1880e06c2306c3c118e913b620f8d4887db14540b381db03b2118c05e8025089638f2189c6070626126c44942e78932145452142058c0e224c411410d865e252a084c7f9021103464f88831106a27b44f480cf8786034a05bc6570e75029620382e6810f02bc4a540218f4a021c20380cf021e0fac06884230eea143401080a9014900860438c35080e0fac08780cf01a208643ba850d129a108c010841f0c66088431f8393038a071c0bd817912a21dcc35187db0a4226744e489af01ce02da068c087080e0fac067810f15c20862052c9af133a0ccc4a54021803a0084102810c810f021c27680cf000a043c00b8021014a0342043c0870fa6043c067864707da27a44d489950b6a223443989910c1a235c3a28c450256109436280dd00e60d0410481c114a91f4e067850d13d1191e067810f04320fb6276810f019e0014052cae10682108c3a24087821e021c3d283eb081220b420184250c8e13b4196822104460fb4286812701ba34b41a04087814a033c08782190726071c04389508f4b191c3a2c82f13e9021e31e80872281191e067810f0ee902960e284ed039201cc19680cf014a0e4c41683ed0256191c4fe8509012a27e2323c50309fe02544fd43ed905a033c43788750c8e0fb44e389a70b6a264a323c9fd133226b42e78d5487db21bc43a8225132909b62fb8862844b0fd426140a5844a087c05240cf8426273c0878745138a26544f68991019e1f4c3d280cf132a26444e789ed021e1d141f68407186a0ce44ed89af0a0a20ac4fa83eb133a09b432343ed821e273c1f689ec8fa7273c4f689c50bc2411420387d307db0d0482583ec8fa737bc3888df4819f26544c889cf13da043c3a289c5043e1f4c3d282e3019d264605680af135230d44ed47a58446087c6f887c91bf2202c16f87a48fa7273c31c86330fa6145c35247d3939e27b44ca810f0e8a17844c89045080e26a405687d30d822bda3e9ce1d0fa6385a4c8c9d5080e26424eac63d0c662c3a4c8c9cf13da265408787450a9e043c31e86330db2276c19c80af135e0fb41f5899d04da039c6eb87d31bb120b64168990939f399c06949c58446087c19688d7080e0b7a4a5c86901ce041a4a0c225043e24ce1ff8372909b449430c482d815a02bc4d648058a4a117a3cbc3b5139d1e061ff82e68217042c3c089ec82171e5c08586330c7e1ed43d2900887d7075c1f547ab832a252a3d2c7a50f6a1e5c0858633044218fc10f899d07760f040e381c9139227143b98291059a179c4f1852915ba15523d2c20d09da26123cbc78109da042c4f68985041a26741d48221002e087c1dd80910782071c10889c9052227144ca8345059a07b44f189df0a521564523878a8f030f1c08544ed82160f1c06743eb8ff6109480f40cf82160f043c0810f1656042c1d486390c7e07040e380cf13da27144e48995068a07b44ef8797043227a4416883313ea27c4212860f063e13b41f54797939227144f686390c6618fc10785dd133a0b344f185ff0a5237ac85085550ede1eac426824c819f042c3c0820b0426071c0878633002e18fc01089ed138a27244f4899d059a278c3cb876f0ee610242f79141019e42cc0fa4797929a2a023c0c3bb021718e43198221043e042c4a043ed905627d21c9c5ef07d9042e1c986a314aa088458b81c5037e235c08589d50f02088410f87db0f2e1e541bc89c913c6034c3ba857d100a3d42085c10b0fb61e9446bc985066a26a23d2c2210f030e943bb89c8821718f431c82210c7e089410f83790fce034c58c894d0432235c08587b30f021bdc2af89c50f4a3d6477983631d411e964998221043e3bbc7628eff0f4a3a5a3c0c9af066226a23bbcb2d0f021ddc768478187121e047924b2d9eb61e0476d4b2b802e007401081d501a202e2591c6d3080e305a58cc9f1105227d258bc3c715fb024452a464b8bfe177429490030fba15d2069c3c701a60714325832d14a9192e10b89850046005c0698213030e177410781630c962bee4f88995133a34ec44688730c02153c30c89db09f202bc093882901ce27d482589ae81a7192c4f889c5042e192c4c28213132a2bdc31e8633002e008425286bd015e034c36a8e011bb60d7c3a441cd932a261431e8633002e00842ef861701a6276c36a81cc95ef153c4ed484d8c66005c426848121820c54229464b8426192a4c8c9910162266228ec51d0c311d1600b802101a230d430f464b841e192c3a24af18c7a18cc2fc8367080e1b623a2c217078e26144ca85e10c7a18e431980170c7e00842a787c301a6276c4ea8b5b015e37f46fd843108de11c44ef8dff1ac21d6c72486208c97192c4ce46c3812a3312325c9c515ee1b0c30187150652418441186e115f6093427c83a90c66088400b821f112a226443a885115fa0d9c3ad864b137a1ad463481c50d222bc43c446c395ee085c4e285e1002e088c10f8021130a1b0c7f68c35080e1d6c069904505be1ad43a24b1183123bb23a2c32d132a27d44ed89df08320ce40578745135d1b0e4c2822104462c444fa85fd083226544d489c907ea02b458b8887200225cc7768a1704a20e1c06e86c3135d2c5e1d4801715fa07840b1864a96230ea41108225073e0e840df85e10c7a)) (q (ReplayFast.packedGroup 6 0x20bc4fb8835109227cc024845681ab196c32c89ac8093182c2f787f903aa0b444a691410ae218f4024874f0eb2081429e86390b8a207c29987db003e005400d815b0726035421c812f027a193c50a4849906a115c8a389f28f53110c28f8e4d09ad1e9e4f2857713c11e060028211131d05ee0bd8392836b10943d381b48acb10943044365870e0d9222bc83713dd0ee655e852d0201012620485ef00920e4c02681df08ae198c4d6436987720da225cc4b913b627da25cc56510ee279445989d70af2212410781cf0baa267c2fd84b913e61fc43d4878113de065438a89ca8973085c4c3820f133e1594424887713ca27a482589b11882225443a88fb134a12e44d58c3513b91596424894113c217744ed89f710ee279445989d7042e261c2b2858113de1c5472a89cb09f22b6444a88fb0a9e12e44ee4565842e261c43b89e50bf6276c4fb842d116a158c2b28779032a26d44e548b59166275c4ed89f710ee142c4f2890d122223ec44e84b9188222d225cc429085602bc2ec84b893d322cc28589d690ef085c2a789dd13d2276c4fb84290856261c424820f0bb202bc4cf84b9120221dc82589b101ce20f24f4c5ff09f227a480889dc93d322cc4eb84ff042e261a4edc54f13ba1fcc45989d71092085c1078987133e13fc2fe85d9085210b421581cf015e237a3c0c42d0f0126e624c89830a52076c0ec8463135f0524012844b0aa926a6228844f002233724d1c44f1456199c406499587be0f5c3194985884618ca4b6c5e10c31117e39f845e8f031e044868564916722cc4a0c20f133d22ce3e388b291bf237c25c48e18bfa206a45ac54f209626e2459c9f31166174c3f881d1085a10ac10b8849130e22d44fb860311c223744438be113ba14762ef851c91c317ec22c89e4916b174c3f881d1085a10ac2fe88dd110e2f842a789dc9167264c4f048a18126072a449c42d032a1594488889d15b121ae3bf8411032a21f2424c213132d1ea62e987a88f63107c31947a9885210b421587f10e723744470477188061d743b84131871204c20a0c65708e20502104c0ff04111e960578bb301ce0ccc0834369868e0da23c0c42b085a22ca174c41b05d1154e2f2875b1c9a154c4b6852b0d8e02923bac06b15051d2e4188a788e8b327c691473d94f220a453d42b3981a0aca39dc33911691ca634c82351ffe1cec43582a90ea6029238cc5e10992411440683d10806199c3d8839689931324515470987b6408236bc3630e9608ca102c6610d56029200bc01704090c4e00b831287db005c1f64067802e019a320c0170e1114f600b853c8c7f005c44944bf802e12fa31ec0170e310b0e00b82c28c73005c4244633802e1ea205ec0170179057e00b815e8107005c041461f802e2eb22ccc0171345097600b825c85a3005c168438d802e0e32253c017094d0bce00b82f2882f005c20b41a5802e0692276c0170e790d5e00b835688ab005c3d241b3802e06ca21bc017086d0fae00b8f10866f005c6a24223802e3382110c0171a15087e00b84ec8203005c08040ff802e03fa10ac0171771073600b8a6882ff005c19b414d802e2a120a4c01702fd042e00b914e81d7005c84940d3802e42d2068c017213d033e00b8598814b005c3204025802e0092036c7291021008629d803701d5005e00b83c700420faa00bc01715fa27e401089ae8047228409a4021804600840368215130901b600b810b00462c8c10f8223080e0b7c10b861e8047291c00b810b0442087c06980cf1a9e250200ec4030ee5005e31e8633014a005c36a854f135d005e0688017042e1d144f44017839a029436b84cf01a205243fc8633002e0074011863f0c16053422a84590a66153c15c81d707be07541eb882310220fac5e08c9b0fba01b20a6c0d1029a1b5c3fc81cd0c72007422184650246059c1ef832907d51b5e0e68633002e114c22b8af113260fae4f4883713d902961f580d10286029448b85eb135d02961f580a5135d0fae0e680d10c66005c28d8f39028620fc4ca8452839b1b5c06887751c6602960688143014a05343c081cc814b088c10f80a4839b45044ed89a9039a0fac5004781842e03423bac6d701a2088c10f81431c662c6452389af2096085406989db0f021dd236bc0d1029a034419f86d6935f29544f446d781a2050c31e86330db218f43198ecb0bd61b5a4cac99308ad1dd64ca89a9059626ba1f5c9e90a02276a0e6c9a9132a02d44ed40d19492412c5248775068227e41968a4701a2034c1ff894107d6058c4c289f10426073457d477593f21dd452ac83513e129264fc8b18948f27c441889ec93fb20d400249fb8a2e13da4fcc02113090426210810893eb08e412d49e38bd208624efc15300b620ea4eac05b01323bc2075c15301d5273e33e904293931e441a783a2938f14ac55e49c58d3e3c2a4d6c40918f5269e32d8659101905060178140863b11c418e49a182a60e1c0cd49998c0e26624cec79d1e450ace1598dee8f4b0ee43d247038aee1c0a3d5c4110f5511ae0b5846a80bf1a3402f439587b60e524ccc1af1341057620d815c8247177409149938bba1f0a4c8c05914911b9e1df86e692a3177472448d78bd636fa467c65b1cd1218e3658bb0905b001c63f47d3800e3222344c00718f1105e316868885f7105c17d4247843a091a187c40f061d) (q (ReplayFast.packedGroup 6 0x21e161842b15f628548258d4115ee26b4043442b858634dc2158af115f910ae51782c388560b0c57d904b142a2a2c043c83716ea2c2453b8aa70666021a545ca8b0ff618140ea84050bde25342e2914d039a13ac3e74a15906e20d45c942c38856305428682c313da20bc8a48c150a1a2ad443a89290c2a11644bc49ed8f2a0ca435c83db08520ca482589ec85870b0c57e85ef14292bf64178835172d0b0e2158c150a1a412c2b883290d721ba416189ed93da11641bf49ed906a2c2c5c08aa910d2160c2fb848e885710ac57d80db09ea1592215c50d105e137c41a8b971706116421589ec95f720bc41b8b94935b26b44a6914114ba1b240854af188c22bc2214c97d085212e257bc0db12421e7c29e4a118bce2842517c6051a6e1e543e78823145e14f2578c9e110c92b8631f87ce8c3f17ac30f48b3886e0c4a0e6c8b3039917362e685cf14f117262e785c914e12ad65c18b3d1e0a29ea558d0d105c52a8e5b18a6d1e0a2cba545c4070b5614bc40889f32089258632f86a482130a94084486396ea02bc53b444d80862582066c9f7019a139c27a84d910c61134052487f83b221fa43bc4070eb221da278c3190395030627880c100492a1679a83831f152a060e087ea826319ec32b8130935b17bc20283370dde26b44f084bf116916165848585160529a65348b3917261d0c5bf4a69a05a2cec39c8b3294ab16ac8244a498d6602924fbc6d10d960292278c9f70049136e26b84f109b5291e84282c509462502517c3db0d3b0f0c5f446978d2e1a740524a1588c218f2104c421041127ee297857493f31e3c4f044498a52129c4a084491c8d27de76a8e4484af0f0419c82350112095a4f6cb790c2227b45b649ef835a27ba4f9c6cf0ee527c65d18b9d08622e9a4f6c52113d927be0d1802493db160c68f49dd85be0b8c32c8a2e93973e2c3ea8fc0936b3ebc40c8faa8ba30d9c65b86c702990b062e8854f058123de20385f88de71b0425d4049881217e402445d1939627b45b88a3905de0b044e589dd1546174456686c1016226d428285e11cce412c59a8b8b020e03743798a7301ae0894181888d10e623f409584bb078e1f0c5b2843108e22dec6fe875b06ba3862379c6010bc21fe40ea894d228e45043ac874f008208140d985c509ee14cc28b801b08c917465b88407130a2e2c2e888f7065a101c4c28b8b0bc2399c31e8b350de6096419280dd142e225443a8225042629ca2e8c407130a2e2c5b8850511ee101c4c28b8b0c021784733863d0bf2411459a86f316f61ad42e8821314e602bc1128107111a037447e84bb097a10c424989fb16c927b682589eb91ee2e2a4e5ca3916e2141417782c10bc2272c58289dd1546084c53985d90596267c56686b50a85277610782c091ef20ac5c346bb92fa05fa2a8c5cb0b0610c430a85510975199e0bf8820858328e400286670f4d08ae35d822b058108a6114822b11ed199e1778a3913da412c5398b05106e2e1c3338acd059627aa333c9cb13ba183e212860f0ccd27b6177820b0bde28e45518837170e12e4566837b04da27ae1688b7086f7412c582400f83360dec00749e98f1a10da195c32b055a1b624f2c837170d278636786c90149277e1de875d156127765828a731546021c61a8b7085df0bbc5c449db8836444a4ebc68d0f6526d619a8acc85df26d451c89cb05dd27564e2817e93970ccc58242ef85de2e224dcc3f503cd021e281808685df0bbc4dad04b10522e2a4d8c0dd12b10bbe4d88a73160a0bbc51c89b50bb61af4282899f041e2a8a4dac54f16e126c610982ee8c9f193c8ae49578e42255a1dcc5590ff6183c55e852d138e10941dc48f7908e23da177c9fd1471069e0d382ee888b111480349ab9076227a005c00b13bd269600589d48c9b002c32648a78016229a39ac00b0e69091e00582469087002c421400f8016003a425c00b109520ee005883a91ef002c47b462b801618aa423c00b108d2106005884092af002c4ab499f815e224a4cdc3151fe641aa2e9c5d30e8608fa4cbcff90f59041e0838a16931f3f0c5158fa49127039c093886d10de400447d8e2317651e9e4178b8a8ecb101c319474d92fa088e30582228ccf25f4111c8230f1a088a2cec3c518b112e62b8863c88af14bc05240178c0e0f441eb906122b2005a216c6070a52179c3fc880d208a1d941e883d7002e455c830442b880e30d42278a2b0cce203a09ec667089d002e00584570971002e00584b9105e27da005c4b9027a20d400583290d721e544f983db084626c42b882d113ba0b2c4d5897d0c7a10a631c859d0a79002e25c88350016263c4f2899f13e610a44498bc1139510a64f284b90afa1e9c4eb815f8eb63212005c98f027a12e42e78429085624843bc89e513e610b400587a70bce0d9c0af81b10d6a27744d58e71096d10b625c850105a22772005c13d0972173c216800b0e99263e25c85f30bee279426f899e869f0d3c65849878f321f9a4a0c7990f1e0292496c5150d5912e625c89ea8f031d743c0491189322ea2486c41f0f42209a45ac52f184d22ce355904483db0d141d581ec90ef1b3c40a47e9893e1b2449643b98892112c29e83b904421fa45ea48498bca26e23c0c3c50fcd04f625c813d0f02266a327c08f0ace0224012413d827a265a21cc76317b1056e5cd8568827b) (ReplayFast.packedGroup 6 0x3d45a589ff078e007c59b88f706ca2df4370854d170a03f412b83250e9e096405289e10dd90d3e4bb897b10ea226c588874080070cf453a85d9159e304c3608d550006221c44680fd200223f4776818913fe0f1c6278b4b15b22e1422c8b6709fa1cdc25e8b7d092628ba07cc21114ea02ac58382cb159e2c1c372821114ea0834552881701220cfc712897d078e0d3c5a5836501f22cda1b2c8f716fa17f420c83451e0a05ac2a683f5110e222c5c2900112e6232412b8eed10361ccc1b2434f91ee2df41e3897d067e101c1068aa50bfa10641088a75017e277c31e8b370b563c141a78887014a2784800897305523bb440d82e103121de41d2826b0fd51d066d5835f82c6072a12bc4070e81007e3ae825706be09e400f838a81f31d7407c8a45141a1b2434c834b01491ca61fa8bf087970fd4429873f0795159e4298f4d08d50cee1548c8281f30f1419f809101f103d619d82550ace1cec1dd80f481f31ca45224085810a009207ac0f901ea28740124741930e20ca1afc33b054a0d7a320ca550c82411239bc4fd18c91cc61c685f9137a0f4410388888d3b2104531438b82e605f4012435f84ae2cb2151c529178d059e21b912a81570834108883902ce1cc45c78aa5172229d48578b0717ba2d2c0558b8505862ea419486b907b60f7c37484eb16522df42f880790a5e14f4059869d166d02ce1fe87431e0a25bc61940ab882a2e3c1fe85fb15b2065444a88971bce21d44b488d102c61eb461980b301562ea43998247166e0ffc1e2859d18360dda123c3fd0fe20d140b2873706be1d04422838b0546091a5eecbc117512ca63ca855b094e1d360e087e68e632f745c8416784221cc4302874d172229d45a58bdd02ce2e341618a0916fa07b45948b3697bb29d456782cb17b92bc669b8af093db0cfc4f64b299a822a3c40f8ae98f3e18fc4f08ac2951f1ba419b853d0c7e22d24f6c235078227b2504c407085a1b2412e42a7854e4402404c3290f2a1ae431c83d10fc6081c407474d835e1d3442f880915d228243ce846114aa18f2504c85f1c49202642f82cb1c4a2ca412a86e68e9b084442f8a8e8e6308441068c17154a2e145c88a751696412c58382cb159e12e45c687ab059a2df447f8b36897325f420385710e9a12e41ed86bb1586282440746bb8b561b244f088090d761cc260dc3db0445305e60b8bc11721305e1088b8d170a2e4453a904b043e2c1c316862f05962b3c2038d4104ba2cdc22f8b7c98272b3c05a8a7488bf14942bd845e981b11ac7a68d50981703748144c09880618ca3bac77509ed0ef68728bb28687106c12a83bd029a0d0a2abc5dd0aad301624f85c4902b13842b746cf880e1b3c32d881498033e9c7e084711b7127d620386cf13e92fce76985611ed12fb62738324933f17644cf45958b2a17025f4c79510f62f8e3ca86488daf20d45bb46558caa1b5a5efc83514f12f6e41a8aa897b320d45c441e383c62422471cb1911c52f4e41a8ad28b630ffc3fd875d10ca25f436485b097730aac5dc477d942626cc50143698eba0da23bdc77d0ef62d325e7c50716c12f2e5d384df17512f1e2f3915b08592f0e23084a6977714bc65843a1905e2b521cac255052507ee12a9133074206240fd83949773106c74f4bb58bde45040208b9c976320bc5554b9b973629ea0f4c1e9085e393a5d7c90f173d286e4d980b51d0128263a780a4937f26fc50480b514350d460ec83508f5317943d4472987861ca25d6ce2d1c5d0e3e0ea838e938f1ff44e34ac58fb22b125d4ca1519192e9e57e8b528f23021c160434f8f220d3a39dc2a50e7523a63ed88e88f2f106c3cb4137821e04da20bc635082d05c6204817092b318044ac485987f221625cfc5cf0c292e76201810b10212e6e4d98ad48c731d6431c4b87906e2c225afc0b514252d764178b3c96b720bc5a84ac19582299a5abc82f14f52cfe4178b82966b100c3b3880e965b03ac80c459f8b9621bc43988fb125612f42cf8614965720dc5ba4b23905e2de2576c6bd15d92c66199833515652c5e19a8ac88947128c67340478486012c0238392961f18145178e98960b31540f34a5d800629741f44af78f6e3f7255cc7ff1ced270e84189c305c11bde354867d0ded2a360578e029517398c6cc81111be5211e07180df108d04de001813714bb1ad40464a2f8ff2179c4c140798ff601e21f1c6591e5905861f181611da927e63038ab893db19bc80c4555854e421201fc043007e1552336c60509ca2ae211cc2390cd9258614a89610519278e04a8c62935b3dac7ae84711b2920ce40789f90fcd1d7e4a084a70fcd1cbe39785370a72071475d472f9f5a071429d8eb08e5b18b482743ef8b7e0fba247cb3f05c50b962fb848f10d104ce4b1813285bf0b9433282de8b7b38dc78643ef8b7a1cbc1f74583961620cc584442b8b9e160c2db417788f611bc6d44087810e05dc214c837147905de04380c1105e29040b3c32907b61ae43ca8428818320d451f4087810e30d450a8087186a2bf43fd84df06521ae41ef80c102ce2a3428689ec8183126430285ed0e5a21fc0bb846309ea0302043c0870ebe2bec2158a148ebf021c294861111ee2bf430384df0f2a0ca435c83db07be1a1c183875f014a278c8ac475f8ebe1a7c3f1442b880e179c21688110d92033c161c6ef14b9)))) (q (q (ReplayFast.packedGroup 6 0xcdc4f2429581220a5219bc61117522bec41b8aa7066e084453b839116560b2c56882c31a822a3c57487ce866f021c51e88e315a2039c2868449021a29dc05484cc864f032417142798a022f3a0d3c1a715dd06d620881950e01069e41a8b87036a2c2c1e281a70eba326c2d8886512fa16a41ed86c90d7605fc3f2867d103d06d65c38069036a2a5458584030eba20442f583c515662984580882f13662c3444387710c36400449d422189f615420dacb8719162c2a034c20d00d22bbc0d38b87036a09e412041b5970e287c1058a6104422c042e58ab3106a0fe458584030bf2137c471834116060b0422485770be603740da422184420dac120c835161508861a6858283e7243c2da41a7905e2c32034c20d00d228a40d3806916ba184408089fd0c1e2cea0d3c069145201a41058b5d0666184455d8a6502020cf44fe86c116760b44598419f8b9e13b2080c837167101a610680690736040447f8611064e2ea2080c83702020b042f98611064e1e4c51e8b7f0a1a082c53b8b9f124e24ac485887317520d940cf8b2b10c6151a0cfc3ff084a0c7c0c4819f03720704498877917aa0cdc110837704820d2c29e40698c220e6c03481a7068e10741db85991752100c507821e834f18440808069142a100c1b280db12420cdc26b406991c60d040808425078a069c034820b077207cc3ae8cc904450ee61e281d703021d8c64782670772278c84141f385822f7c06081f30aee15fe41a8b8083e731542e485f3036a03742868611188a27f456941b58c2207cc08e8e611b2e02a408c86228203021c1a081b500d215941a488c3020113b6286894489bb20dc53b44d58ec214f21b2c3651751126e2a58abc88931434622439b841a0e6a21fc5890afe15f45b443a395fa17ac1b7439b95f60f141d181dd105e2904286833315fa0dbc47f88650eba16a42d685eb17061ad45918bb7067a2b5404387910bea15dc2a8859f16da049c06e87ed0dee0e6a1f6ca851dcd0e8e1058b5687330cbc19e436f99362bf21a6c403069906d61da81b486cb100c205434f8aee38a2110cc4704420de21a6c40b15f50d0e1a08ca6844306e4110433d85362162193c425078a0b5e667822284f310942d841838ec6060c13c40cb8196409a12cc5e5135d000e1068002848b104c4e389f6848712642f289551f023b2a001c33f00962b3c5d48ba7154a2cdc001824301ea2c1a121c04b171e1afc3fd81d107ee1fc414d841517822d2c1a282d7033a22544b38ad904862e141f68b7c818f17b406342438e8630aa0dbc1770485005600a8011036d05de122817718010916234847508ee36b2121c8c71b6d0616026845282eb1a14052404b8096000c06486d30bd6245a094c3d3157d03be1a681751f0503161fc8a1a817f12642f5851509a901e61fc9122809f0cc4077404b841a2b3c552804b009e0dac001404f8096000c28a8b8d08060f040278b4b10562e441c88b850f562df43b4818506de26ec07b80fb1841013e00183651c49012e55280790252000c1088a7507322e4459b83c701220cf405f8b4b018a0f441ea8245009e0d5412c824316fa012c17fc75b0ab109161ea83d1068a0cf404883c707322e4420c821114ea0a5c1468699048a09645be8cb706ce1de43638449170a0bee0ca8cb515b109661a285fd08323c142ea8887069e40040fe8a1701ba0c9c370881b0ef20e1c2c787e6818b000c19e83c70bd60d5c4088259087d02fe19e8091078e17ac12a915d017e0a3434f804f0486031417d849b0d521abc26e42fb86860292094c07900062cdc583821106620a6c53a82d1172204a43728b4b077e0bec4438f050ba22df203ccaa500f2389407a80028287147c56b40798ff2000c59b8b8d042229d40a18b4b00f238920a1c1ed059a2df44248b8480f32c1c001821114ea10541988b8d166e01e45be8999170a050c20f860b0a2a17ac3fc809107760bfc1eb8abd0a5a0e8c26d8822874714548038917009e286405e42ff883e182c20a829b0bd60dbc46b80dd17562264460902905fe1b84122890d104e0a3427684db009e3fda0a1c999083e145424c83bb02720dbc0a183d30746389c6ab40799e0a117c4438b85117a27e403c86e11815187e3de8f02887f1a6467240c7818e10fa26bc6e9101e18c436c444b8896135a085c5eb076e042c65f84db0f2d042e20184230ece042a235c46b10aa1ca22e8c3bf06aa1742189c3130d8e1b34459863f0eae22d2189c5eb197e2b9c30f87670de20c4a1c8c6070bd61fe424c851500f221fc07d80bd107e26243638a8f15c101e630385eb0ff2126428a86ad10fe1b7423180bd131214f431f852f12b601e2130cba1042b4454814410b8eae085421b83910936098408544458d16207a1b7c8d70c1617ac35686dd0dde12fc29e80cf06de271a1b2c40306c908562f584bf0936085207ac60b01fa03d21d1c5150dba0eec305849907ae0f4c20f85eb073e0e8c44184db088a0bca1ccc42306aa199c1ab83d3073210dc24d80a487331d3c1cc46678c6a1bc433344db8d8e1b3410a43658bd6095e40890450cc2087a063c605018e075424c851508b2136a07cc6cd0c3d03d637a892c808f10242f79111008d000e0018b72815703ec01240038156205c0018ba6803f0f141bc4003815608341088aa501f229d419e800313ea) (ReplayFast.packedGroup 6 0x118c05e8988828718445d380f717b22f2c5ed85f70d7208445ef857108b21ba413c84d708562ca42bf40f78c22090c20b824301ee08442f98afd105e29ec2e7814308262cf459188ff04be140459f8b5b0aee1854493900115b2095a0a1c24315fa087c2fc83d511ee08444178a7b0b9e08345d8815d028617445b68b5b0afa141c0da415d8422090c4178bb101ee13ec443900115b205745ad421f8422090c4178a7b167e15dc1a9821e8487412c07b41678846099c6478c2511e219ac0b342058b9e116c3c985b683f32e0466a85b682bf141c21540f781ee0844308882f02be105c5868a7b03f2081447b85d107420b2c5914205905e084453d8611082e2cfc2bb820516460e8c209821f835a20142838733190a2db2102c611082e20bc1088a7b059614041d089df035907e6417815f01ee2c341068bb1042229ec2e78611082e2d6c56c889510ea22dc0fc88ff11ee1d6c1b385f9167a0e8427d86b507e236ac14d83310a2a050c15f8b6d078e0d6c1b185071f2507e65ad8ad92002249c44a8875105e29ec3088417167e2ad42bb83a3040906b653d85cf0be62cfc1a78ab482bf20dc07b821102be2c2453b820d0736182c1218b4d083e087c41181f90ef22ce4130838d035a1b3456882cb16e909862f9855f08b61e4c2928f05110e242c2b14243906e084453b85cf0be6157c2078ad9112a400443a8927048623fc59c89b901520984488843f16d2141c30a4261871a182c52f84070d920974377844484872b648008927032a182c2e788370be6157c22d87930a9a308c30a8b390ef2140440f8b2b0dd21bbc2f58b9c82bf2f0407b821102be083416884b90c1e147c12185b1038e1cc2121c55f040a15dc1c5836905962c0a102c5cf0be618542808b0116de2d1c20a8525032a153443e8b310ef21e020afc0f7042217cc10682d10972294c537851f0b96140430a857d0aee29b40af8a7083f30edc1a38403166a1d9c3144105882a098207bc611174e2f7441a81050afa184c1068bdb093a2b6444b884f112a23ec0ca80f704222f7c2e78a150c222e9c2f9855f19aa135c04983e50dae182c2b8851903f20cec37486b5103e1de42b485a1096e10bc81c41f9942a129c6424105841a2f6c24e8ad9112e213c44a8875032a104407b821117be173c380883504222f7c50a8611174e0c1c20e80c9040a15fc3058f051262110c3bc83c5020a207c3f387530a7903de3088ba717ba2f4c1088611174e08345ed8bdf0b9e157c24e8ad9112a21d458289b301521b5c0fc883501ee33520fcc211041a2f6c5ef85cf093a065420882430e0220d45e98b0b06621c4438287171ef23dec0fc8f76848718445d38bdd04222f7c3088ba7041a2f6c5e986bb0dae173c24e8ad9112a21d458280a9048615dc07b857e84872f4c1088611174e083424e8bdb17be173c56c889510ea2c140549001124e225c42781950d761b5c2f9861509f204e430586ad04861c0c2bf46bb97b618445d389b3110e400456c8bdd0939172635d8b950efe2d422add04b14c1147e4938929200221d456c85c889af20d45b5449d906a2d3a22dc83716fd110e41a8b3a88270e8c5ae43e581920812183c50116ed096630580c90a2a179420981d913121b2c25a817f0d5a1bbc29e824507ca0c1a102c51f08861ea426b84d908b61d441024257841a2aaa055c0bb015506b620385e704ad068e3fd86070a52156c0d181ad093a09621d1c3a315f50dbe1b78afa8d77157c3bd46558a0a1e9220bcafb1c4907662f281d88213075c08442e78f1e2eea153c35305cd02ee05d82a68723101420b41cd8b5a0732036c7fd00d90ade01b865485670acc00040f78c1612642f2851503b203dc1c840a7814e207415b8de4814f3c6c0538f7888bb17dc22e46af96fe10c45b4469b88b22db2337c6bf17490e561dd83948ccf1264587462f8072086c4d58922896b145407b41a19f963e9c25a8e0e81df06840774623868a270456c45b18bf20f442d8449d83b61272307ca5315262a7c1658a948beb05ac59845c995822d1a2d8c75b071a088c33185588b4b296c503449d8bca171424e82588b3f2b2435e8ad28aa726fc52740799f1e0ad47a7404f8b9e073c5bc80b50d82140403c804f1176169447241438eb6050c221851f08b61b342a94599877644ca1e5c0b5068a0eac1e5446b868a0eac235452d808225d20ecc1d90a5a13322c7cc8b0431162606b81028b072e240ca8b4e88ab05e420081d5068e106c22a89368aa32bb45724369959615dc566425f878a100c3fc825f06d1151e3d58a2c87172dc42bb8b6e84bf0d1c12f838b03b62ee226ac75309a913ee5cd8b7889db1df451a44df89ca0c9226bc51f1c4d03e6316862f01f107ce0f98b9e89ab1d8421b80da88ab37a422a444b8d361a84052423b847638e433740f78bca126407d80f7017a112c01244cd8ff6182c46d44498d460a5a20ec50716d50ee641b8ad0873720dc5534391848613da1b2c32f127d022e1979028810b022c0424337813e0092173c1a705ce0cda19ec6b91a6e0cf2173c2e70f4e2f64645836b14e62dc41a6c2cb09722b32173cd37069a0f141b28afd05ce1ae21b2c3c5105e1d74578861b129a2b5459182cb14f50d3669b83a30d720cf61e282e789aa186a066c0c9054e0b9c231802508c2033219bc1a700d2)) (q (ReplayFast.packedGroup 6 0x4c0278a9881c3018c009804f17b5031e0318013017a013c50540c180c6004c027839a80c7004c0318b5d0c22105c57e8c8b01c9021e4178a4080c7021c2868062810f030404380bd03ee18442c780bd00c6030407080870dae23bc06380f9226e11540b382c1093a050c2bf40f98026069c153826d05ca2f4c2bb81830afd03060098443010e07dc0244063810e004c05e80c12096018c0d340e1817a0384043836b0182004c08084011a4e17b40bc8bd303ea02a407c4101817a0384043836b0182004c5ef85cd02022f4c3c8817b0aee15f42bf843909ad040605e80e1010e0dac0608013015a03e6086804681c3021c00982d10885021e070850d01f22cac2e586111752004c08088ff017a0384063810b0772021c3c9817b85ca011a085c6111752004c080894d0eae45040ea8b2b08060384158826d176a0b2402081a7055a34c4269882081f318445d480130202100c2f588110eae204c35a80f9186a23fc05e80e10bee0ee40cf84dd02f20e4c054810d034e0c4c085843705821e4c410877902f620dc5a6419f83e60e642c283130f25039605e8f90809f036c37a8068808f412c0d3401380262bf441780bd008e0e8404387a70be62904308841711ee2cfc2bb8c351646140c0278a7b228217bc163863d182a25f430a8927200240bc1728ad9161a2d6c0d98390809f2ebc78240478026011c5d8820b105e004c05e8a410a1a011c5d883f30c22105c57e835316ae173c2da894510ea037449480e5035a0b04304897f07a210342108b5b161a0d142308357009d039605e80131482184420b8afd0eb617e464283d116da182407287a6808f0ac40098611082e2bf41a980bd0bee20bc52080c7081225348a080470bf219843a786b5078e081459180b104da067c0da8b0c840b004c3088417078e2bf42fc8b3f0d8e0d5c34c81a916b610443f587790d1a1e6436187a712f2166a0fcc683074906d604a86a30d861fac1ca845913ad031e0fb80c683531a6404541a392ba2b220cfcb8316f208845b6417183520b020afc5f3036903962f985090afa185205fc2f502bd022e1df814d0fd5004e00980e5009210941118759084a088c34f80db09ea0c7c0e087ec809302f430880490431018e02482d10972280c51a82cb1425004e0098063084a03941058bdf017a1e442f980870182143441a808b0b9e07e2045c223078e2712031d04b17b602f400980870182143441a82410666252c05480c7080a018c5f38cd505c9018e2f484c4802703940098063041620d405e80c10a1a18445e582c10be6036c5e98bdf033e07cc06e808b19a9018e0728013194620d45a780bd01822f4c06d86e100c5022e18f81c102e1018e120808b04162f7a009cbd307e603941a980bf093a0d148258bdb093a104405e80c117a60cd428685f703a20d04120860b10d2039c244826d0536068c44d80730dae0f3c37086ff0df6330460c881f1996334428880130b861a7c0318788836b15dc0f941a390d2039c20a821482f710440ca81a282e31bac1f589d50fcd055e0e8862281cb02f43088ba901c203944e884dd0b9e055c16087910aca03742868837128a2b420abd04b0be6157c0708611175203944e884dd01b61b842868837161208142f381b115a2067c04580dd18722d32072d04b0c222ea4063894d228219842f781d5073603841a980bd01ca0b043c8883716122b44136866716550396063839b01c218445d4855f01ca30d459585030b9620dc584833312960b94054817b0f2503962af86111752031c4a685ef03aa0e6c07087fb106e14345848ad1021a09b40548b2b02e20e4c3058499099a126c89840e1817a10a2045c40f068a0fd40e785b5015a0a6c1978887111a31bc45e88b90b461fd43fb808b06020af406e80e101ca0874124831f045206240ab41a390fa165c380415f868a104417d41438aee06d207bc7950fd5031e05e830a817f18445ee40bd8c2202f420b80bf01ee02f441b81a3167102fe41b80bd017e0e6c2fb80c7028603dc4f287fb14ee212422c845b02be2da205fc611017a2ea40a185eb06a603dc4f289210f460574216880d21a6034405f415d8d9a1b1c31f40c78286184405e8ba901ee27943fd80c6828720dc05e86111752084407b89e5041a0e6c2fb8b2b0a0229dc82582c316120b2c5688a0908b610ac22c8b68818f102406340bd82ba050c05e821f08262c8c5ae8c8b11fe21941068af116ae2cfc35a83a1016a4524110845921e902f610f815d02861fe412183550bd608445ab820d0932118c30288491762452443f8b3f017a3c1448b88870d8e40044a082610aea118422b424382ba087c0a18b230b9608445ab825711ee2cfc10691491e0a21d4494845904f2090c30a4261831206bc0fe841116b5095e0ae814304ae179c3ad836704bf14a422c891e84af087c591821116ae0e840ae89b3111a23f405a8b3f105e1b0439b869a848720bc4bc421f82ba0ca41e8879502861ae410f824306ae19f4540424382ba050c25c8808843f0ca41ed82e707a21e5435c864114aa1d6440841a3a0960a9a0aec0f70f4e050c16880f70f4e050c5b8821106f60d34539414381ee18445d38bd9226e050c15384428287050c3088ba701ee2f64194840d17962f6c35c87950c0e068c2bf821117be11740c48a550aea14bc298853d0a2a) (q (ReplayFast.packedGroup 6 0x3732156c0b102750a9e51f882914810a062ee8982848b20ac520423b86662c0a036c811208a01b44f94237880a0b4a058c0af0162295a00bc539002d087e18884f08413082410780048433010c86242159196114402181ca8413083c10680c0826719a409941f59ed63f041448db683cb0ed44b241d990562aaa0dbc27d01fd05ce1ff834b0ea60dd20b8c7fb01c1059e1e88c7c82c31784367414f97ba2e9a0a2c83116e904fe4188aa6819b095420d8eed019a285a045c3bf0c7a21dc31a879b03f2022a09cc5e10f7504be102833103a903f67988fb505fa39d207acdc31b1e0bf46b940eb94562ac2066c0dd031216641cf83d3097e1c22064c12b14960782063c5050ca5030e20a80e7042a310205dc9bf015a2a22059c5510d8219ba055c3e7000e0dca043c10b0c0a400c0dc90a0810b0ccc244405184760abc012401f80962ea40258ba700a2021c66783ff0422007c02587fb0c162f742b880ab04460f6c1ef86c50be202cc042817312c614cc60280a4810b0ffc667822307b61b141ef80ab0c161fec15e8377103e02140e588a1210102ce1ff8ccf04460f6c857860b01660af40b883768167071419f862506e102ae69b86b9065203dc29e83db19dd021e025821f0422021c0638051003e012c5d38ba90ae203dc35c81f50412086434f86e901661d7c12140878096021a042c60b02fe127c433405180a2012c0428211018e021e8578ba6810b012c07a40518096014407a800280a307040e381c9003e012c066845904160144043814505c6021489380eb01761984331855908c60322043c6050176053c061846108c6009429880870aea23ac07f86590fbe1a92028c04b003e07240e080cd038e04bc1718085224e02ac028866301d7123c48283d11112059a066c459046e001c0e081c703920844302801f0176012c841820b050203fc23184e1028a04fc0128351069214c48938a5502c20f4c16f856f0be2156439287dd0edd0326075802505c61324028409389c21712043c531224e05841e982e0803f024400f408587a633e200fc01f010a0cfc06482110a2a053c07e80c70c0a021c23080c907d2145412289f70192033426c408780962ea404282110a2a032419f814f01fa031c3fe83e90a5e021c05d878f14aa07040d789ef0c4a287200fc33f01921454049801f029d021619f80c90a2a27b405d817d02e60214055814e81eb0f145d440cda1a20c9a00fc04b003e12d40ec8ba6803f03ec322813900960374121801f019a2e9a00fc20d044203f40ea84150096069c10881f507fa176c064851509b21ad436886cb01ea225443a801f03ca0b640b182a7174e2ea4156857113ed03d606e8a17175606dc114863f09ea1f3a066c243041a088407a81d5082a08440fa80c90096069c24c860b0ff60afc17186b50cc60ae4267801f112a2eac114887f0a5e14f4066401f87fa176c43a896903ca3c144038ba902c60824399801e857f08448688459046a031a15ec3ff0b3a14f4156c34b078a317a153c1f502c60824063816b048617948a942a38fb209e200bc46f11ce40d413040138a5217843fc85ff132a10b415185c50d56005c31f825d0d0e1922001c0130005012e009804a84f3004c476426d80262c9a133c0130a1d0986009858a84b3004c2c6425780261642124c0130b25091e0098b4a8487004c5be424180262c6a114c013170908860098aa4843f004c5c7421980262dca105c01316cd08260098b36840b004c56741f5802629d20f9c0131629075e0098b2083ab004c58341c380262c920dbc013172106d653c80af16ed04b67d880531e31038607080db9062036a04fc09f025a0c420d6c8cb009a266a0d5c6591209069e0098217171d06962a08ec70a7d067e7d290ef1c19060e4148aa882f71ff43ff80a482f313cc5f041718fb6207a0a1c14302e105de2f0863c82e3108c1cb414393d244b2063c013041a2a940258b8f0fe22cdc53a83f5170a2c1c20a8167018e2b3c14d814302ae2d2a063c013166e2e140b88143018d05c60098b07170a2a9459b81431696004c0ca84150bf6012c5c787f107ea073c2a68ad902ae379c5be8895112e0a840b4825912d223441238c3316e5059e009804b16a5057e3ad891f06cd050e009804b17b9043600982170095042e55c8bc28213042457b87b71f3a1f147f741098e6624743db8fdf0fa23e7a080c4cb21dd03fe0db817701fe30042368fb081ff11e462840f9858a38da072c213017903865c988291729036e4158b96818f004c5a58b8d059a2a92060c01314750276009809c80ff119c03f40058026001205ec013000a28ea043c499118901a644290a480c706ac1dd9144809f0e3c1604049924a282a023c40f048d004e3088013008e2bf420b804919162d72024c01300c6011c5d8806908422bf43fc8611082e2d741b7875d10ca16a42d683c5009225f408482a5185e311c1a5820901fe070c0d282d5210901260238b570026012457e850d16ba23fc59f8063176201a405e83a102be05c2024c047017a021a023c0630026011c02480e113a2322c54c404980c618445d489d10735011e82580470182004c0348048808f011c06080630026110c5ed8bd303ae01a406d84d5181e0f14664404780c6004c023804f14a5011e07080c101ca219435a80c700260e6402340e580c6) (ReplayFast.packedGroup 6 0x2dd406c8b3082bb08146d340d18e4a05d205ac68501a10076060801d058202d451a815d08161ec42a38a0a82bb0074160857b064e14d4204840305ca280a05ac01d058202d42048403080e280c5148c0d142502d6060801d058214942bd86330f621094516886b14150076060801d0426280a00ec0c10a9e030451a801d0c921394126401d8182217c51680b50bc214d43da872502ba00748228767080e28a41e58a1282bb1c943d180c1101627844c28a130596287a05ac0c10bc2180c4068139129a20445148a0307a2101c4118a13016a0b0442f815d145a0f2c51a40b58182178440884071426180c1e88823129a280c09c8a29101a159c23580b5145a136c51a43278e661cfc39c8a29027207ba189c9a720450c3e2f080e0860f294c0578a9e84cf119c133426188ce098212bc46704ad0b7e233843a8493119c12440c388fe030a16dc47d01850b4623880c2859f11cc06142c988de030a03bc077018501d603a80c2858f13fc06142c58b0e030a15cc50b01850a6e23680c2852b10d406142658866030a128c4770185091e2c080c2845315e4061422188f6030a108c4790185083623a80c284171a4c06141578822055a05dc9bf017506d60da81ee83f71fec16340eba1de03aa082c5e7020907d602e82c483df069c51f40ab87b202aa09cc139009506de10880e481ef302402540d99cce012a05bc41b03f5027632e8184810f000c10b80b7226e238c25c80030a9e02dc89b88e301b20274196832907ba0f444e1808681b30ca41ef833d0c0e1e540e480d901ee186c2d585bb0a5216f204ec0030f2a1a8c3f581c117d1021e04e8003016e0ca41ef8be3067a181c3ca81b70c2e021c5f484eb041506de07d81ab0e3a1c4c7e18dbb08e23ea205bc00306520f7c89b8be30e2a0cf430387950ff61ed45f4854f09d607bc14086390416185c3128459018606e410b81c1037e03dc34881ab040602dc4d687111ec611a47bc40b7868206dc15881f50442142c10680b684433acc75884711af507d611082290a163e2c0fa80011f923cd41ad8934845328a405b88251f1502de38884fd1e3637047a180b71f650886110847708d21c446d74221800239441ad822d11460c241d9420d88ee11a46bc420b83820c02102c469018507be0018be90f2a1d3200ed045003a20320f6c78f13f507560ea81ed0df6279c6e481111c3907b66e58e910222387a0eac2b90dfe1c2c74981111c4105e616d86d8829f07bc06b40bb81762b92097c82b161904163aa8a7e81ff112c14b40fb81fe124406140cb89fa030a04ec4590185012e025809c80cb001c84190d10982312a00fc4e51b99001603284e105021192001c003000a030402583c71751000e00280c100962e9c8258005018208340bc8221029e091c00f82050d7e0b443f8804b17522e9c09781d501961ae411481950c1615c440f80fb0db62b0c001817e81f70a6c0e885150d5a037407d81051742119437f8705061e1a8c7c640cb82f2007c10281d5053604bc00280c1041a08840a7824708221afc16881d10fe2012c5d48ba70dd2032c3ca817f04521a7c0ca80031d6e1fb2001c69f03da000c3b087ec83db3b64843829481971b8400280c10096032c01881ed1eaa0e141c0887883db000c0f6869f1821007e002801f018107b6111853d0f1a1d4c64f827d0fc9053e002814f018105e600280c10096069a04ec09d018104ee21880c3865e030c5b5813b16da05e45b2810f06fe0ca42dc417982762db410581790e2a2da406182ce82f32d140f684a5062629b40618b6b041609940bc830683db09445b040c3862629b4105813b16da030c47f8b2f07ea09445b08307041e004c2618a9d16ca221c2fd900117660b7a061cb63041604ec5b680c3049a2da40f68b2f18120b241bf41ed82762db41898a6d03da117c5a2885f16c909462a7820a827720a45b58331041609443e0854f027509461058251041e2a72132c20f04150946198833b16ca0c4c536832714662d8c4e9820b10522dac2f08e6704ca2cbc55184f907ea05ac443888d200223f41288eed142e2bfc02d80df0a2611845b0844702ee2b1c19a86c1019212ec01783c7019a229c0c58b448677157c4158b690416153c09d882916d50cc64158b68865f0c1c1054327842e082a18fc3330f050c4e109820a861714a45a040cf9bd6118406743018fce16f43f5413b8426083c54e85fd14da17847338307165e2d845b282250caa04ec4438aff0a9a40045a283bf019904ee53683f50186073c2f085fb16da1fcc5b1836720de057c35a82170a460c0409d84f913a62d8456383070bb23b3c4d98945066a031c24a888701c60c0c0169001114e06347764307842e28ca0bccb6102f22a72180c5ab0b650bee2ff884c814f3d7c45f80a712863de217ac5e11fea41143a783d514910b9e6b785611ab90b9651b8805145104ee09d8a588187030c16fd04b15fd030e10b820f0c060dfc54e8a3320c21d9419483330dc22b1c06182c082cb114c73d8450801f05a40b2800e85b30f146674173846a05ca169cf0512de174a168c3fb0409053e025814e855b0a5c84b828c81770ac405d855282770ac4156813b015a29f2164c51b009505c63fc8170858f1fe415342c58cf2429a15fc2451479068e05881a3015a29ba15ec951009a37aa15cc70b0dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x8847dc4241859e0b447ec4201a1d2120c14941f1853609447d941e98002361401d8da883af217c0e1830f0005070e3ce81af14a906f60338f5f1ed60a6c6cb419b848e082c7bb4199845220120cbc3bd229505b61e8820082b317fc80089b1142d046e3f69003013a2542089ce0d1aca088470740b58236044c05a415185a20884703410f827612ea05ace031c1e0b2470640a3877609548ae89610cfe19f4174409b8c023204051409986662c22038c1e90975015e08781b510522eda025c33314c1010e021868100ae01c4273804b1506220c683801109c613842728325013635c46ce8d891afe0bf404c80b50386075c3ef85611b4102d65df8bbd0bba146c2e282c10a5615846d087df14321eba04ccd711b3a362417e832517f202646c982290276075c4568b1281370b4427280b505a22a0c00886811a0e1f7c00184e509ce22b428d878b17e60b02025c07109ce015c021800509c2139402582d1013605443f0800312a222b415e896a82a3139416880b481371394273809b016b2b747b286fb1ec5026e2af821b0fbe1f8400188ad04063d947b18f691ece1a9c40c86510169012e302809b0096364c85b8203023f0c54001409b9b3a35c45df8bbd145e0a0413a83251b120bf413681c30fc2343a025c09b1aee06f40258d9f0a6e09d404c40b58cee255a04ccd9d013235c2025c65b0fc20db402587730e4e15d204dcd9d1ae214e413a8099864a362417e8b1d04821f847fa8d0f163d020629c803b0ca2086c02d815304b224544899041186221040408441139a05b404c809b087a0664259835906c226e4208888e80e3019c32e807115060044229807b8a9e000a038c0670006048c2ff90110405019e0338251040a364a033cd9505a23d7202bc6590d020562025c7df2045010e34087b5000a0a2c13a80431b12012c6c982050076195c6ca84e71ae21a9432c865b1b36367c02a84e51b39015610d867903ea1a9c45588850e6a42a2025c7b515b9010e13a828b05a21ed43e487bd15ba3d9c7b4865b0f11001677c80051b06010c3da804b044209441688efb00023bd485b84e7139e37847208eff004e1f5c42b8ef3125e09d40fa8eee8097012c0028d8300ae3b141a580051b060164777868f00ae3b1402187b51df21f443e28f0103e23c0a025c0431df2187c02a8efb0cfe010c1a687b5000a360c77c868918ee120c2438ef5005e0c7403f8f0110ba196c3929071014a098429a853911d2012c3b98e97049a1784201836d1e120a742b7828d0d6243f202ac0430d222332021c00500aa0a5c02a8ef3000a360c0218ec500ae3be40338f031e260e1c05a82570906121c48989191dea0004497808110c200bc87989a1033601ec7778e9702a2047c08c80711bc239040228336816b3be40028d830086019c02a825105a2000477a90b709ce37847208111051a42dc6488883214213241018315065d019e02a80051b063be414680b51d2e065c03382e4832f001402a84490d42121c0028d8300863b1402b8ef909063bd4017833100fe3c0442e907104920cfc29a804a816b001402a804306bd019e0028d831df21a2463b825105a2000477a84c7098215bc4414055800a360c0218ec500ae3be40e38e970056054c02a822104a20b4477d80011dea42dc2738de11c82026408882750d3a0874777405580863b140e38e97000a360c01580571df2019c2418ef50a7201541244067800a360c0e38e970056010c76280571df23bec13c8ef5090200040338f1300fe217483882490a761c345aa8f01016a3bf2033c0051b06071c74b802b00863b1402b8ef904ae015648c886100fd010e77c80051b06015477a82d10086217483881970491010e77c80051b06015477a82d100863bec243800104c637840179175023239040338e970a72092448a90410a0a0b7a131c2d1095a047c8ba885b1206099a02ac0431df600146c18ef90d1231dc32e805504a200047f884e700de378472084e309ca307c2af856d05f2009c101885d0a6a41c412c40558086120c77d4043800a3be434880431dea03ec1518e31127a42240028d8304c601542738e4085471a4400280fb0ce20c9a021c0051b063be411084811fad001600284850085065e29c833a80873bd4002848b1df63be40e281c91d2e0a8c77940059df21a2463b81970002139477f80030a26139c72080051dea0b2477d86210d02157c02186a50f6a0a2c13b8eef064a0bf40fa88af20e21b9c12c85370a7204ec7808e9715f21f6c0dd8bac80873be463b8689032e00040018513000a3bd41648efb0cb63c0429b84e10c420a042738e4109ca3bfc13b828b0d3e3bbc1928ef305fa1f4458e40058086114c35b862d0009065e77c868918ee08141068ef5032e3bea1a6c8cd00063be4123855f069e122c2438d83069a071c77987d11e023c2412688e90302233a1a7cef91e063c4c3e2834b1d890d361a68ec500ae120c77a868100e6072c77c83bb063a4144780434d8a92120c77a848700e607041a680591dde0e74843903921c10d3677c8e6d00be0c74780434b83823bca19fc7250fb6095c124855f0a6a3c24126876c867b145c001433b83723a5a025c725009640ca198c537140a40d4124404b80961dca05ac6a901690cbe28a80c08653138c049432789ca3bfa172c22105a23bec04e8ef482eb) (ReplayFast.packedGroup 6 0xf84833417989ca2fb20a0c2b9054d032e15c80cb146904963e18002823b00bc352410d86f206ec3a240f9950600444b540d18ed6034205dc459017501c62ec887511f601c2045c0f90486084c5508243021a28dc20385e114e2022c5c18c35130a2dbc8228b030476141435a899e81172a84121810d146e084c53885fd186a2dbc32a8b030116221c112811d1665022e1218407130a2e0c80082431dda06242f0882b16fe05dc0458461169206545bd411d81b220ac5bf40c581f228dc55084190bfa0ae419a82b10486084c53883f9015a041c06e80e301be039c5818601105620a45bf8b8101b2178459986190a9e19cc5b786c10606176426180c7018a221c4468073079a0a7c80088fd10a20f1c0fe84bd097603342d08141059e2d2430e871f03160e1c1ae86e30e46193207cc20f048503be4148b8081733e247ce8f99002e3aba01fc1af0006085c01f846101de19b405d817901f2049407081710c2e144c0db8605134607343398341037a072423184e509c2139c05c82bf0ade2a2c08e8221034d07362038fe5208a278439289fa837b05c4339834108c6138405c856f062e16946f98ded059237c2092c1af000603bc05d81710c2e11840de83bb0b3209547328129024903e60d7800301de02ec0bc81710c2e144c10b866d007e0cb407c81cd00da03820e6c32d036e19cc081864e80db106c52e88a9054a101c03640f9865a000c07786170a26085c0d784610c0a238c52e81bd080e3f9482289e10e4a03e20dec0ef017619b4070417d8e9206f205dc00301de185c2898217035e19b427c8461007e06dc1048605077e1b9c3ce8a2103da191c10a846309ca138427385750fce148c2df87330cb602942cc827704e2072c0b180bb004a061c25182af01b21ad488e80a902f906f60b08a0282fb0a9c0b0817d0e921cf20becb77161629e42ec8c03133e222c5508907027615120b0c04b0e920ccc58540bb82fa01142de817711c605840d382d11be23dec05d8f7e834f36846ce80bb1abd05867b48ded1eca02ee40c80ba81df000c30281d70c3100fe00181231e4606bc001852908c626742ee80ef09c205c42b781db004a052401f83bb039502360b0808c82f30eec017816d03f21a920b6c02f2045058612882051b6504c609881611a3608845e4416184a208345e8413184c62f32092c1cd0add035606a820505923db206acf5d041a3d8203cc54b21a90136260804d1f9e2fe2033c66502f100ee1448277064500be017869f0cb61964350817100063fd4070860109ca0aec40f863108c6180427284e11506207c0aa86170add00be01781a70cb200ec72c865b0cb2197c0d3802f0076197419680010e263f4c033835d11460c2438d403b834e197432c86a100f200ec00140799f523dbc1448dbb05a23f0a01dc65d034e00bc350803b1e9e0a24053403b8cb219746fb865b1fea197c0d38001005e1a8434f86430076085c144827103d201e411888d31c7608cc70982b106b6035c0f58eba80f3228c4a9889f125e196432e865b1fea197c0d38001005e1a7c32180791f5a3cbc401835d0f961d1c5a1862706f241cc0dc8ee080f3196432e8df70cb63fd40d386a10d3e035403c8803051903560d3865b0d421f2c14640799c9627c201dcf5d1ee600ec3e5880306ba228c4f889530a6a134201dc03b00f20ad47ae40c1983a341a05ec3d507a20c8c274816c814f3e147c582d11b4902361468fac80f300ec1178e5d1f09019e01d8fa90e263d7201dc03b00a601e44698f73056a3f4a02ac3d11c5500be32c828b005e015405e8067011a045c383801e811b019c05e8055005e09d432c84e5011a0bc41768f4a811b01542738275050e139419280a70182085c04640c1818222b428d8a228183030428a81f2817b029c02a84e7005e0a2c32c86a10e2609e2034c38900d1029e02a84e7005e09d4143828b0cba196434f8003014e146c0338fb31e66169c73c87c905da045c26f8a26814f1c4c6d740678e2600ba02ac65f034e0a2c32e81e9000200bc13a865900aa0a5c00140559f5236a47978125113e2294497908913223eac27a83b11ce500be143828b034e1974350802f00ce3daa017c4e7005e000a021c1ef0d7a0512017c51b0cbe0a1c00282750516197432c865b0d421a7c32181bd00863df47948f791b2e3d7c017808d017a3fd4730880300aa144c5d1405580aa13947bd408d8d4212942908297042e129413a828705161a8427384e5011a03540b080d7014d023614b8617052e139c13a828709ca138434f86a102e2180410b813b094a0a2c32f865d0cb2196c10980a7011a035c00c83c10b8a0ac4541898b12a230740988a6905460b446e786fd1ba50a8e19288bf1d16371408b8a24826300140218d971e523dfc0988ed6814f0c9432f865d0cb20f8c4718043014e37c214ec09914790a5e14b86590cb63fd214bc6a10516069c32d869f128e177414683c114d10a366de82d11f8d09e66ba82d11d0d069e00186590cb63fd432e86a104f213e40018df70572032c0d38a4c84f31a7c35086590cba13e40018df701960512136c21103e2080c7ec426796de175453742639a2e084469440698f0e19ec034895e8307060c5554217842e000a0ecc1d9154d098633187850655095e0ed8024849309046e08daf05923722120c2411f66)) (q (ReplayFast.packedGroup 6 0x9415784e709ca04240bc8a470d661f9c21380a90ce60b7435a8733056227841f78353006e1ddc00280531eae3c947688f5b1cb6017440c806880a70ebc46a907f00a608b4751403782fa05840f7400f812a0c2c04a8217000200dc0f9808f038a059404481bf039206dc11980b508c20094001800e806f00dc0e28095011e05940ae803f039206dc2af86df01da1ad40508a6901722d345bf8b39052e0b4c53b410983e6022404780b509c2095c2b740ed838a0254047816502ba00dc36f800103e6025404781c502ca02240e481b7042e08cc27280b5004a076c25184e108c205c400785c50a5e08e405240b583e606fc0e2823309c20d42050c1c5012a023c0b2815d006e1b7c00081f3007e02240e4823302120c6c05a802509c221fa01bc001038a02540478089039206dc10b8349006e028205ac1db09ca1284055c56f17ca0382050c16506460c2c012800f046a0ffc1b983db09ca222407040378112023c1a4802503b607240e280ab000207cc04a816502ba06dc10b8233061612842e2852f001e08d41bc86610eda11844f0400f83e6035c08188e30379002e00587d71ded002e70a87d51bf900060e28095011e05940ae803f011206fc0e481b7041200dc007800b014202d41a4830b004a025c0dd800081ab0ce42c440019f4a3e2c7598ee702a6272c5568b5907da0644134862f000102d60ae80b51d662dbc2fa8a6e816b05740dd40a1812a0ae4007c037038a02540478165042e28d406580eb038a057404a803f037e072410b800f1f0a3b847d28fa9014228c41c18f2f061609bc7d3870f01a902861628a36806f08cc17481c5012a023c0b2815d006e2ddc04a808f038a05940ae8037010e02464148b78806f021c11982e900160244153400f8016025409d8091146d002e04a84a50d6e024404780eb036e0b1c007828905060a2c13b8001043600dc14a813b016a0ac402a82e300a62fac188809f01420c9c44f88a3012e0c840c3907101da39bc75581bf00163b72076c0ed1cfa3cd4759835b15e60bb47b540ed8abe1f5c12c40b5812a06dc075808f0122129435b82c7001e0a24141828b006e04ec06b82b3159500de2528f85006e380c17180b0806f3ea40008f5d056a086c5f58311013e0c9c04b8e73030e3ac401b822d037e227c0058ee0801f025416384a50d6e03ac0ac84f5001e03b425582c91ce6045405a826f01a903b604a8159094a1adc163800f041206dc07584f501da3ea408a826f024104560758095058e3ea42af8f2f0cea068408a82851f0a07140df8eb115d63b820d0c27b02431c3c7ae40ed8122129406b82b10622025c5f58095058e023c14a813b05922a8473e80e301ce03b479a821d0cea093c455907f1082014c0008235030e3acc0a9812081db3f0c137870f1ed5003e0db80eb012a129435b82c702b213d4048808f1f8206840e68fa71cfe2fac18880d7052a04ec04b82091542003c79b826f04d20354193800101da061c10d889f1d6a06fc0058ee8801f039c0718fc1012a3e9c158803f036e157c10e800f0002014c44f892f1076092c127818b0cf63ba42b98fd0801f08747d3808f04fe08d47c681871d6a06fc774894f0706003c5354159812a129435b80eb036e08cc0e18095058e024425280eb036e0c440ac41c3858e129425084f7013e056625581a105923eac37c8fa8829708f40178292828317540f18544826308cc0ae82750372060446790a0821f071407d40eb8466071c0758131042e1ad40878459028228ac18580cb01f63dd45ba86af16fe1cbc4c7413f827e2aa20a0c22f04bd043e075823300f6048c174814a81d7082411982e9010e060c043823305d2043c5cb810f01d60bec11982e9026206dc0fc85ad03ae2ddc0da8505020e037452181ab21d903ae075810f85f6021c11982e90262082410b86b5036e060c39e812303f2075c02b87490f5a1ccc443888d190a1fb447e8141035605645c1810f16f103ae11982e905f60cd456982091552021c5cb832d02621ad40db87070e3a048c0fc8b8103ae070c5bb81b5169e03ac47c84bb08b204ea075c4190bfa40044b984591dda206c075813b070e3e1217dc08704660ba410b82a6852f0eac5c9415d8a520c72053c0a7052e0a6c0ae42979b4609447c34131846604c40e3c1d703f104c60e081c7039204c414b82fb0fbe03ec22c8a2a826308cc174813086171a0408e4131839208cc3968459023a04c407d8a2b045e0c2a193c0d701423ffa0e6cfd91f7208147e54003839a000a191d0470005046e08d8002863b3cec001409b8136000a0acc15900050c563e38002819f033c001430f8aae000a184cfe500050c0e28e800282cb059400142818502000a17dc2fb00050bd617a800285f33c3c00142f18f82000a009c01300050ba64b680028287050c001417782ee000a0d6c1ad00050b964ca800285bf1c6400142bd9caa000a152cff50005048e09180028547264c00142978c96000a146c87b00050a1e4ac800284eb2544001424d849a000a131cdeb0005090e7f6800281a7034c001423ba0b2000a119c5ff000508c63008002845f177400142158c06000a109c51b0005083e289800283f3186400141f38c2e000a0f5c5e3000507a62f0800283af177c00141bb96ea0b145b741af835e3d7c1678d96835f08841648d92834f) (q (ReplayFast.packedGroup 6 0x207c87b8fe703560f6c1e88031012a010c6e3833d042e06dc0fc8fc9045e12c408c86df1c363a343068f26814b0c0c3da863b0c6219fc05286d50e4a3f8c19e87111f8d002610a87d70f961f543da82bb0012412c06084e503f208bc0eb86df1fba3f1c0d587111fc5030610b90df03d2034c1a088e31eee04940b64009a1be1e8420f837d0fae1f2c3ea87b501ee0d1c10b800920960304158835307520eb446a907f046a28344748971025903061a088e31eee23a47be4009842a0aec86f83a90a6a0604060821706a60df43eb87d50f6a07941d6834111c6235446c809b1eee3a9c61890891b2e05b4015807f001205ba060c7a10dd610dc12a80d1047a04340a54021842e008205cc82b10622edc0d881b4816b20c40f7403384620be2002c0b5042e00140508a35042a021c17c82c116de02e411482b920960af42d68215010e085c0db83c701821a7c111803303561dd2019cfc30e263dac1a0827d0066059a060cfc10fda1bfc3858fc5219e3f0a05cc21505f22f04351904b078e02542488625040102d605a8209153d02d619e8213146a06dc050800516ee29bc04382c117822d1c0ca84110bf6379c0b184f9209615c4580808500e6021c1e38d07039502860a28b7681370254041c0010136420444181bf0392020c3bb83170fd62d3204dc0010c41006e4c5801b2235024e51681951415024619e8882811307a44d1408383920e92037c16d01122f92032c6bd1521017611885c480b72d7c5014051842e0b02026c06f150500d6163813b151900a601486948067085c00c8465150618b465580fb013e00f404d402d85ce359a014c52b0e4a0c3a013c243040e0a92010c34111c6017200fc01f004234a41688d02804308841678cfc803f2f445e682c917890046026809c801b003421782490d0200cc010821309c2139408e80270052024415380210d021384272811d004e02443408021023a009c1048213036e00b401984e109ca00a42738d7517ae03046c0805b003e003421780110306039c028888315060b046c88019031a065410e86791ad6094c01a8847116101460168033004213842728681023a009c5eb82310b8a084c23185290ade21fc297803f005e02943768adb0d660f1c312834100a20c02016c0270d02008427384e509c2084c006842f002208c401982d1005a06dc69782790b8a044470b801901ae2a0c66c852f012500b60068021042610bc0088a350276009c340811d09ca13840198029042628dc1b382a6805308c45f28ac30d3e0bca013c1f3004300340108dbb040a3702010c00d05a20a6c7e1401183ae083c803400d80f600340088d391a12197404140118022003401980210426138427380290046009c14081011196080c7ec800f1c3a3b047478feb0062044429d87b90fc62942013c0330046420c27384e5110626a407c8027005900a601084e709ca13841098231002200347dc8e790d0204740328029022238240db80d70032336454181ed012700bc05240299dca00347dc8681023a3eec10980110126220c5418a3901ca3ccc00c821d05fa382401489a5031a063c07840938426021c0f982a70123269c17a406580660242010c011004207c47d4402180220034019802100ca0a041018fcb04a209b2032c0f91f9609447ec402d9e3e3a3c7f48f491fd63b040fa9005026900862d68060802300340198daf1b922f5c32e807b089e114c1178011150608cc0508982801b00cc0068daf17ae37041068dbb0042373c1078023827a08c4270830c804337041068dbb17ae00cc011803109c615246c0820f2106361c270800f13523f3c0108d7c804737041068dbb0e42083c6e087cd041a36ec5eb80332106361c0118535056e35f4013c23109c23f3a011d0831b0e37043e688cb1afa14ec15b400d816a084411082171f86008c4418f4309ce083c2728e8721063f840728f1b03a622ac458907f005a422400680270562035c70b4023844208447e18d2f006608cc011822f0a52024a011c2330066019478d81011c2e139c10781ad1d0e04f475e802700463f8a05ac6910481028627081f8812307cc060408f811e3cbc1688d8c811f08141288d8a811319f408e40818d7a2de2034c1e92089018611881f880bb06bc7b08f7705a23662029c6db05060a244ee4037836e0c42012cf411fb60bf4742400f83e62052003c217019500160488b7680030004107800103ae08cc0fc40018112023c04a8001016a009400781c9000a1fac3cc87ed007e06dc10b800702ee036406b913d02060d0a003c0070112023c00080b5004a0aac10b81b701aa072400780050fd6069c08440078392003c00287ed038a0254047816502ba00fc10b8625000e0cb4471828f046a04ca003c095007e189410b80070682025410b8001001e072400287eb0f321fb404387b509f2023c0e28165011206fc10480730abe139405a84e10212139c01281fb02f615540c1866101520744095887111ea00dc02e805305b6310c6308c99105a338c1c18ac480bb030c6998c4918ce32845cc8ce880a71fbc1648c2918d6313404087d2806f34bc69c82c91a11001e00081c9001e00143f5828f000e0422002c1bf0466003c0f680870f6a00040f98095011e07140b2803f011207240db8209042e157c0178289050609dc34c817b014a127c030887f0b8a) (ReplayFast.packedGroup 6 0x42e24480128213085c177410784621fa2081c997002503fe083801281fb195400940f9844a004a00cc217003103de11882f281eb20f400940f1842e395a077cbe1002503b6601801281cf310400940e584622602071c2170631037e0738012815f02bc00940d98a0a004a06bc21701ad0356095801281a7049c00940d1822e004a066c217068102d619a801281270ccc00940818d82167a024c081172d011e0098b09008e039c20a8594808f085c009829d11262c2200ec31f0027085c00982091415004e0db821703ee004c40b82a700f628d4501801d1472011c0498a1309da0b2c4438a1f200202140244093842e004c40b82bf054e036451488f7048628dc3998198808f085c0098817062a0a9a00ec2171406004c40b82bf054e036451481e905e228dc782888d11fa049411882170026205c15f82a705e228dc17484f900f628d409d846102ee284c02d86f28027085c0238a41042e28f403d8a35012600748258a37143e23fc51481b70412004c5018a0b14720b2c1668a1301a628b2049c217016a28f2023c2171482024c0728046812712e40664047842e280c03d8a3503de1af40238a3701260b4c5144093842e280c0f783fd0412282c10b83c5019a0b5c1ed808714722f04516807b146a12bc4b38c330e662832023c2172096287c0f78a03010e28e45e08047145201ec1518938808f085c516840f07fa1fc403d8a350412282c04980490bf6055c6f38895112e0a844b488d1008e30ca066c217142606dc501821700f628d4165904b143d011e0e78046810b0eec04240cb845e046a061c4850401008e24080228053120c01440c1845e042a00dc56b003502fe20c88e081630f0c0b940ad83d2150a03cc72700f102960f58236808f05a4023408583d2033203bc1e902bd016e10b81a300b628d2025c23b042e2f045338801010e0bbc03b8a6507ee141435e85d70fe22b640ab8895113225a4428823f0e66412c0258a6100860f1c34887e70e3e1de405f40778d7a175c11d8077010a412c0604085842e08ec0618a610162074428285d710020f140438bc105de02b42fd80a51212021444a8073046a323c5388525123612a40d282290d4630ea061c077078a333c0a140c18a0a012c4498a608163141435e85d714ae02c419a88930ab502b644e823b014b2b645338bc100ef20c453b4041800a002c002833d0082082454f802116f217f403b4021846207a43fc82e50026021c82582c300de000416f8021183a000a03bc217067a01041048a9f007e2d1c208823109f228d40db800503d21fe453781cf13b21fcc05280d905e22cc45b7826707ea0d147828887111a40040ce8873117207fc0fe80e301be06240c5846102ee2b2406b81a3162e08ac14f812b00ee210c425849711ba148c29385750c56138427286e3180e15ba052c82b16e9010610b82c104122a7c2fd821705820cf427c81b7000a07a453780a516f220ac5ba80d9078e2cc40568b470a9a2dbc0af88f706ce32dc29580410f6502b600281e9015a150c4be81770d9206a2056c217146a06dc537800501b22cc41fa83c7083213e40f481a3162e170406e80e71602106c12a80cd112a21d478281e116de058c17f826106cd029610b8a35036e00148258b010666039c20a85c10346034c25c8b4700de00141048a9f036e29bc0528b6f0a9a1eac0ba40a5800a082454f8ad9112e234447f8b31131a2dd41e389bc81470b2c8258b0280ff085c118833d024a0ba40a786db1c21004610b904b0682238c0db80d70136357c5f78df1042a1fec19e8059044237b46f980110046080c131802880b3085c06b88e30682026c6f882d11abd010e1e387ec80630f1c101813d0fd9009601280fd059e03d2015c0ef170500a603d80f8801707a40304009801600243eb87d50052048c11787b5005634a427091188057004c0918131091a01ba014c00b2096002400587b50faa1efc3eb80290f3e1e8c01581e9049a000419e820f00de268c01089e10a8500ae3ea87cb0fae1ed43df8009001600a442f83a908b201bc7ee90330cd2000461d40299fbe1164037400b8016002411987d70faa1ed41d4882b01b62d440f483ab03f2085c0db8209167a13e4000824514f60764508813906462e0c33087570d6a17540148b0d00562b54056845900f614b406b8e1480571b2419c823501fe0ab2014c33301ce267c1b280428017002406d81e9024a00fa004c0090016036c3da882b13d62d441d58209167a076447f87ab1705002e004882b17161ed410481d90bf6085c0db8a7b048a036c3eb87cb0f7e1f541d4803106a620145c1802b001604bc32a807b16f1002e41581b714f61ed412a80291fba1d5402c8ec306723f6c56a87050df602b47e08fd9028e002a02cc25519ca089c27a873a80533c240148309037204a2015c217036e29ec1be8fdf014a2c342cc8255037206fc7a38ebf1b8e0164125835b005622c478e908904fa01fc05140a585d60ccc32a8f7f16f230d41a04031801220ac5c587b5041207642fd8217036e29ec12280db07522cf41a389bb02722e0c2ea80310f2e04bc32a819700872de461a8ad480631a2c2ae400980121f5c3e587bf0faa0854018824d0086139440f40438f6a010c0f48125062500c601887b51fbe010e7ee87250d161eba018c2150f6a01bc1818005014a)))) (q (q (ReplayFast.packedGroup 6 0x1ad40db8099154e010408a8046802b06dc0ec85fb14ee2c2407e8040801f003c00a801b05460f1c03d801905e2032c23081110db6129c37680cc803708240db83c7006601ec028804100b6004400d832d022e009c36d873d03061bb42ec8b050bf6221c8008029006202da014c05103062b6401a8eed16a1009e15183c7006601ec4de85f90eb632dc03b83d5017a009c39589db13ad006e03d8033036e016c008804101ae08241518007078e011406e84e5110600b43108029009a1a04015801b0e1226dc01a8cb7020a1eca01ac035030500b603d8033036e016c0088209078e010c3f589bd0e661a2c36d873d030600ec25380df0dda00b2022c05b01a621bc43a8ab701fe13ea018c9c5029900560078014805706dc06b80cd00b237b200ac07b006204940f5805b067a002c00286db0b8e00ac0288209002a1cf40c18b05110e40044b980e7008a1bb40248eed142e062401a80dd077e106c14389c90dc21a5c68980be809301ec09281eb00b60cf400580b301b201fa022c02d161900560188209002a01aa018c02b00a201ec01881b70082035c02d803d159629c40518044807b08a409d8e048057021c22c804500f600c40db802b01ae016c0f487f90016000401e4045959603145c1403d89c202ec03d8041036e0f1c09d8bf51bf630742b7805d039637743f38e0b0a46058c1c387330282299a015c1b700b6035c02086db005604ec0408e0880330f1c03d80c10195003e104800f0d46006201ac051032a160c4148b508033006419e809501f5006619e82a300f6120c14c812d0382012c3f6805f0185003e03d83c7001e1fac3f3869f0e6600640188aaf013a25ac47b8763014a001409981830e7a015c0e5803b03123bb444a887501f203bc59d402d90522c2a00cc1b7078e003c3f586990d3e1f9c00c8be50dd214f425380b0803306dc1e3800f0fd61a640bb80350fce1ccc03d81830e7a015c01d802d08ca013400c8063003620a42c1402d878e1fac34c8177005a01d403d81b700ae1cf40028007025e00ac09d803d09ea139414680a7033e39cc7d781b901a23ac47ae816b04e22204047403d80f60f1c3f5869902ee0014015813b0fce1ccc39e80570076001c01e84e7136900f6002802b02761ccc39e8057007617f4003882901fa2c2c19c9057064a0f6c1e8826b04b61ad407984bb126624040b1889101d900ee5cb80490e9100b603d81b700ae1cf400283c70fd61a44003802d025e00ac09d8da905b636d427288f31b6221d440c80ef172d00b60288465009a00640164035878e003c3f580350d0205da01ac00f078e1fac144800f006a00ec03d83c70fce1ccc3f5828304ee0b8c054803d036e0064086809f1daa026c1908713025100ee0078045078e1f9c39987eb0d3e01ec35a86d5120a0aa4144803b00a6101402b81290105014e03d827705121a7c48286b500e2014a01ac3c70fce1ccc3f5807b07a200d402a86b500a60b5413b8071836e02a404f809b064a04a202ac3c70fd60a0c1448054808b0f1c3f5807b097243dc5f2803585060f441ee81ab05120b82007c00f00024202007c3c700f6003c01889c5030a2b7a009c051223617ec292805d0926237a007c1b700f61a2c0bb800500261cf402b80710ad6003c022822f005607cc01a404580f6001403084e1025e00ac09d8bf517ee0172007c0710ad6004c34581770a9206dc1e3807b021a003c03084e1025e072c08d804503b6061c02e82d902f5003e03d8057001e1524093856b0306001400383c70b5a16bc117810f00561a7c3ed813b039607cc1398a43011a03ac73981b3001a037c4018b0a801f15ac03d80050a92001c0078079045e00ac09d81f31f4901e603d8005078e0184270812f023600ac0ed813b1a020172007ce0d17fa2fec0074071836e1a2c0bb80130e7a060c03d8057000a15243bc8007078e014423285fb0032072c0b180ed110e2234485887311fa01c47068bfd0ac62fec27081f30a460172038c07b0d1605dc0028007078e08a4015822f0066271427284e100e20b446b6870701a901c65fa84bb01ee1ad466c401b9bbe35741688ddc802701ec3458177000a15240db8779000e0f1c3fd80871782412c00d8051045e00cc4e284e509c205fc11189390396055402e8ac3081a058c29180790d6a010c34880710bf6004c0ad81fc80e32a545298aa9153604ac54c8093039e03b43f883fd068a01c40818887033a252417b871e8027021c0288bc10b060654009801d15e902c605883c7010e341c23283a709de072a035c6a30531006e2b880870ff601ec00d801500621194840806b021e1a7c111817f07be1b7424f81f300b9043e07d801f03e60ca200acbc1010e01ec19e86a3012a124402187dd021e00540e5410f83be043a00dc5ab024a006a099c751119e04c629e8be4825f0a8c1e3807b0002032c098801f018100860f4824d024a0082096c06103ae00cc1e382191aa61fb2025c5730fd5005600a8d528027012c00940b9842e02e201bc217006d04ae1838012806b00d400940038462000a094c1610025031610b80c480db085c036405780ae004a04cc0990025049e11881ec82430754009407580ea004a08dc217043d031e063801281930324009404f842e013a08cc2170b49045e58c8012822b218c0094111826e004a086c21717d5) (ReplayFast.packedGroup 5 0x10bc019400580020c540ee800500f6035a002c33d0016047c00280af002a0024569400b80f61b6a004c0d914010006005807b000200240028015161603f42fd84590211002603d80010011002e001807b0002002c1238109007e002402080af0bb200545a78b0b0822037c00e809301ea21b443786fb117a21d418283c903cd002e03d800a802b20c4001400b8006082c02080af00020024005802f001e000c08e863702da04c406d400b800607740fb8e15106203c458580df1d090026007904b01c100060018315056207740058041015e02b43648013002a00040e281c9037e113402880091bfa3ab47c38edf00ce00dc01c82650326054c78380971c76086c4d54015815a1b242038015028e019c088800f0616005c0488290802b003c1848d67002a38141858032802b2fec3fc80228027000c05686c9080e091c16280510116118412e400f8f6a000e0018051002a000c00f833d041e13e40078171036e00a40e7804116fe1abc08a85d90452006c0f48089004a00f467e8cff0bf603f406b810d1612004c82583391f6e01b42e4401b801e006a012c027003e083c0018015067a003c044820915420764114904b00de2a5c19e888309ca139c0124027801e0824553801f067a0054007802704522dfa014c1b70051009e00f820f001e2dd403985fb0056009c00f820f067a00540db81bf0d6e003c5bf86af007a3b8c06b809f032a1cec5a6402b803e13e4007809902162c22013c01f041e06dc0078114803f002c001800f0212006e0db8a7701c201ec8258005041204fc00d88872002039c584401b801e03bc5c9400388b2003c1858001036e006c0f9807b003613942738027003e000c06b8017001e05c427080aa802f11840154003803613942738027003e118403d80070abe003c0168005150e07a43fc8c1d00060464571803107f202d401980c91ad2005c6b3402d803613942738027005a00c40198d690dfe35b2019c151059e3852018cd6302a23812016c0af005100ae0f487f9183a000a014c00f14ed009e00a81010992048200dc07b000e0054007806103d207ac002800101f628ac877800d022602bc0324015802a048c27282a3002a048c0078529061601ec0b8801b0abe08bc27084630502013c0ed83d702aa052400080e1019e01a408386b5023201f4072822117fd006e270828103b603a4071815c802b01ec00a401987f202d40634015801e005482580e111fe014400c820903b1006659c8b75036e2e540708a7701f2221c8008ad9010a2d3200ac0510546001c0078099036e082400a80a114ee04fc0578b930d7a011a00ac00f0546001c1048015071a)) (q (ReplayFast.packedGroup 2 0x4ac00180b900b500060078003036e000400281e9024a0184415820b14f60084037904b00a2298412380df09ce3a12002c74b00050006000800500f6002400381dd01ae016c005904b019a00446f7400ba096045a004c0031056003c0ee805b000e035c5bc8ad509f61b0400c888d00e623f400684bb0a5a) (q (ReplayFast.packedGroup 1 0x409f8001001e000c0db807b02562a54049800703d209340108125002201440378013015a066c16a8004800f000400781d8800b000c000820b1c2a) (ReplayFast.packedGroup 0 0x824003904b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35482 : (runProg 6 (evenMask 217) (s35482,get4 s35482 0) p35482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h32 h56 h64 h76 h80 h84 h96 h99 h103 h108 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z755 80),Z4753,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),Z6080,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6987,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3427,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1030 84),Z5152,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u99 Z1845 99),Z6370,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7148,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3679,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1170,(R (R Z5533 u32 32) u96 96),Z1170,Z1170⟩,⟨(R u56 Z2044 56),(R Z6544 u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2846 56),Z7509,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z501 76),Z3994,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1364,(R (R Z5736 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2250,Z6774,Z2250,Z2250⟩,⟨Z3018,Z7676,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3259 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),Z7027,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1056 29),(R (R Z5261 u32 32) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6424 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2670 84),Z7227,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z369,Z3738,Z369,Z369⟩,⟨Z1195,Z5572,Z1195,Z1195⟩,⟨(R Z2082 u120 120),Z6612,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u49 Z2895 49),Z7553,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z541 76),Z4214,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1408,Z5797,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6827,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z7725,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z927,(R (R Z4858 u32 32) u96 96),Z927,Z927⟩,⟨Z1737,Z6194,Z1737,Z1737⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7083,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z283,Z3540,Z283,Z283⟩,⟨Z1118,(R (R Z5443 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1951,Z6463,Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z7278,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z392,Z3811,Z392,Z392⟩,⟨(R (R Z1251 u96 96) u120 120),Z5635,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2158,Z6666,Z2158,Z2158⟩,⟨Z2964,(R Z7612 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4403,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5986,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2325 109),(R Z6864 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,(R Z7797 u108 108),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R Z5104 u32 32) u96 96),Z980,Z980⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6256,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2553 113),(R Z7111 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z303,Z3595,Z303,Z303⟩,⟨Z1143,Z5474,Z1143,Z1143⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6494,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2787,Z7354,Z2787,Z2787⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1324,(R (R Z5708 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2199,Z6720,Z2199,Z2199⟩,⟨Z2987,Z7646,Z2987,Z2987⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4527 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z6022,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6947,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,(R Z7823 u108 108),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3201,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,Z4767,Z776,Z776⟩,⟨(R u93 Z1536 93),Z6096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z6996,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3452,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1034 84),Z5164,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u99 Z1851 99),Z6380,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2614 113),(R Z7154 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1175,(R (R Z5539 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2048,Z6552,Z2048,Z2048⟩,⟨(R u56 Z2850 56),Z7520,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨Z1380,(R (R Z5741 u32 32) u96 96),Z1380,Z1380⟩,⟨Z2259,Z6806,Z2259,Z2259⟩,⟨Z3023,Z7694,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u56 Z3266 56) 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z900,(R (R Z4827 u32 32) u96 96),Z900,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z7041,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3498,Z247,Z247⟩,⟨(R u93 Z1077 93),(R (R Z5266 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z7235,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3759,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1199,Z5580,Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R Z6630 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7571 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4326 u32 32) u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1413,Z5935,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3046,Z7743,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z4866,Z954,Z954⟩,⟨Z1755,(R Z6208 u108 108),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7096,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3566,Z289,Z289⟩,⟨Z1125,(R (R Z5455 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1962,Z6470,Z1962,Z1962⟩,⟨Z2769,Z7312,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z396 80),Z3827,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1286 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6678,Z2171,Z2171⟩,⟨Z2969,Z7618,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4470 u32 32) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1470 29),Z5998,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6869,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3064 64),(R Z7801 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),Z5128,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1829,Z6270,Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z7115,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3632,Z314,Z314⟩,⟨Z1147,Z5502,Z1147,Z1147⟩,⟨(R u103 Z2013 103),(R Z6508 u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),Z7371,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z476,Z3874,Z476,Z476⟩,⟨Z1347,(R (R Z5714 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2215 u35 35),Z6725,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2991,Z7650,Z2991,Z2991⟩⟩,⟨⟨Z696,(R (R Z4534 u32 32) u96 96),Z696,Z696⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6959,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3102 u108 108),Z7833,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4800,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1565 29),Z6118,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z7011,Z2435,Z2435⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3458,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1038 84),Z5190,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1870 u108 108),Z6402,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z7159,Z2628,Z2628⟩⟩,⟨⟨Z354,Z3724,Z354,Z354⟩,⟨Z1181,Z5548,Z1181,Z1181⟩,⟨(R u103 Z2057 103),Z6560,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7541,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,⟨Z1394,(R (R Z5746 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2267 u12 12),Z6813,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3029,Z7708,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u56 Z3275 56) 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u20 20),Z4846,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,Z6156,Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z7055,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3505,Z263,Z263⟩,⟨Z1095,Z5419,Z1095,Z1095⟩,⟨Z1940,Z6442,Z1940,Z1940⟩,⟨(R u113 Z2726 113),Z7249,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z382,Z3767,Z382,Z382⟩,⟨(R u56 Z1205 56),(R (R Z5599 u32 32) u96 96),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2122 109),(R Z6638 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z7590 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z550,(R (R Z4379 u32 32) u96 96),Z550,Z550⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),Z5962,(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2317 109),Z6844,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3050,(R Z7748 u108 108),Z3050,Z3050⟩⟩⟩,⟨⟨⟨Z87,Z3335,Z87,Z87⟩,⟨(R Z960 u20 20),Z4886,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1760 u97 97),Z6218,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2529 49),Z7101,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3575,Z294,Z294⟩,⟨Z1135,(R (R Z5461 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1968,Z6475,Z1968,Z1968⟩,⟨Z2779,Z7332,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3843,Z406,Z406⟩,⟨Z1304,(R (R Z5662 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2182,Z6683,Z2182,Z2182⟩,⟨Z2975,(R Z7636 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4503,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z6006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6876,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3068,Z7806,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3394,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1022 84),(R (R Z5141 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1833,Z6284,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7121 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3641,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1158,Z5512,Z1158,Z1158⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6516,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2831,Z7493,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z486 76),Z3879,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1353,(R (R Z5719 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u99 Z2233 99),Z6736,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2995,Z7663,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4546 u32 32) u96 96),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1500,Z6055,Z1500,Z1500⟩,⟨Z2381,(R Z6975 u108 108),Z2381,Z2381⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7844,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3216 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u80 Z827 80) u96 96),Z4810,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u29 Z1569 29),Z6123,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7019 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R (R Z5236 u32 32) u96 96),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6412,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u84 Z2663 84),Z7207,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z360,Z3732,Z360,Z360⟩,⟨Z1187,Z5557,Z1187,Z1187⟩,⟨(R u103 Z2063 103),(R Z6604 u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7546 u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4154,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1403,Z5756,Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6823,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3033,(R Z7715 u108 108),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R Z3287 u32 32) 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z922 84),(R (R Z4853 u32 32) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1733,Z6186,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z7060,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3531,Z270,Z270⟩,⟨Z1112,Z5426,Z1112,Z1112⟩,⟨Z1946,Z6452,Z1946,Z1946⟩,⟨Z2743,Z7268,Z2743,Z2743⟩⟩,⟨⟨(R u80 Z387 80),Z3794,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u84 Z1228 84),(R (R Z5605 u32 32) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,⟨Z2958,Z7607,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4387,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1443,Z5978,Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z6857,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3055,Z7754,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z969 84),Z5092,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6246,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2549 113),Z7105,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3586,Z298,Z298⟩,⟨Z1139,Z5466,Z1139,Z1139⟩,⟨Z1973,Z6482,Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z7338,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z5677,Z1315,Z1315⟩,⟨(R Z2186 u108 108),Z6696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2983,Z7640,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4517 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z6014,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6895,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3072,(R Z7818 u108 108),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3401,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z5146 u32 32) u96 96),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,Z6356,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7132,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3671,Z332,Z332⟩,⟨Z1165,Z5523,Z1165,Z1165⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,⟨(R u56 Z2841 56),(R Z7505 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z497 76),Z3883,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1357,(R (R Z5724 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2244,Z6754,Z2244,Z2244⟩,⟨Z2999,(R Z7668 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),Z4554,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),Z6070,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6979,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3169 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z756 80),(R (R Z4757 u32 32) u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z6082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z6993,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3428,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u84 Z1031 84),Z5154,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u99 Z1847 99),Z6372,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2605 113),Z7150,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3691,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1171,(R (R Z5535 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2045,Z6546,Z2045,Z2045⟩,⟨(R u56 Z2847 56),Z7510,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,⟨Z1368,(R (R Z5737 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2253,Z6794,Z2253,Z2253⟩,⟨Z3020,Z7680,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4817,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z6132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z7029,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),(R (R Z5262 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1917 109),Z6426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2674 84),Z7228,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z372,Z3741,Z372,Z372⟩,⟨Z1196,Z5574,Z1196,Z1196⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨Z2916,Z7559,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z542 76),Z4234,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1409,Z5814,Z1409,Z1409⟩,⟨(R u45 Z2307 45),Z6829,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3042,Z7730,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨Z1749,Z6196,Z1749,Z1749⟩,⟨Z2522,Z7085,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3542,Z285,Z285⟩,⟨Z1119,Z5444,Z1119,Z1119⟩,⟨Z1956,Z6464,Z1956,Z1956⟩,⟨Z2754,Z7285,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z393 80),Z3821,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1254,Z5650,Z1254,Z1254⟩,⟨Z2159,Z6668,Z2159,Z2159⟩,⟨Z2965,(R Z7613 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),Z4422,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u84 Z1454 84),Z5988,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2326 109),(R Z6865 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R Z7798 u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,Z5108,Z988,Z988⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6262,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2554 113),Z7112,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3596,Z305,Z305⟩,⟨Z1144,Z5478,Z1144,Z1144⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6496,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u56 Z2792 56),(R Z7355 u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1327,(R (R Z5710 u32 32) u96 96),Z1327,Z1327⟩,⟨(R Z2210 u35 35),Z6721,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2988,Z7647,Z2988,Z2988⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4530 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),Z6024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6951,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7824 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3202,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 (R u76 Z804 76) 80),(R (R Z4773 u32 32) u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1552 u96 96),Z6106,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6999,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3454,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u84 Z1035 84),Z5173,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u99 Z1854 99),Z6382,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7155 u108 108),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3716,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1177,(R (R Z5540 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u56 Z2049 56),Z6554,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7523,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z524,Z4011,Z524,Z524⟩,⟨Z1381,(R (R Z5742 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2264 u12 12),Z6808,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3024,(R Z7705 u108 108),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u56 Z3269 56) 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,Z4829,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7043,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3500,Z256,Z256⟩,⟨(R u93 Z1082 93),(R (R Z5267 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6434,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z7240,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3761,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1200,Z5585,Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R Z6632 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z7576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4327 u32 32) u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1417,Z5954,Z1417,Z1417⟩,⟨(R u109 Z2314 109),(R Z6841 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3047,Z7744,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4873,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,Z6210,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z7097,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3570,Z290,Z290⟩,⟨Z1132,(R (R Z5457 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1963,Z6471,Z1963,Z1963⟩,⟨Z2770,Z7318,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z397 80),Z3829,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1287 93),(R (R Z5658 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,Z6680,Z2172,Z2172⟩,⟨Z2970,Z7623,Z2970,Z2970⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4471 u32 32) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1474 29),Z6000,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6870,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3065 64),Z7803,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3385,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1019 84),Z5131,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z7116,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3633,Z321,Z321⟩,⟨Z1148,Z5507,Z1148,Z1148⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6510,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2828,Z7373,Z2828,Z2828⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1348,(R (R Z5715 u32 32) u96 96),Z1348,Z1348⟩,⟨(R u99 Z2229 99),Z6726,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2992,(R Z7660 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4535 u32 32) u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),Z6050,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6971,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7834,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 (R u76 Z816 76) 80),(R (R Z4802 u32 32) u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1566 29),Z6120,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2452 64),Z7013,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u76 Z185 76),Z3460,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z1039 84),(R (R Z5211 u32 32) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨(R u56 Z2645 56),Z7163,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z356,Z3725,Z356,Z356⟩,⟨Z1182,Z5553,Z1182,Z1182⟩,⟨(R u103 Z2058 103),Z6562,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7542,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z530,Z4138,Z530,Z530⟩,⟨Z1395,(R (R Z5750 u32 32) u96 96),Z1395,Z1395⟩,⟨(R Z2268 u12 12),Z6819,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3030,Z7709,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3276 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z907 u20 20),(R (R Z4849 u32 32) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1724,Z6178,Z1724,Z1724⟩,⟨(R u113 Z2510 113),Z7056,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z265,Z3506,Z265,Z265⟩,⟨Z1107,(R (R Z5420 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1941,Z6444,Z1941,Z1941⟩,⟨Z2731,(R Z7265 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z384 80),Z3773,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u56 Z1211 56),(R (R Z5601 u32 32) u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2133 u97 97),(R Z6640 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2946,Z7592,Z2946,Z2946⟩⟩,⟨⟨Z555,Z4381,Z555,Z555⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z5966,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2318 109),Z6845,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R Z7749 u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z88,Z88⟩,⟨Z962,(R (R Z5062 u32 32) u96 96),Z962,Z962⟩,⟨(R Z1761 u97 97),Z6228,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2530 49),Z7102,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3581,Z295,Z295⟩,⟨Z1136,(R (R Z5462 u32 32) u96 96),Z1136,Z1136⟩,⟨Z1969,Z6476,Z1969,Z1969⟩,⟨Z2780,Z7333,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5665,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z6684,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2976,Z7637,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4513 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),Z6008,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6878,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3069 64),Z7809,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z141,Z3395,Z141,Z141⟩,⟨(R u84 Z1023 84),(R (R Z5142 u32 32) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z7129,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3653,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1160,Z5514,Z1160,Z1160⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6520,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2832 103),Z7501,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z488 76),Z3880,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1354,(R (R Z5720 u32 32) u96 96),Z1354,Z1354⟩,⟨(R u99 Z2235 99),(R Z6741 u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2996,Z7664,Z2996,Z2996⟩⟩,⟨⟨Z714,(R (R Z4547 u32 32) u96 96),Z714,Z714⟩,⟨(R u29 Z1505 29),Z6060,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6976,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7846,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4812,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z6124,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z7020 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R (R Z5247 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z6418,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2664 84),Z7211,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z363,Z3733,Z363,Z363⟩,⟨Z1191,Z5567,Z1191,Z1191⟩,⟨(R u103 Z2065 103),Z6606,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u56 Z2859 56),(R Z7547 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z536 u12 12),Z4171,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1404,Z5776,Z1404,Z1404⟩,⟨(R u45 Z2300 45),Z6824,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3034,(R Z7716 u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z923 84),(R (R Z4854 u32 32) u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1734,Z6187,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z7061 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3533,Z276,Z276⟩,⟨Z1114,(R (R Z5432 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1947,Z6454,Z1947,Z1947⟩,⟨(R u56 Z2747 56),Z7269,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3797,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1230,(R (R Z5606 u32 32) u96 96),Z1230,Z1230⟩,⟨Z2152,Z6658,Z2152,Z2152⟩,⟨Z2959,Z7608,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z593 76),Z4394,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5980,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3056,Z7759,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z970 84),Z5099,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6248,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2550 113),Z7107,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3589,Z299,Z299⟩,⟨Z1140,Z5468,Z1140,Z1140⟩,⟨Z1974,Z6484,Z1974,Z1974⟩,⟨(R Z2784 u120 120),Z7341,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z5701,Z1321,Z1321⟩,⟨Z2187,Z6704,Z2187,Z2187⟩,⟨Z2984,Z7641,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4518 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z6016,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6912,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,(R Z7819 u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3413,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1027 84),(R (R Z5147 u32 32) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1838,Z6358,Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z7133,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3672,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1166,Z5527,Z1166,Z1166⟩,⟨Z2041,Z6540,Z2041,Z2041⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7506,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u76 Z498 76),Z3885,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1359,(R (R Z5732 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2245,Z6756,Z2245,Z2245⟩,⟨Z3005,(R Z7669 u108 108),Z3005,Z3005⟩⟩,⟨⟨(R Z746 u16 16),Z4570,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R Z6074 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6982,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3171 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z758 80),Z4758,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6994 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3430,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u84 Z1032 84),Z5156,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u99 Z1848 99),(R Z6374 u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2612 113),(R Z7152 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨Z1172,(R (R Z5536 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u56 Z2046 56),Z6548,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7514,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z505,(R (R Z4006 u32 32) u96 96),Z505,Z505⟩,⟨Z1369,(R (R Z5738 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2254,Z6798,Z2254,Z2254⟩,⟨Z3021,Z7689,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3261 u128 128),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4819,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z6138,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2495 49),Z7037,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨(R Z2675 u120 120),Z7230,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),Z3756,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1197,Z5578,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6616,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7567,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4314,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1410,Z5816,Z1410,Z1410⟩,⟨(R u45 Z2309 45),Z6831,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3043,(R Z7741 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z4862,Z936,Z936⟩,⟨Z1750,Z6202,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z7087,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3550,Z286,Z286⟩,⟨Z1121,Z5451,Z1121,Z1121⟩,⟨Z1957,(R Z6466 u108 108),Z1957,Z1957⟩,⟨Z2759,Z7308,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z394 80),Z3823,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1255 29),(R (R Z5653 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,Z6674,Z2161,Z2161⟩,⟨Z2967,(R Z7614 u108 108),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4426 u32 32) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1455 76),Z5990,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2328 109),(R Z6866 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3062,(R Z7799 u108 108),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3375,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1016 84),(R (R Z5116 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6266 u108 108),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2555 113),Z7113,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z306,Z3613,Z306,Z306⟩,⟨Z1145,Z5480,Z1145,Z1145⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6502,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u56 Z2796 56),Z7357,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z465,Z3868,Z465,Z465⟩,⟨Z1330,(R (R Z5711 u32 32) u96 96),Z1330,Z1330⟩,⟨(R Z2211 u35 35),Z6723,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2989,Z7648,Z2989,Z2989⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4531 u32 32) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z6030,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z6952 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3100 u128 128),(R Z7825 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3205 u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z808 76) 80),Z4774,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7009 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3455,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1036 84),Z5176,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1856,Z6386,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7156 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z3718,Z347,Z347⟩,⟨Z1179,(R (R Z5541 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u56 Z2050 56),Z6556,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2852 56),(R Z7539 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,⟨Z1383,(R (R Z5744 u32 32) u96 96),Z1383,Z1383⟩,⟨(R Z2265 u12 12),Z6810,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3026,Z7706,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3270 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u20 20),(R (R Z4838 u32 32) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7045,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3501,Z261,Z261⟩,⟨(R u93 Z1083 93),Z5282,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z6436,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z7241 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨Z1201,Z5591,Z1201,Z1201⟩,⟨(R u109 Z2116 109),(R Z6634 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7580,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4334,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z5958,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2315 109),Z6842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3048,Z7745,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z958 u20 20),Z4874,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1757,Z6212,Z1757,Z1757⟩,⟨(R u49 Z2527 49),Z7099,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1133,(R (R Z5458 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1966,Z6472,Z1966,Z1966⟩,⟨Z2777,Z7320,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z399 80),Z3830,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1292 93),(R (R Z5660 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z6681,Z2179,Z2179⟩,⟨Z2972,Z7625,Z2972,Z2972⟩⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨(R u29 Z1477 29),(R Z6002 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6874,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3066,Z7804,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1020 84),(R (R Z5138 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1831,Z6274,Z1831,Z1831⟩,⟨Z2574,Z7118,Z2574,Z2574⟩⟩,⟨⟨(R Z322 u39 39),Z3637,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1154,Z5508,Z1154,Z1154⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6512,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2829 103),Z7390,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z481 u12 12),Z3877,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1349,(R (R Z5716 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u99 Z2230 99),Z6727,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2993,Z7661,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4542 u32 32) u96 96),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),Z6052,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6972,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7835,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z818 80),Z4803,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1567 29),Z6121,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R Z7016 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3462,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1040 84),(R (R Z5224 u32 32) u96 96),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u45 Z1880 45),Z6408,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2652 u20 20),Z7165,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z357,Z3726,Z357,Z357⟩,⟨Z1184,Z5554,Z1184,Z1184⟩,⟨(R u103 Z2060 103),Z6564,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u56 Z2856 56),Z7543,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z531,(R (R Z4146 u32 32) u96 96),Z531,Z531⟩,⟨Z1400,(R (R Z5751 u32 32) u96 96),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6821,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,Z7710,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u56 Z3278 56) 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z920 84),(R (R Z4850 u32 32) u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1725,Z6182,Z1725,Z1725⟩,⟨(R u113 Z2511 113),Z7057,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3527,Z267,Z267⟩,⟨Z1108,Z5422,Z1108,Z1108⟩,⟨Z1943,Z6450,Z1943,Z1943⟩,⟨Z2734,Z7266,Z2734,Z2734⟩⟩,⟨⟨Z385,Z3774,Z385,Z385⟩,⟨(R u56 Z1217 56),(R (R Z5602 u32 32) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2136,(R Z6648 u108 108),Z2136,Z2136⟩,⟨Z2950,(R Z7605 u108 108),Z2950,Z2950⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨(R u84 Z1441 84),Z5968,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z6846,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z7750 u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z967 84),Z5068,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u97 97),Z6242,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2531 49),Z7103,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3582,Z296,Z296⟩,⟨Z1137,(R (R Z5463 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1971,Z6478,Z1971,Z1971⟩,⟨(R Z2781 u120 120),Z7335,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1309,Z5669,Z1309,Z1309⟩,⟨(R Z2184 u108 108),Z6690,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2978,Z7638,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4514 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z6010,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),Z6893,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3070 64),Z7810,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z148,Z3397,Z148,Z148⟩,⟨(R u84 Z1024 84),(R (R Z5143 u32 32) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,Z6350,Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R Z7130 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3654,Z329,Z329⟩,⟨Z1161,(R (R Z5521 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6524,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2833 103),Z7502,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z489 76),Z3881,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1355,(R (R Z5722 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6743,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z7665,Z2997,Z2997⟩⟩,⟨⟨Z722,(R (R Z4550 u32 32) u96 96),Z722,Z722⟩,⟨(R u29 Z1506 29),Z6062,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6977,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3255,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4814,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z6126,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z7022,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3467,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1050 29),(R (R Z5258 u32 32) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2668,Z7217,Z2668,Z2668⟩⟩,⟨⟨Z365,Z3735,Z365,Z365⟩,⟨Z1192,Z5569,Z1192,Z1192⟩,⟨Z2067,Z6608,Z2067,Z2067⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7550 u108 108),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4210 u32 32) u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1406,Z5786,Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6825,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,Z7720,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z924 84),(R (R Z4856 u32 32) u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1735,Z6188,Z1735,Z1735⟩,⟨(R u113 Z2517 113),Z7062,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3536,Z277,Z277⟩,⟨Z1116,Z5433,Z1116,Z1116⟩,⟨Z1948,Z6456,Z1948,Z1948⟩,⟨(R u56 Z2748 56),(R Z7273 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u80 Z390 80),Z3799,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u84 Z1233 84),(R (R Z5607 u32 32) u96 96),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2156,Z6660,Z2156,Z2156⟩,⟨Z2961,Z7609,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z594 76),Z4401,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1448 84),Z5982,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2323 109),Z6860,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3058 64),Z7760,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),Z5101,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6252,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2551 113),Z7108,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨Z1141,Z5470,Z1141,Z1141⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨Z2785,Z7345,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5705,Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z6715,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2985,Z7644,Z2985,Z2985⟩⟩,⟨⟨Z671,(R (R Z4519 u32 32) u96 96),Z671,Z671⟩,⟨(R u93 Z1490 93),Z6018,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6922,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3082,(R Z7820 u108 108),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3417,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1028 84),Z5148,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1841 u35 35),Z6362,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u113 Z2602 113),(R Z7145 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3675,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,Z5531,Z1167,Z1167⟩,⟨(R u56 Z2042 56),(R Z6542 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2844 56),Z7507,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u76 Z499 76),Z3887,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1360,(R (R Z5733 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2247,Z6759,Z2247,Z2247⟩,⟨Z3006,(R Z7670 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R Z747 u16 16),Z4602,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R Z6076 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),(R Z6985 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3183,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z759 80),Z4765,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),Z6086,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z6995,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3451,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1033 84),Z5162,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u99 Z1850 99),Z6378,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7153 u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3710,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1173,(R (R Z5537 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u56 Z2047 56),Z6550,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7515 u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z510,(R (R Z4007 u32 32) u96 96),Z510,Z510⟩,⟨Z1370,(R (R Z5740 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2256,Z6801,Z2256,Z2256⟩,⟨Z3022,(R Z7690 u108 108),Z3022,Z3022⟩⟩⟩,⟨⟨⟨Z35,Z3263,Z35,Z35⟩,⟨Z883,Z4823,Z883,Z883⟩,⟨(R Z1604 u96 96),Z6146,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2496 49),Z7040,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3496,Z244,Z244⟩,⟨(R u93 Z1076 93),(R (R Z5265 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1928,Z6430,Z1928,Z1928⟩,⟨(R u49 Z2682 49),(R Z7231 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3758,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1198,Z5579,Z1198,Z1198⟩,⟨(R u45 Z2089 45),Z6618,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),Z7570,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4318,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1411,Z5850,Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z6832 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,Z7742,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,Z4865,Z953,Z953⟩,⟨Z1751,Z6204,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z7095,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z288,Z3564,Z288,Z288⟩,⟨Z1124,(R (R Z5454 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1961,(R Z6468 u108 108),Z1961,Z1961⟩,⟨Z2768,Z7309,Z2768,Z2768⟩⟩,⟨⟨Z395,Z3825,Z395,Z395⟩,⟨(R u93 Z1281 93),(R (R Z5654 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6676,Z2170,Z2170⟩,⟨Z2968,(R Z7616 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4450,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5992,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2329,(R Z6867 u108 108),Z2329,Z2329⟩,⟨(R u64 Z3063 64),(R Z7800 u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R (R Z5127 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z6268 u108 108),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z7114,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3620,Z308,Z308⟩,⟨Z1146,Z5500,Z1146,Z1146⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z6506 u108 108),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R Z2813 u39 39),(R Z7370 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z466,Z3873,Z466,Z466⟩,⟨Z1332,(R (R Z5712 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2212,(R Z6724 u108 108),Z2212,Z2212⟩,⟨Z2990,Z7649,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4533 u32 32) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z6034,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6954,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7830 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 (R u76 Z810 76) 80),Z4799,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1564 29),Z6114,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z7010,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3456,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1037 84),Z5186,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1857,Z6394,Z1857,Z1857⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7158,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1180,Z5544,Z1180,Z1180⟩,⟨(R Z2052 u39 39),Z6558,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u56 Z2853 56),Z7540,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z528,Z4031,Z528,Z528⟩,⟨Z1386,(R (R Z5745 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2266 u12 12),(R Z6811 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3028,Z7707,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u56 Z3272 56) 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u20 20),Z4839,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,Z6154,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z7054,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3503,Z262,Z262⟩,⟨(R u93 Z1088 93),Z5306,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1939,Z6440,Z1939,Z1939⟩,⟨(R u113 Z2719 113),Z7245,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3765,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1204,(R (R Z5598 u32 32) u96 96),Z1204,Z1204⟩,⟨(R u109 Z2121 109),(R Z6636 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7589,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4378 u32 32) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5960,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z6843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,Z7746,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z959 u20 20),Z4875,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1759 u97 97),Z6214,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2528 49),(R Z7100 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z1134,(R (R Z5459 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1967,Z6474,Z1967,Z1967⟩,⟨Z2778,Z7324,Z2778,Z2778⟩⟩,⟨⟨Z402,Z3833,Z402,Z402⟩,⟨(R u93 Z1293 93),(R (R Z5661 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6682,Z2180,Z2180⟩,⟨Z2973,Z7635,Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4494,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z6004 u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6875,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3067,Z7805,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3393,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1021 84),(R (R Z5139 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1832,Z6278,Z1832,Z1832⟩,⟨Z2575,Z7120,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3639,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,(R (R Z5510 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u103 Z2019 103),Z6514,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),Z7489,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z483 u12 12),Z3878,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1351,(R (R Z5718 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u99 Z2232 99),Z6729,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2994,Z7662,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4543 u32 32) u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1499 93),Z6054,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6974,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3105,Z7840,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4806,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1568 29),Z6122,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),(R Z7017 u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z194,Z3463,Z194,Z194⟩,⟨(R u84 Z1041 84),Z5232,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1894 u39 39),Z6410,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2662,Z7203,Z2662,Z2662⟩⟩,⟨⟨Z359,Z3729,Z359,Z359⟩,⟨Z1186,Z5556,Z1186,Z1186⟩,⟨(R u103 Z2061 103),(R Z6602 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7544,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4147 u32 32) u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1401,(R (R Z5752 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z6822 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3032,(R Z7712 u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u56 Z3281 56) 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z921 84),(R (R Z4852 u32 32) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1729,Z6184,Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z7058,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z268,Z3528,Z268,Z268⟩,⟨Z1111,Z5424,Z1111,Z1111⟩,⟨Z1945,Z6451,Z1945,Z1945⟩,⟨Z2742,Z7267,Z2742,Z2742⟩⟩,⟨⟨Z386,Z3793,Z386,Z386⟩,⟨(R (R Z1222 u20 20) u32 32),(R (R Z5603 u32 32) u96 96),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2150,Z6654,Z2150,Z2150⟩,⟨Z2953,Z7606,Z2953,Z2953⟩⟩,⟨⟨Z564,Z4383,Z564,Z564⟩,⟨(R u76 Z1442 76),Z5974,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2320 109),(R Z6856 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3054,(R Z7752 u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z968 84),(R (R Z5091 u32 32) u96 96),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1763 u97 97),Z6244,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2532 49),Z7104,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3585,Z297,Z297⟩,⟨Z1138,Z5464,Z1138,Z1138⟩,⟨Z1972,Z6480,Z1972,Z1972⟩,⟨(R Z2782 u120 120),(R Z7336 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z429,Z3852,Z429,Z429⟩,⟨Z1310,Z5671,Z1310,Z1310⟩,⟨(R Z2185 u108 108),Z6694,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2979,Z7639,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4515 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z6012,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z6894 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3071 64),Z7813,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z154,Z3399,Z154,Z154⟩,⟨(R u84 Z1025 84),(R (R Z5145 u32 32) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,Z6354,Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z7131,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3665,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1164,Z5522,Z1164,Z1164⟩,⟨(R u103 Z2027 103),Z6528,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2835 u120 120),Z7504,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z496 76),Z3882,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1356,(R (R Z5723 u32 32) u96 96),Z1356,Z1356⟩,⟨Z2243,Z6752,Z2243,Z2243⟩,⟨Z2998,(R Z7667 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z724,(R (R Z4551 u32 32) u96 96),Z724,Z724⟩,⟨(R u29 Z1507 29),Z6064,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3258 u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4815 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),Z6128,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z7023,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),(R (R Z5259 u32 32) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6422 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2669 84),Z7219,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z366,Z3737,Z366,Z366⟩,⟨Z1193,Z5570,Z1193,Z1193⟩,⟨Z2069,Z6610,Z2069,Z2069⟩,⟨(R u56 Z2863 56),Z7552,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4211 u32 32) u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1407,Z5787,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6826,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,Z7721,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z4857 u32 32) u96 96),Z926,Z926⟩,⟨Z1736,Z6192,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z7064,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3538,Z281,Z281⟩,⟨Z1117,Z5434,Z1117,Z1117⟩,⟨Z1950,Z6462,Z1950,Z1950⟩,⟨(R u56 Z2749 56),(R Z7276 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨(R u84 Z1239 84),Z5614,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,⟨Z2962,Z7610,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4402,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1449 76),Z5984,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2324 109),(R Z6863 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3059 64),Z7761,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z5103,Z979,Z979⟩,⟨(R u99 Z1799 99),Z6254,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2552 113),Z7110,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3594,Z302,Z302⟩,⟨Z1142,Z5472,Z1142,Z1142⟩,⟨Z1976,Z6488,Z1976,Z1976⟩,⟨(R Z2786 u120 120),(R Z7346 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5706,Z1323,Z1323⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨Z2986,(R Z7645 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z688,(R (R Z4526 u32 32) u96 96),Z688,Z688⟩,⟨(R u93 Z1491 93),Z6020,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R Z6925 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3087,(R Z7821 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3422,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1029 84),Z5150,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1843 u35 35),Z6364,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3677,Z340,Z340⟩,⟨Z1169,(R (R Z5532 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2043,(R Z6543 u108 108),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7508,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u76 Z500 76),Z3991,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1362,(R (R Z5735 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2248,Z6767,Z2248,Z2248⟩,⟨Z3009,(R Z7671 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z748 u16 16),Z4698,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z6078,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6986,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35482 ok35482)
