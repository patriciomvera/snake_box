import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 1135023663994601556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 1062934733338279944) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 8560181040999756775438) (lf 16577781959) (lf 16577781959))) (node (node (lf 92918464454791) (lf 3342711) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771155) (lf 137998642053140) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 9076843028238220197958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480967) (lf 1134993975838007326) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 1153012774474874918) (lf 680011) (lf 680011)) (lf 69826975031351)) (node (node (lf 14563860629) (lf 17046683683) (lf 14563860629) (lf 14563860629)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474265) (lf 1130538760896692312) (lf 141302345474265) (lf 141302345474265)) (lf 3326211))) (node (node (node (lf 729663413244969092) (lf 3375445) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 747682759690207244) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1044917583902015510) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 117658348077086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856716849) (lf 8781713156148537688168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 954857684640227372) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9298167914032467279916) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 134150821412912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211)) (node (node (lf 253979) (lf 900806796556959774) (lf 253979) (lf 253979)) (node (lf 140750240579768) (lf 9298167931624653324364) (lf 140750240579768) (lf 140750240579768)) (node (lf 876579) (lf 1108015258624950299) (lf 876579) (lf 876579)) (lf 3195157))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 7181017131) (lf 6715425576528734748700) (lf 7181017131) (lf 7181017131)) (node (lf 16040845511) (lf 1071941932861472780) (lf 16040845511) (lf 16040845511)) (node (lf 62129722466349) (lf 1153011673150914596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835723) (lf 131952335257712) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 900815594260594734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122609976533143) (lf 137999715794980) (lf 122609976533143) (lf 122609976533143)) (lf 132507124990184)) (node (node (lf 14295474325) (lf 954863182198366262) (lf 14295474325) (lf 14295474325)) (node (lf 2056381) (lf 117659421818926) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 138001997496390) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186634616894)) (node (node (lf 86441664369572064459407374) (lf 918828891647868972) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 116561924391044) (lf 9298240000213807661152) (lf 116561924391044) (lf 116561924391044)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9298113862040845713436) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756680) (lf 1044920335231418382) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007368016167084) (lf 1062977062656868400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 1080949679992627228) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 14228455508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 1130504672680280102) (lf 123709622509781) (lf 123709622509781)) (lf 13724904574675183108148)) (node (node (lf 10671546515) (lf 1080980466318344259) (lf 10671546515) (lf 10671546515)) (node (lf 4094009373) (lf 123157382692916) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 127553751547984) (lf 17114603743) (lf 17114603743)) (lf 141304358904033)) (node (node (lf 10773132750418740527108) (lf 900819990696493110) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430036103) (lf 738675560167014408) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 9076842994153359736840) (lf 7986815079) (lf 7986815079)) (lf 3244337)))) (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 1080987065535823968) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1098963530357309448) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 8560262105793049591822) (lf 1908841) (lf 1908841))) (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 61026049810471) (lf 9297969747952281223198) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007239381) (lf 1130533258775068692) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040943791) (lf 1062977062656868432) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 109962438402120) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 7822320301741961707564) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 108862053597232) (lf 1810635) (lf 1810635)) (lf 135805995245751)) (node (node (lf 12416360585) (lf 774704907478728732) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 123158724870216) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 1071984265065775208) (lf 140752589668572) (lf 140752589668572)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 9297870667660967264284) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 828747552983023628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 9076861016248450646038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957888523) (lf 11275624592) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688749) (lf 9371954882630858309662) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 1062934734277804054) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722499121) (lf 9445831973799331790956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004465171) (lf 1144008871808360492) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622761) (lf 98967723868206) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 140747891277872) (lf 8389402717) (lf 8389402717)) (lf 114852675792889672658288700)) (node (node (lf 1269899) (lf 10604380190) (lf 1269899) (lf 1269899)) (node (lf 17181409464) (lf 117661971955796) (lf 17181409464) (lf 17181409464)) (node (lf 1990885) (lf 1153059509154873452) (lf 1990885) (lf 1990885)) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 8855247889082935050268) (lf 11745452171) (lf 11745452171)) (node (lf 130856783528134) (lf 1130538755796418572) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057873101) (lf 9076861023945032040484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293082253) (lf 139647641436195) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 11678318638) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 1130531060825522212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1990771)) (node (node (lf 117108525670533) (lf 918844280247222339) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 138550143057966) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 1130531063107223622) (lf 14832738461) (lf 14832738461)) (lf 140204310388959)) (node (node (lf 999903581552459918) (lf 11543904300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 891787498379329544) (lf 15906709733) (lf 15906709733)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 131951865233436) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 1099008059235991600) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 1144000075715338268) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857884217955877012) (lf 16107503728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 137999850012710) (lf 15101272279) (lf 15101272279)) (lf 139104664461493)) (node (node (lf 12282224791) (lf 1080981565829988419) (lf 12282224791) (lf 12282224791)) (node (lf 1548461) (lf 9372080995515052818484) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 130852286480464) (lf 14967038111) (lf 14967038111)) (lf 17249050849)) (node (node (lf 99517413531813) (lf 918844284810657864) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 85221278351368) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 9445795890026731372552) (lf 7449927751) (lf 7449927751)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1144046256412147824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906121) (lf 1153006725885853704) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 9076861015148939018260) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 112160789856286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832803989) (lf 1153059503249293332) (lf 14832803989) (lf 14832803989)) (node (lf 9372026984762366017710) (lf 1099008059235991632) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731948684) (lf 783720904101576748) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 118757658394672) (lf 1827019) (lf 1827019)) (lf 1144050111280365750)) (node (node (lf 101165137297544) (lf 1080949682140479516) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292335) (lf 138551887888456) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 1108013062084804712) (lf 876645) (lf 876645)) (lf 3260681))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 1080956280015552540) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980237) (lf 1130512367516958732) (lf 13758980237) (lf 13758980237)) (node (lf 16040960235) (lf 828752496758816804) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474035109892) (lf 98965710602275) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 167133284016172) (lf 139648580960286) (lf 167133284016172) (lf 167133284016172)) (node (lf 122610110881991) (lf 1153059503383511062) (lf 122610110881991) (lf 122610110881991)) (lf 70926083956785)) (node (node (lf 10182981059645083369476) (lf 963869282075697204) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499739) (lf 9297978763947629002798) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 138001057972280) (lf 6241820701) (lf 6241820701)) (lf 141304224719069)) (node (node (lf 103914386137229) (lf 95668787085358) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295867593) (lf 138552693194836) (lf 14295867593) (lf 14295867593)) (node (lf 1892515) (lf 1153059509289091182) (lf 1892515) (lf 1892515)) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 100066027552796) (lf 26941055131661) (lf 26941055131661)) (node (lf 130856783495310) (lf 747682759824424974) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823917) (lf 9076861025044543668262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479093893) (lf 774704902311346204) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 900819992307105846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1130534359360454692) (lf 1777753) (lf 1777753)) (lf 16443662515)) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 1400987) (lf 9297978767246163886132) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (lf 9445881521099197104318)) (node (node (lf 319523) (lf 918829991159496750) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 129752774959212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 9076689871766028861448) (lf 16443613413) (lf 16443613413)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 783718704742776862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771796639890) (lf 747682760227078164) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 110621361578709332567834670) (lf 9076861034940148318264) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 87420906365063) (lf 819741998096760862) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772698647) (lf 17047027838) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 1130531060959739942) (lf 14564368585) (lf 14564368585)) (lf 1135041812513849524)) (node (node (lf 14429905047) (lf 15033720928) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 112162400469046) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 138005219033168) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 99517413499013) (lf 13422952520) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 891797947497889800) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 972854491231944716) (lf 6912794663) (lf 6912794663)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 756691609286066204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 1130484879725854732) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 891795194960723990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 116558836432926) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254343) (lf 1130494776001740822) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 8707908156658962727000) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 900814494413422636) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 116559775957036) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 129752774836272) (lf 2056403) (lf 2056403)) (lf 9372058511608756486326)) (node (node (lf 118759605059720) (lf 92369581113374) (lf 118759605059720) (lf 118759605059720)) (node (lf 17114325167) (lf 9298113888429124780108) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 1071986464089030764) (lf 876647) (lf 876647)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962452104) (lf 7527046286976412385308) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1062970472097464460) (lf 1044920335097200652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 1062939679261327396) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 116557896908835) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 1008900885806055468) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 137999715532836) (lf 119311441649815) (lf 119311441649815)) (lf 132507192107241)) (node (node (lf 117108525670547) (lf 1135006070465912884) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564861) (lf 8855392014166615818286) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1062950677531951160) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 990895282651873420) (lf 123156577779808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369674957) (lf 9298239994716249522262) (lf 15369674957) (lf 15369674957)) (node (lf 1089999768121016482) (lf 8707493781512778776584) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 9298077833243826683932) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192781) (lf 1130512367651176462) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 129749620490288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046280383705464964) (lf 810733699330375708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 13423149128) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 1153011674963247140) (lf 53332287332425) (lf 53332287332425)) (lf 9224480056519836713138)) (node (node (lf 10256632915856606773254) (lf 13690830915) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548349) (lf 116560312827956) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1153030366660919366) (lf 6376054815) (lf 6376054815)) (lf 70927023841377)) (node (node (lf 1466531) (lf 1135002773273673774) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 1130481580922486792) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1107960283043332104) (lf 16443547813) (lf 16443547813)) (lf 3506477))) (node (node (node (lf 1188989884648439812) (lf 3228023) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 11275583518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200349672429731860) (lf 891797948303196180) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16175194347) (lf 1107994367903793222) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671497359) (lf 963857187447791646) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1130534359494672422) (lf 761931) (lf 761931)) (lf 2023543)) (node (node (lf 118208171532423) (lf 1135039055815114819) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 123157516910646) (lf 16980091037) (lf 16980091037)) (node (lf 8657838169) (lf 1062968269717995608) (lf 8657838169) (lf 8657838169)) (lf 3260675)) (node (node (lf 8412526040113556504708) (lf 13691387980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 972862740790706184) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 9076861010750892507148) (lf 15638257831) (lf 15638257831)) (lf 3473723))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 1144030863249358932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512009) (lf 1130533257969762312) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 972855590743834638) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060967) (lf 7896017198347805163550) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416787) (lf 1044920335634071572) (lf 16443416787) (lf 16443416787)) (node (lf 16175194287) (lf 9076861042636729712710) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 1144001175226966046) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 9371756731943835041836) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 1153059504457252902) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13798700558169410289718)) (node (node (lf 12416376969) (lf 17046683715) (lf 12416376969) (lf 12416376969)) (node (lf 4228243487) (lf 116561655005256) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1153059507812696152) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3416479))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 8264852999531353325596) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 1130494775330652172) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080992019110461640) (lf 1107967979624726550) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9298122870339612098590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103366625961301253300994070) (lf 85222218137622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 9076861061328427384936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 963864884029186092) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 131952938975276) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 138005084799024) (lf 1810525) (lf 1810525)) (lf 2056435)) (node (node (lf 1286299) (lf 954849992085504030) (lf 1286299) (lf 1286299)) (node (lf 140750240579768) (lf 131955086458956) (lf 140750240579768) (lf 140750240579768)) (node (lf 106994141370981130044981282) (lf 1108015261108060268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 1130534357749841932) (lf 14966907023) (lf 14966907023)) (node (lf 68726792233005) (lf 8707836070477622345764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 131951059927107) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 918829992770109486) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 972867689868099620) (lf 135804116066455) (lf 135804116066455)) (lf 140753663541484)) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 9298122879135705120814) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 972886381565771846) (lf 16980353237) (lf 16980353237)) (lf 115457138711704186097745982)) (node (node (lf 855771350710796430) (lf 954857688666898476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358017413252) (lf 138553498501216) (lf 125358017413252) (lf 125358017413252)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 8855401011470265925660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078755400) (lf 1130531059349127182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8855504637150434525356) (lf 1071984262045827120) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 10469269532) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 1080981569588297814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764553) (lf 891803996086911014) (lf 119311441764553) (lf 119311441764553)) (lf 139104664576213)) (node (node (lf 12282159251) (lf 14227767363) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 131953475846196) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 138004279394384) (lf 15101321375) (lf 15101321375)) (lf 17249067249)) (node (node (lf 10773348927599370608674) (lf 954863186225037366) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023044231) (lf 1130493675550572552) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 8781713103371979554824) (lf 7047274567) (lf 7047274567)) (lf 3260721)))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 15033565280) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638143177) (lf 1130537656016338952) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 9076861011850404134926) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449557) (lf 1071941933398343700) (lf 16443449557) (lf 16443449557)) (node (lf 17114718439) (lf 1071984262045827152) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724123619464) (lf 117659019165763) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 8855337969871575646252) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 138001997414448) (lf 2056413) (lf 2056413)) (lf 140204310323415)) (node (node (lf 14563844233) (lf 900805697045331996) (lf 14563844233) (lf 14563844233)) (node (lf 1564847) (lf 131954818023496) (lf 1564847) (lf 1564847)) (node (lf 140752589668568) (lf 1130534363923857512) (lf 140752589668568) (lf 140752589668568)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 9371657643955939688476) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153036) (lf 1130504670935449612) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992019110232232) (lf 747687703466000420) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143932939) (lf 94568939913260) (lf 42333143932939) (lf 42333143932939)) (node (lf 167129056133164) (lf 131951999451166) (lf 167129056133164) (lf 167129056133164)) (node (lf 119311441748167) (lf 1130533258909286422) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926084153425) (lf 9445840980998586548332) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46731190509587) (lf 819750800632234030) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515701) (lf 7379517380278345973806) (lf 1515701) (lf 1515701)) (node (lf 6510321693) (lf 140754333728816) (lf 6510321693) (lf 6510321693)) (lf 114852675792889672121417788)) (node (node (lf 1286173) (lf 1134993977180651550) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 98966515908636) (lf 15772016811) (lf 15772016811)) (node (lf 122059348295822) (lf 1153006726154289164) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057873069) (lf 91264834207782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479126669) (lf 139647641436227) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 819754099502661684) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7986913395)) (node (node (lf 7822230220957683957892) (lf 963880277192015939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 139649654702126) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 1062958374113345606) (lf 16980353181) (lf 16980353181)) (lf 9445881521099734106334)) (node (node (lf 8191210140077751713934) (lf 1135001673762045996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858498) (lf 9372081028500401651824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 7969885227341442498568) (lf 16443580645) (lf 16443580645)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 9298239962830412316700) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 1108015258624950320) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 92369916772382) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 1135039058768003184) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 972868789379727398) (lf 14564384969) (lf 14564384969)) (lf 139104664330421)) (node (node (lf 14429708439) (lf 14362001475) (lf 14429708439) (lf 14429708439)) (node (lf 1548445) (lf 8855337975369133785142) (lf 1548445) (lf 1548445)) (node (lf 2089183) (lf 138004682096720) (lf 2089183) (lf 2089183)) (lf 17248952545)) (node (node (lf 125905692598437) (lf 963880281084444744) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 137997836484616) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 738667310071709708) (lf 7449927719) (lf 7449927719)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 16912613500) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874296258696) (lf 1153059502443986952) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621353597059760200) (lf 9076897043945958047764) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490069641) (lf 3506557) (lf 13490069641) (lf 13490069641)) (node (lf 96218744414351) (lf 9298077834343338311710) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 738675561106538518) (lf 16443416725) (lf 16443416725)) (node (lf 1974385) (lf 1108015258624950352) (lf 1974385) (lf 1974385))) (node (node (lf 9731948680) (lf 810742501865848876) (lf 9731948680) (lf 9731948680)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 138003205521456) (lf 2056415) (lf 2056415)) (lf 1144050111280234678)) (node (node (lf 118757323341960) (lf 10470162460) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819292319) (lf 139651399532616) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 1130538761970434152) (lf 942181) (lf 942181)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 11275567132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906611405) (lf 85221547048972) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 891802891542118436) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 98965710725172) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 783720904437121068) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 747687708499165220) (lf 135804653084887) (lf 135804653084887)) (lf 111225898279995991999184976)) (node (node (lf 10537312403) (lf 1008905279020490804) (lf 10537312403) (lf 10537312403)) (node (lf 1007677) (lf 109962840309806) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1130522266074546232) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131196)) (node (node (lf 846763051944411276) (lf 98967321968692) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758963845) (lf 139652204838996) (lf 13758963845) (lf 13758963845)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 8855337961075482624028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770662473870) (lf 1130494775464869902) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091597) (lf 1044943972181000240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 783715955829489692) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 12215189558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1098968479434702884) (lf 53332287348821) (lf 53332287348821)) (lf 16577880275)) (node (node (lf 47832446984211) (lf 1144024264971190339) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056363) (lf 8265042163909842763828) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1130537660177088582) (lf 8523620447) (lf 8523620447)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 954858788178526254) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 698134917183275016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941733) (lf 972852292208951304) (lf 1941733) (lf 1941733)) (lf 3375405))) (node (node (node (lf 145136138895364) (lf 3195253) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062952877763674276) (lf 900812295054622750) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 972886377069412422) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96216999387271) (lf 900806791725080606) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 1144052855092527228) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 1062940781927301158) (lf 15101272265) (lf 15101272265)) (lf 1103514964915290292)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 116560447045686) (lf 16980091061) (lf 16980091061)) (node (lf 6510338137) (lf 140754333728848) (lf 6510338137) (lf 6510338137)) (lf 3195139)) (node (node (lf 8412526040113757855906) (lf 954875280852942924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 1130512367248523272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 891789697402585100) (lf 16040927463) (lf 16040927463)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 6346391615862070296604) (lf 101716168335525) (lf 101716168335525)) (node (lf 1925323) (lf 698140415009931276) (lf 1925323) (lf 1925323)) (node (lf 132506789404841) (lf 7969885235038023893014) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 9298113863140357341214) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 85222217875478) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084202601) (lf 9076843038133824847960) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10134659219) (lf 900814488306475052) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 117659287601196) (lf 171527639580724) (lf 171527639580724)) (node (lf 1728667) (lf 138004547862576) (lf 1728667) (lf 1728667)) (lf 1024123)) (node (node (lf 118759605043336) (lf 774706006990356510) (lf 118759605043336) (lf 118759605043336)) (node (lf 17114325151) (lf 117661435084876) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1130534364192292972) (lf 942183) (lf 942183)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 16040681671) (lf 1130531059214909452) (lf 16040681671) (lf 16040681671)) (node (lf 62129722712109) (lf 1071946878650286116) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112709673787531) (lf 117657408552995) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308936883) (lf 1080958479844114476) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 891802896575283236) (lf 135804116164807) (lf 135804116164807)) (lf 141303419363565)) (node (node (lf 117110136283283) (lf 1144013269854871604) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 116559910174766) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 131952670802032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295867525) (lf 9372026971011221946454) (lf 14295867525) (lf 14295867525)) (node (lf 1876069) (lf 8707502788712033533960) (lf 1876069) (lf 1876069)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 7896161312436369653788) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 85221681266702) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 130849266335792) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980976582794) (lf 900805692213452828) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025317) (lf 13691584588) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937160) (lf 1153059504323035172) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2007157)) (node (node (lf 10256777031044682629126) (lf 1135019264605519939) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 9298113875234985246772) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1153059506604736582) (lf 8523603999) (lf 8523603999)) (lf 70927023743073)) (node (node (lf 1351717) (lf 900818891184865332) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 698139315229851656) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 8560262102494514708488) (lf 1876133) (lf 1876133)) (lf 3457327))) (node (node (node (lf 145140366778374) (lf 3252619) (lf 145140366778374) (lf 145140366778374)) (node (lf 1062952877763625100) (lf 1134999475678314526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 1130512368053829652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 8560262136579375169606) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 1008893184392585246) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 95669054717996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761883) (lf 1098969578946330662) (lf 761883) (lf 761883)) (lf 69826975260727)) (node (node (lf 7896026205551422750854) (lf 1144046255204073539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 1130533263338471512) (lf 8657838161) (lf 8657838161)) (lf 3285391)) (node (node (lf 1368103) (lf 1135019265948090444) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1130522262853320712) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 738668409583337486) (lf 16577847527) (lf 16577847527)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1080981567977685078) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 1071941932593037320) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1044913185855504398) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 61026184060943) (lf 8855247890182446678046) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916693) (lf 1130531059751780372) (lf 14295916693) (lf 14295916693)) (node (lf 17114718443) (lf 1044953867785797712) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 94569275613228) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 101165472088112) (lf 1827037) (lf 1827037)) (lf 140204310421719)) (node (node (lf 14563860617) (lf 1144052852273938499) (lf 14563860617) (lf 14563860617)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 1062977065811017832) (lf 123709958095064) (lf 123709958095064)) (lf 3449251))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 85221546786828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992019110461608) (lf 8560262110191096102934) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 85771571191836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9371909846634584522782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 1044920335768289302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 9076870070726705397868) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 138550008840236) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 135250333057072) (lf 6510321749) (lf 6510321749)) (lf 2056427)) (node (node (lf 1302683) (lf 1008893187614048286) (lf 1302683) (lf 1302683)) (node (lf 17181425852) (lf 138552156323916) (lf 17181425852) (lf 17181425852)) (node (lf 1892581) (lf 1108015258960576620) (lf 1892581) (lf 1892581)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 7822230220953321111580) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 1098963530625744908) (lf 16040648847) (lf 16040648847)) (node (lf 110016824881924623630630956) (lf 8707908128071660404772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95117487743109) (lf 1335440) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 963865989043896366) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1130522264732368932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753663541480)) (node (node (lf 14295408773) (lf 1135007169977540662) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 123156980039726) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1130522267014070342) (lf 14832803997) (lf 14832803997)) (lf 115457101795695841518534718)) (node (node (lf 999886538786652302) (lf 1008900884195442732) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125358554284164) (lf 139653010145376) (lf 125358554284164) (lf 125358554284164)) (node (lf 7315693605) (lf 8707610875103090622472) (lf 7315693605) (lf 7315693605)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 1062934733740933134) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 1108013059601662000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961448981879698046982) (lf 10469531676) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 14362673238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 1130512369261789222) (lf 14564384981) (lf 14564384981)) (lf 139104664576181)) (node (node (lf 14429642899) (lf 1135023662652096579) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 138550545711156) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 129752774836304) (lf 1827031) (lf 1827031)) (lf 17249067233)) (node (node (lf 10773348923200854310916) (lf 12214992950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575462789254) (lf 747682759421771784) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274535) (lf 9003074032256896827400) (lf 7047274535) (lf 7047274535)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 16107307120) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270217) (lf 1107970729612066824) (lf 14564270217) (lf 14564270217)) (node (lf 13282160193960349040712) (lf 738671708118220820) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564368533) (lf 1130534358286712852) (lf 14564368533) (lf 14564368533)) (node (lf 16040911023) (lf 1108013059601662032) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 123156577935456) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 109962706092076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 10402529328) (lf 1810587) (lf 1810587)) (lf 140204310192311)) (node (node (lf 14564139157) (lf 918820095554846748) (lf 14564139157) (lf 14564139157)) (node (lf 1564831) (lf 9298239987019668127816) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 1099005862830047336) (lf 140752589652184) (lf 140752589652184)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 774711505353801756) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504204) (lf 891789696731144204) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1080992018976014504) (lf 90165322580004) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217805837) (lf 94567664214060) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862660497452) (lf 9298239963929923944478) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804250415315) (lf 1071941933532561430) (lf 135804250415315) (lf 135804250415315)) (lf 70926084153393)) (node (node (lf 46732801187861) (lf 900815593925050414) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 8855256906177794457646) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (lf 114852565098911132447113276)) (node (node (lf 1946329101) (lf 1144001176435408926) (lf 1946329101) (lf 1946329101)) (node (lf 614467) (lf 131955623329876) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1108016360619688046) (lf 1925351) (lf 1925351)) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130855441318030) (lf 1130485979371716622) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127639757) (lf 8560181054193896308774) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552868493) (lf 711654507528044572) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 900818892795478068) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 1130533259848810532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577896691)) (node (node (lf 1237015) (lf 1080973869248479299) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 9372080992216517935150) (lf 1466523) (lf 1466523)) (node (lf 9298167940976408625308) (lf 1130533262130511942) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099734106302)) (node (node (lf 6509813789) (lf 1144008873016803372) (lf 6509813789) (lf 6509813789)) (node (lf 12027664485213765386246) (lf 139654889193596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 1108016358136594480) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 774706001822973982) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 1144046258022760560) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1130522264866586662) (lf 123709622493385) (lf 123709622493385)) (lf 1135041812513980628)) (node (node (lf 12282159239) (lf 1135024762163740739) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 109963377180726) (lf 2072765) (lf 2072765)) (node (lf 1826975) (lf 138005084799056) (lf 1826975) (lf 1826975)) (lf 1157564759124345056)) (node (node (lf 99517145063557) (lf 1008916277358231624) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 7969732107153134878732) (lf 7986798663) (lf 7986798663)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 17046831230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 698136016963354636) (lf 1679563) (lf 1679563)) (node (lf 1621357445551800392) (lf 738672807629848598) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384971431) (lf 7896161313535881281566) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 1108016358136594512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731932296) (lf 810742495423397932) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 127553751547952) (lf 1826971) (lf 1826971)) (lf 1112522164304265398)) (node (node (lf 118759605059732) (lf 1134992877669023772) (lf 118759605059732) (lf 118759605059732)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 1153049058358591592) (lf 827459) (lf 827459)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 1134999475544096796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738445) (lf 137998105182220) (lf 14832738445) (lf 14832738445)) (node (lf 16040943787) (lf 972867685371740196) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121271134789636) (lf 109960827043907) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 900814494748966956) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1130494776941264932) (lf 122610110881943) (lf 122610110881943)) (lf 111225898279995991998988336)) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 9371846805035894243374) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 1044936279022436408) (lf 6241755165) (lf 6241755165)) (lf 9445872513900345000124)) (node (node (lf 990878240020267148) (lf 109962438246472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295834757) (lf 123159664394326) (lf 14295834757) (lf 14295834757)) (node (lf 1925283) (lf 1153059509691744372) (lf 1925283) (lf 1925283)) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 85221681004558) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 118753162035248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6346382602072256233604) (lf 783712101566103580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 1008916278968844360) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 1107975678689460260) (lf 48934106603593) (lf 48934106603593)) (lf 16577880243)) (node (node (lf 30238650327047) (lf 954875276826345539) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 109963242962996) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1107994370387132486) (lf 6510338079) (lf 6510338079)) (lf 2105473)) (node (node (lf 1368227) (lf 1080959577745129518) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 1130480481410842632) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1044909887320621064) (lf 15906676901) (lf 15906676901)) (lf 3391789))) (node (node (node (lf 1188989884648439812) (lf 3277173) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 918826693564137502) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 85222083657748) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503584177088541573166) (lf 1044943972181082182) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9731956871) (lf 918821190502998046) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 6641611587432091074604) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905638600) (lf 1130533259983028262) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9298262528114529304756)) (node (node (lf 118208171532435) (lf 1135030259721961539) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 8855401025763917086774) (lf 12684992669) (lf 12684992669)) (node (lf 70925010280529) (lf 1044953871208480856) (lf 70925010280529) (lf 70925010280529)) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 1008918476381487180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 85221278613512) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 1062926485121794060) (lf 16577798375) (lf 16577798375)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 6641539521041959993372) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 738675560435449868) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 8560181045397803286550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 9371900839435329765406) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 137998776008726) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913489) (lf 9076861052532334362712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 12013707411) (lf 12013707411)) (node (lf 20938432566) (lf 8855446056262632734764) (lf 20938432566) (lf 20938432566)) (node (lf 2056395) (lf 130852286480432) (lf 2056395) (lf 2056395)) (lf 1040507)) (node (node (lf 1269787) (lf 783713206245113886) (lf 1269787) (lf 1269787)) (node (lf 17248526521) (lf 8855446073854818779212) (lf 17248526521) (lf 17248526521)) (node (lf 843843) (lf 1099008061853302892) (lf 843843) (lf 843843)) (lf 3244303))) (node (node (node (lf 1155205) (lf 3440987) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 8855220867485170778140) (lf 3154485291) (lf 3154485291)) (node (lf 13624729743) (lf 1062934733606715404) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930637) (lf 1098968476817162276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049483) (lf 117657408553027) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 11544100908) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1130512369127571492) (lf 118211661586583) (lf 118211661586583)) (lf 141303419363561)) (node (node (lf 10537312389) (lf 900819985864613942) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 9298113871936450363438) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130534360702631992) (lf 16980386013) (lf 16980386013)) (lf 70927023792239)) (node (node (lf 1302559) (lf 1376400) (lf 1302559) (lf 1302559)) (node (lf 15369674885) (lf 138552827412566) (lf 15369674885) (lf 15369674885)) (node (lf 7315726437) (lf 8707529810309797806088) (lf 7315726437) (lf 7315726437)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 8855392004271011168284) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791060552) (lf 137998239399950) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127393965) (lf 135247849717808) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980775231620) (lf 918820090991370268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025301) (lf 1144026466813460556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549291054346977352) (lf 91269867372582) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 68727329415221)) (node (node (lf 10256777044238822162438) (lf 1144026463994478659) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 118757658394704) (lf 15101321431) (lf 15101321431)) (lf 70926889525345)) (node (node (lf 29140078338053) (lf 954862086713409588) (lf 29140078338053) (lf 29140078338053)) (node (lf 118210990497927) (lf 698140414741495816) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 8707836055084459556872) (lf 1892455) (lf 1892455)) (lf 3178801))) (node (node (node (lf 145140366778372) (lf 3277175) (lf 145140366778372) (lf 145140366778372)) (node (lf 1433647) (lf 8855211861385427648542) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 81369229385748) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192058031) (lf 8707836089169320017990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671480971) (lf 1080950779504255006) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 7527082324569524437036) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 1130537658029604902) (lf 778323) (lf 778323)) (lf 65428660084791)) (node (node (lf 10134659209) (lf 16912449571) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (node (lf 106390194929471084095537232) (lf 1071975468972752984) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293443)) (node (node (lf 10846928735012479320070) (lf 1080980468466057300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101460473106039095304) (lf 1044920334828765192) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 891790796914212878) (lf 16040911047) (lf 16040911047)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 14362476630) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 1130534357481406472) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 1107963581578215438) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 25841409253391) (lf 98966650126366) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832836821) (lf 1062934734143586324) (lf 14832836821) (lf 14832836821)) (node (lf 140203773485231) (lf 1062968266563715152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6420178585566483398790) (lf 95668787241006) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 138001057775664) (lf 1810643) (lf 1810643)) (lf 140204310421687)) (node (node (lf 14564139159) (lf 711654512695427100) (lf 14564139159) (lf 14564139159)) (node (lf 8523341855) (lf 8855446071655795523656) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942040) (lf 1130533264412213352) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124497688531386380) (lf 137998104920076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8855486620552901755048) (lf 9076843001849941131286) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 86871082819614) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 123155906297886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511405016791359471638) (lf 1130531059885998102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 70926084186161) (lf 9076897092324469669996) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 139649520484396) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 138005219033136) (lf 6510321741) (lf 6510321741)) (lf 2072701)) (node (node (lf 1269907) (lf 1080950781652107294) (lf 1269907) (lf 1269907)) (node (lf 17181425848) (lf 139651667968076) (lf 17181425848) (lf 17181425848)) (node (lf 1925349) (lf 1130538762238869612) (lf 1925349) (lf 1925349)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 16040845455) (lf 1107970729880502284) (lf 16040845455) (lf 16040845455)) (node (lf 110016382146554406048989228) (lf 9076843009546522525732) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 1179715) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 1080959579355742254) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1044925283906158628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753663525096)) (node (node (lf 14295670933) (lf 1144014369366499382) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 131953073193006) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1044943975603830854) (lf 16980353229) (lf 16980353229)) (lf 141304358953199)) (node (node (lf 999903581552459926) (lf 1080958478233501740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125358554316932) (lf 138554572243056) (lf 125358554316932) (lf 125358554316932)) (node (lf 7852564517) (lf 1044909887320358920) (lf 7852564517) (lf 7852564517)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 123155772080156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 1130533258372415502) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 1071986461069115440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215997189164187654) (lf 1134992876326379548) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002839869819446395028) (lf 15033761888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 91269867634726) (lf 123709622509769) (lf 123709622509769)) (lf 139104664461525)) (node (node (lf 10671546503) (lf 1144030862041055299) (lf 10671546503) (lf 10671546503)) (node (lf 1548469) (lf 139650057355316) (lf 1548469) (lf 1548469)) (node (lf 17114587351) (lf 138004547862608) (lf 17114587351) (lf 17114587351)) (lf 17249050865)) (node (node (lf 10773348927598900822020) (lf 1135007171320184886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 9076861008551869251592) (lf 7986864231) (lf 7986864231)) (lf 3424565)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135039057157390448) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012041) (lf 1130538755527983112) (lf 15638012041) (lf 15638012041)) (node (lf 1621357445551800420) (lf 1062930883168305172) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169894) (lf 109961766567966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482325) (lf 1130538756333289492) (lf 16443482325) (lf 16443482325)) (node (lf 17114718383) (lf 1071986461069115472) (lf 17114718383) (lf 17114718383))) (node (node (lf 79724123619464) (lf 1376419) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 9371846803936382615596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 16844980272) (lf 1827027) (lf 1827027)) (lf 1144050111280365782)) (node (node (lf 14564139145) (lf 954848892573876252) (lf 14564139145) (lf 14564139145)) (node (lf 2089151) (lf 9372026963314640552008) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 900812294920405020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480331) (lf 891797947766325260) (lf 15906480331) (lf 15906480331)) (node (lf 7449976939) (lf 972867685371478052) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 95668451541038) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167133284016174) (lf 138549069316126) (lf 167133284016174) (lf 167133284016174)) (node (lf 119311441748119) (lf 1130534358420930582) (lf 119311441748119) (lf 119311441748119)) (lf 62129454063665)) (node (node (lf 10182981046450943836164) (lf 11677491246) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515689) (lf 100067235512366) (lf 1515689) (lf 1515689)) (node (lf 8389369941) (lf 101165472284728) (lf 8389369941) (lf 8389369941)) (lf 141304224719085)) (node (node (lf 85837127663780156267462668) (lf 94569275457580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 9298239993616737894484) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130538762373087342) (lf 1990887) (lf 1990887)) (lf 3375389))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 9371756723147742019612) (lf 1417261) (lf 1417261)) (node (lf 130856783528078) (lf 738675560569667598) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823949) (lf 1107976775717748774) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95118293049477) (lf 92369916755996) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 12080971828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 1071946881670430756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443662547)) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 100067638165556) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1071965573368102982) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230)) (node (node (lf 303139) (lf 900815592649981998) (lf 303139) (lf 303139)) (node (lf 12027736542807803314182) (lf 10402881584) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 8707754990291166740488) (lf 15638241445) (lf 15638241445)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 139648446742556) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 1107986671322398776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731956875) (lf 810734798842003486) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 16912810108) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272277) (lf 1044926383417786406) (lf 15101272277) (lf 15101272277)) (lf 1135041812513980596)) (node (node (lf 14429642887) (lf 1144031961552699459) (lf 14429642887) (lf 14429642887)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 135250333057104) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 125905424130181) (lf 1080973871396290632) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 1130504670667014152) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 76971183046668) (lf 7986798631) (lf 7986798631)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1144052853481914492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 698139315498287116) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551784008) (lf 1107967979624464406) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13490266249) (lf 3359103) (lf 13490266249) (lf 13490266249)) (node (lf 131403384971407) (lf 8855392005370522796062) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 747682760361295894) (lf 1761367) (lf 1761367)) (node (lf 62129856946257) (lf 1108019656671526992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 819749694678155308) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 112161729380396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 138004279394352) (lf 1728715) (lf 1728715)) (lf 1144050110474928310)) (node (node (lf 972878684649324680) (lf 1144000076923781148) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819226783) (lf 116561923440716) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 1153059508886437992) (lf 827427) (lf 827427)) (lf 3195149))) (node (node (node (lf 1122437) (lf 3342681) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 7379472334386467536924) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906480269) (lf 972862741059141644) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234301610) (lf 1044925280483409956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 112159850332227) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282405043) (lf 918828893258481708) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 90170355744804) (lf 135804250415303) (lf 135804250415303)) (lf 111225898279994892218925104)) (node (node (lf 14295408787) (lf 12080144436) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 112161863598126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 1130531062167699512) (lf 8389369885) (lf 8389369885)) (lf 9445872513899808129212)) (node (node (lf 990895282651873428) (lf 117659019640918) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15369576581) (lf 131955757547606) (lf 15369576581) (lf 15369576581)) (node (lf 1990819) (lf 1153059509825962102) (lf 1990819) (lf 1990819)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 137998239137806) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 127550328799280) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 1080973873006903368) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 1130538757407031332) (lf 53332287348809) (lf 53332287348809)) (lf 16309182643)) (node (node (lf 47832447049751) (lf 963882476215304259) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 112162266251316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130538759688732742) (lf 8523604055) (lf 8523604055)) (lf 70927023841393)) (node (node (lf 1400995) (lf 11678122030) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 698136016694919176) (lf 15503794375) (lf 15503794375)) (node (lf 2007269) (lf 1062924286098538504) (lf 2007269) (lf 2007269)) (lf 3457325))) (node (node (node (lf 1188989884648439812) (lf 3162487) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674252) (lf 1080956280149770270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262711230546) (lf 137998641790996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13503584177088541540398) (lf 1062958370958999622) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 96217938927759) (lf 954849988058832926) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1071947981182058534) (lf 778333) (lf 778333)) (lf 1135041811574325428)) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 117659958689846) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 1130531064315183192) (lf 6510288977) (lf 6510288977)) (lf 3227907)) (node (node (lf 8412526037914533249156) (lf 1080976070419546188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 137997836746760) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 8707836057283482812428) (lf 15638257863) (lf 15638257863)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 7822131141761518780444) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 972859988790345750) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 8855401012569777553438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 891797948437413910) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913457) (lf 9445831962804215513176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 20938432564) (lf 123156845821996) (lf 20938432564) (lf 20938432564)) (node (lf 1663131) (lf 138004682096688) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 237595) (lf 819742003264143390) (lf 237595) (lf 237595)) (node (lf 12752224440) (lf 123158993305676) (lf 12752224440) (lf 12752224440)) (node (lf 942187) (lf 1130537662727225452) (lf 942187) (lf 942187)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 3020251147) (lf 95667980976156) (lf 3020251147) (lf 3020251147)) (node (lf 16040681615) (lf 1130533258238197772) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930605) (lf 1107975676206120996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 131951059927075) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 819750800967778350) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 90170356006948) (lf 135804653068487) (lf 135804653068487)) (lf 141303419347177)) (node (node (lf 12147990677) (lf 918834384642531382) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 8855401021365870575662) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 108862053679174) (lf 15101304989) (lf 15101304989)) (lf 115457138711704186634747966)) (node (node (lf 2080563215) (lf 810742500590780460) (lf 2080563215) (lf 2080563215)) (node (lf 125358554317000) (lf 131956428636256) (lf 125358554317000) (lf 125358554317000)) (node (lf 7852597349) (lf 738665111048454152) (lf 7852597349) (lf 7852597349)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 116558702215196) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052884082760) (lf 1130522263255973902) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007368016167116) (lf 1062968266563715120) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7527046286980976582788) (lf 963856087936163868) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702322458773) (lf 1080980470076670036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054346960968) (lf 137999849750566) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 68727329169461)) (node (node (lf 10256777044239291965446) (lf 1008922871206674499) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 9298122882434240004148) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 138003205521488) (lf 1843423) (lf 1843423)) (lf 17249067261)) (node (node (lf 55528894341157) (lf 12080775220) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 1130485978969063432) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167)) (lf 3211569))) (node (node (node (lf 9731907719) (lf 3309943) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060971) (lf 94568603549726) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564368595) (lf 85222083919892) (lf 14564368595) (lf 14564368595)) (node (lf 17114734831) (lf 8707908146763358076998) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 10603749406) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 8264952087519248678956) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 1107976778201088038) (lf 778315) (lf 778315)) (lf 69826975162423)) (node (node (lf 12416376981) (lf 16912449603) (lf 12416376981) (lf 12416376981)) (node (lf 4228309023) (lf 138550679928886) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 1130534362850115672) (lf 141302345490649) (lf 141302345490649)) (lf 3318163)) (node (node (lf 10847144912193109418018) (lf 14228258900) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14564270279) (lf 1130531058946473992) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 7969885230639977381902) (lf 16040911015) (lf 16040911015)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p31710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c3819025892e127c24e8e331c6a01b4811c60507fe0f92810c2f72019407e01480251bd5056e1d583d102b640761758808a03717b424f83d0a0333fcc026885b00f2405e4218792862b180403083e486270c4c1a18314a02b013c0df815aa027172c3145011809e02740074f55839e3d52807c0610bfa12c41f242bb8dda0aec332500d83a24002805c38f1d6940260e882f304063e2c30a50078f96401643d879ca00712e41f250018bca01541014fff82ba3ff63e682eb90ce1ea2173c2eb06760b9a7fdc56507aa13127fcc5390aba1612778c06d1de13fde0a0854509293bf62af85888e9715ac33f874a8def0e6477e46f1882a112a334c6df14bd13b629c84ed0b09199637b85a90de1169e33485a70cc93fd644887d790e21f5a7f9c5e30c253fc62ed81f89fdf12142904fed813e03527f5c5d70ddd3fa607e80209fcf027c7e580d89fcb19ac2244fe387260e5c10c4fe187220c327efc5b700413f762d285a70d2107262b681c89d8f0a4438e8ec69f9f1ffc42e47d59f9e1f527edc0591fb3184c7ebc77110a507960e7802d04c207927eac09f020d3f4e2b285209cb7027c06c47178d9a1bca389c7130b5e1c5a72bce591cb61a5472b4fd1856a3dae19b8f6b11113f3e446889a9dbb069476e85209f9b180c10c4fcb8a763d627e4c38b1e093f1e28285090891228e29c853b078d071e2b681c68b1b1634282858a8ffb228c19b88010ff90be617c87eb913a220c3f54fc58bf61d1c3884fc38bae0f1c2a284931d613bfe1cb8efe9f831c44387830b098d06e60d181b89f7f0ca437b4fbd813e035a7ddc1a90346035a402c80510e7221c4394fb983ae09140104fb79f4a3e0e7c1807a9f6b01347c34fb385e6080a7d8c38b073d3ebe07a81129f5b01340148f869f571e2c3b8c77110063e927d4c01d0b713e9e2f88fa587560f3a7d1c04109293e8628a844a9f3f0eac02c83d090eb219c43a4e4d83aa17fc2dc4dc39c9a373402c8dc29c9b012c0268e4c8eff1f3c3bf880b07a53e760e882f700e63e6e1018f999d921e2a7cbc121095e11c27cac40f0c453e4e03b87bf8f7e221c3c64f9190ae1f8643d87e09f1f18447c6c2011f173b24429481f9086207a7c4c8850fb9206e7b4881a9f0f0eac1e78f8580ee3e0e40188850f153e061fc83eb17e53dfe121829e9efb016c2254f7b88ee3de64478825910620927bbc40d1eeb00dc1e24f738b721c8c36985209ee3102c3114f6f80820f127b6c5f30c493dae44c87f49ed322144014f67839e07927b2c05b1ec701842254f61837e26627afc0651eb53d762f986229eb701b42254f578e463d5a7acc55f0b093d5e36785209eab0b1c2e0802f03cd3d4e18d87c7110a1fb27a8c6eb0e69037e2b7839b0ea1036e06d801301bd3b361c98ecc9e9f1b9c37185b89e9b0d8c321872a9e9306940e347378e420e3c2b087650e9e17ec1b6853d0e6e13e63188f42885b15847a44427884e13e42164f4b8a4a13642be4f498e421d947a3c38f0ea13d162a387369e871c7c39a87370d9a17442dc43a983a600d42ec82db044e07da1d3c3a906720e9a7a0c04107811dd600787750ee53cfe75c88449e7b0e643a94f3b8b9a0efa79cc5cf043e189a79bc1d50602088c10b4f358d3e177c30a4f338b820792798c17107c93cbe18884c9056e119c0a54f2d896e0f9234dc5df0d3618523bdc7ed0fe21dc43bd887710b23cae38185930c253ca62a084389e4f0adc18747ef9e261fba3a9c7210ea53c9643387f09e47074c02180209e43119c2904f1f88e6136a78ec5d308660efa78dc5d308660f1a78cc5410a4120ce005800110653c5e44387a090c722144314c6998d631a42904f158bb6010c1e14833826220cc26d4f13910e1efa788c6cd0e293c3e0d480a48f6f219c41a414982921eda786c603042d3c2e0ea82189e130dd40db41499132211209cc14902720082783c137028a0082782c243054906de2a281b69e071a3c2274f01865e3baa77fc56d034a04140e44eef83463bba77ec7210ad61a3c3a84efb83aa181410c4ef986d60e923ccc87b0f313bde1b683a49deb0cbc5784ee383463b8a3d1c8670f45218643d8860906720cc3d04ef38e3e1cda778c605042d20a644c8828905f1ec4423482d909620ba3c2c7851059222e0d1888a9ddf1524771c36b0371225e1b48ee29067221c41940d38a92034a445c54b06f206e2435c6310cc11ad643586b490df1f9c441888e90db090c150462d8bea188a315c62b0b4a18b23c1c5fb0e211ade445863f0f0621b435b486b912e226443547878f0e21ba76cc3611db13bb675c88889dd70da41cf4ee9865e0e7a75ac32b1d693b9e06881b89dcb075c0ec83569dc7090c13b4ee1867a0a82768c71b1da11ec644687b09dbf07a41b782709dbb04840e344a588ca129276dc63f04c93b6629b863f0e553b5e15b824306de0d5a76ac371027e3ac2769c32703313b4629b87289d9f051c0cd4ecd834a05a40e34ecb8bae0f12764c8850f8d21363b8884d0b453b1e3a1889f0fb721c43ed4ec582360082761c1a503913b0623384949d7f22344454ebd91321eda75dc8a10f77212c3dd4eb99132225a75bc3291d6b0d9c1cf40d38346034c1ba81b88f131e243d94eb3939202b44fc41b7834605040db4eb1834606da757c09703353ab631b83510a41) (ReplayFast.packedGroup 6 0xe2c1ab45a180f6000403e458b8bee17242c58e2b009601ec3ca87930ffe210c43487cf0802188c34986b91c7638b42f585a1050619ca2c5c5f703aa162c82ace3104461d2e18182168b17162c02490548b17162c2fb85c900f61e4c42187e50e963bec13e8e2d211e3cde20086228e970c64038830b1e6e38522c5c5f7080a0f9425b8e3f0b92330431186b90d7e1d2c71d8e410e7a2e4a0e4ce370b1638ac71985f1009a0eac0e48e312106009c8378e0d1c6a41a47c1cf8307a141a624d9086839338cc2f8804d07563e6c70a90830046009c80f906f1c1a418c08d85f500f61e543c987ff108620343e783d120ce1a9c24b85b705da1c4c0bd80210736027c0e4458b9c6e17e40ea863b0b9233042c58e310446085c312830305fe1ae435f8e3f0e9b1d3471d8e410e7a2bc22c5ce370bf20754719804d0c761724038908d1c6a01ec3ca87930ffe210c40687e520d2085c10c858b04fa38b4848d08f0c4541a682b8e3f075641a2846ce370bf2075431d8e33009a172483780770f26210c3f2908d05da086413e8e2d211e3dc276fd03b0e5e090c76f8664a11f1a4c157508d9c660134837807721171e4c844c8430fe60c72841c5f11f693cc6366872f0dd925f638a830b1c2918ee71b8e390c7625f471a8f311c56012c03d879310861f3c3ca87ff10d220dc84182ed0802012c0e885f707ca38b48448e3f0bde080483fd07f050638ea844c4970bee173426d862308e642141e2871100821b3470684751c79421e0bf8e14a10b1a4c39d867f1c7618bc1418674a107012c0e8879310861f3c840c20303fa17ac71d907f888a37ec1408e2ca0ab415483ec4c31c293cc62fb81d51e6238c41118325042d3dbe23a8f6f1c193cc67988efb00e241ee200907993e241de07d8112a0ab17dc20083e49e6317dc82a8e1508023cc2839c445022541b60d8814aa0ab25f418c80711e6f05340cc47318e621bb24bec5f7080a0f9425c84b71c2a38fc024807b0f2a1e4c3c587ff1086221444087cf0fe61e9c4be8e2b130307442f782f7040525f62fb840507ca12dc71f84b91c2a07544be82ed05ea3bc41118e3092fb10144be8e3104462b624bec5f7080a0f9425c8e15009212dc71f84970636057c0ae82c302323834246897d0e06179c71d8445037e37ea4bec6c90d9638f42e586f28c7738e471b8e330c76415237ec04120d91a9e0e885f1040519c62fc8f368c77013483780770f2a1ffc40683ab20e638ac3388e3f2036385431d85f91e6e38c4026906f00ee1e4c42187f320e918ee8398e2b0bf2013483780770f2a1ffc40683ab0ce238fc80d8e151e6e38c40ea821904fa38b4026906f00ee1e4c42187e50d4e39043ca87ff101a0eac2f683d10fe61e34443884f063a0abc15587010dfa18ec31f85a312fa1d7c4c04671809a41bc03b879310861fcc3ca87ff10d21f948398e2b101a19c41818e3120eb0bb418e46718bf207541d5821904fa38b43538e410ce217a471d87470e26125c1e6467187560f4424b87130e761d1c71d862f0d3219c2353c6a7055d41ce0269071a0be41be01180271c1a12342e6906d88160f127cdc1d105e23e6c03d505fa0be01da835c281040141a618590591c29419e1d581d10be2080c1e882ed092e1c5282ace391c6641547159065809a4182831ce331c6a013471f8f8320ad418603d905f8f2a41763ff880d1f4d41562fc81d51c6a38cc026807100f61e543c987ff108620343f290571c7e417470a830b043209f47169055055e044c34c829d1c7541767198e3520b70eac82cc49b0799415e1d585ed09320f4282ac5f903aa0c2c10b82190b1627c2829c39b0ade3d22828c85b0c25413e17882cb1ea64032816c011205941363c58078a07340e43e8504b82323832824c8430f9d411e0c781891c6a383424d811902b5410640590410c193f167e290458b661a4225ac5bd0c25072665f81c8895f12d42578520a08740fc30950419086216a81fcf6910a516862d08599207b0a0c100503b8e5e19842d986ec8b17081c2098dbf07ce10042058e33009a162c71d85e91f6d40e63ff880d1f493dd616581308b1736fc026829d00f61e543ff880d1b7e01341d58113079a38d424b84991c7e1c4c3a387490b1639042bc8a0a899b05c46df8cc1197e12f426084cd1c6e0fec1ea8b6c8a1f100c7ba44cd96e6100479d8b6d082a1364290853b16f1132e265850f09993cbe18c8f2f00820642797ce151c7e0bd424b8f2f09ca0f142eb85cd1c7a38dc36585e10e0621dc818c8850fda0c72797c565063236fc71a84c908ce0f142e68e3707f608e456c40a59c7e01b430281d5197e100c01b83e50aca40c40c5817d0312132470a8e310a2e11bc23382f500420f0407f8249014a02fc6fd81c5089e06fc14d8f2f151540c6036860508060f9471e81d51c1a40c40c181711c620b9c77882cb206f02444ef50318aca125c01b8e3f197e38548198e31206238dc2e683c509ca40d623384c8a067159401b81d5031e088426480990a2e11bc23380fb00420f0412480bb014940c62f086cb05960bd43818877110a1fb418d502f8d9a175c2dc501da03640740ae50278bae122c7bb502590ee409c71e902507ce0fec71a902d89163b2a812c8770f4e178481287030b26184c42d88430f2640ae024902982ba001403c50278bc2)) (q (ReplayFast.packedGroup 6 0x4324458d0310f8d1fd60df80e88f4338ac7188e2d00b201d41f38e3700e208bc31585cd0d2618a42f985f51c7638fc14190ad05751bf60588e350fea013402b8dbf030a3852058c0751c6e0fc48508dbe80f737ec7168e370bf2075471883ab00ea0f9c038906f00e617347b8878d110e1dcc3cb87a100f60f1479d86fd007a107c7068deb021e046404e9011016602c445c825d025a38e44588649205e0b9a3face2d1c6e17343fa4fb3891a1bf23face3700ea0f9c2fc8629044a36fc83786230d26075471880730f26210c3f987e51f660aba3d2c8990fea0cda2f6c2f5093e17b471b906f0b9a1e9437e8e0d0232411e0ae80731eeb1ea443387908f4b0bd4245807b1c7a1e9436587ff11021c0a03dc473091a122c7068e3d02323dd203ace3700f601d40338dfb00c236fc0368e2b1c5a0a042d0879310861f9484787318bee1cc2259c1d1050216847cc81fc80eb01ec71b8e33096601d402f8e2b00b601740228dfb1c2a17c48235071871e1d8c1d2506b88ea136a03ace3700ea01ea814c62f1c713e0e0e8906a95a3157c2c1429b8d9a1c3a03ace33053638ac2f88dbf09660eac0228ad1030e05bc0b6817f1c6a383401380750f2a1ffc406883720ae07241e88e3f1c7643043898e3d0e8e11d4720857909bd2b46719829b1c5636fc0228e1520e236fc71985f1075638d424d8f828c77200c442878b0b410a6e2598045003a01a40328e331c2a36fc6fd8ad11c6a088c2fc81130c760bb4109827d217a17a471d829b216118ee70a8dfb037e32fc31d8e3f0606084c4cf839703852b4611185f920de01d43ca90290ffe125c24f880d1c7e07241818e3b0e2a1c4c10985a90d021892259c4b300be017404380851c5638c470a82f115a1431e161831ea0c3172482cc6310d72198a814c7950ffe20341e6c3ab079912ce7198045096601a471590611b7d407624f82f5203912ce71990290965266670a8dfb037e32fc0898999071a070a814ce151b7e0eac02285a10f2a1ffc406840b20b238d2259cdbf1c6238cc25980451c2a431c71585f92051431e2f88f9a896706640228e311c2a36fc83780790f26210c3e790c91c5601946fd83ab0f2a1ffc406901b1c7e32fc8638113096606fc0e289a0a1930bc435350c79c2a32fc032820b1bf6044c38981bf134215bc0e24eb7871e3ada862c803110a20c426d505d80b2417435350c383aa3bc2852c1831c61425e02c9096a0bb41743e8407b80f642946df50c1892e126471f90bf8bea3c4285ec0530756126c0df83d102b6201c006887b0f3a0392823c1bf208d42ee0b889e4a173039c8028806a16f15140da50b58a2e1444262498b93160dac0d94ad1a14e2b42859c867037e1ea40af50b1829a32fc6fd81c3215706fc4d450a5a1564292857c201215b0abc7c4cf890f8d42ae04b90a9812227c2853c389061a0cec1cf50a595b2428e04989bca14317e4112909f881e40a284ec8850f4d426e1788202a13310dc1e34f37807a3cda84bd05720920aea84ac415089d0aee0e882ba890b121480f507d85e60bc483e8e3ea1271b541ab508d892e1c4a0e3c1c71fa9421608c815ca00717dc80144858bee330465f8023004e38342e6840107860f1421a843107ca12147e95003880a400a83cc5cd007a10041e183c5086a0084833c46b0a41418e2d8802085fb0bf41ab505587560bdc80d86a720934124405503b8b9200f42008f37886e0f0a796c43508621482398c5cd1e6d165e25d85208b2b17d42028f2c839317a47d2407b9c6e01ec0e444dd8af2137217fc04d20ad01ee2cb858f0b2a40ec82a807b0b2a17dc0ea82ff1c6238b42d0879310861fcc3f28730a0ab163c2ca859720aa40ee715804b207541562ca85f703aa38b482a85950b421e4c42187e50fe607542fb87318e62423c7d9c27d20ea0862398c5bb0b2a17dc79b45c38b1e3ed22cace33009a163c7db407b8b76165c2c9858f1c72170c71e85950bee10041f284970e6238fc03d804b1c56418c43e88670f22168203dc07b0f2a1e4c3ff884311021f3c8318fb31c55418e038870305da41e477d47318bee10041f285650c4638e46608cbf0d9a130c25d8e15009201ec3ca87930ffe210c43487cf0d8638ac10182ed0e22421471646c38d9a0754817841b0cf21484361848f0e61165671c85c31c7a16ec65f8e330b2a16bc2fa90630816122c37e83c51e761bb43798e0d007a151c1b98deb037625f60d68a548b2b013471c85c31c7a16ec2ca858f211a38d42d087950ffe203482b8e3f0d9a16542c787950f261ffc421880d0f9e0f448338497093625f4715508d809a01c465f906f0816122c37e8077078a3cec7068795007a1ffc6f5880d07a2125c27a853b036a06b408a898a8c7717b431d484f910e213c2d1508783aa085a83dc5f7080240a62e686289edf000c07342dd89260b74379463b809a0eac24d83d11006202444288670f161ea4814426f803e03720e4ce370c7609bc0e4458b88e63dba137c5f70b1638fc1378e3105fe38ac0e8804b0bde40ee03d879310861f3c7d9c20120fe38b276fc2810e9b38ec2228dfa85ff38fc2e48cc103aa088c10b862505fe1ae435f874c84df162c71f85a10f26210c3e7826f1c56074402582bb8bde3eca137c5a100e2422c176907b1df509ae76f903b0e5e09bc13582bb20d3) (ReplayFast.packedGroup 6 0x1d41f380051c2a01ac36184851c7e17bc71686332195001600282ed0636012c71b807b0bee01d41f38cc1197e0bdc71f84cd0b9a1cc43498e2d040a004403383c5078637ec2a082810e121b4c25f85968da71c5478887130da612542b582be8e1310c42178deb203e38e4039825d0f260ab442187e4840b38dc03d8075000a0c6c17b8e3f1c5a1cc42e682ed009607442fb83e7198232fc1f284850aca12ec15f8e0d023218cc039878d0f26221c42187730f9e08042ce85eb001e38ec04d84450cfe10ec6fd8711202216dc1024633863641fc03d44cd800a0bb418d804b03a238dc03d85f700ea0f9c2ca84b700ce1c543898dfb0b52188c33f8e2d099a38ec14085eb0401167e0359002800b38dc71685cd0636012c0e88e3700f6167c71f85ef04061f1c442878b0c6638d40028e1500d6121403940058636074402585ef04061f3443387a90f8e22143c5849d02ba001403946cf88861482319c31b03a2012c2cf8e3f0bde1334101459f80ea0f9c71b807b0bee0c6c02581d10d8638542cf80671bf60a040fe87c70f961f34442887b10ce1e2c3ce87a90c65167e03a83e700f638dc2fb86c31c2a0c6c0e8859f0f52219c3e690808d8701ac26183e48c670c6c025807b0b3e019c6fd82811ede01ca2cfce3700f617dc03a83e7198232fc1f284970aca12ec0ae82bf209513363e388850f160c6c0258e3720de01ca18dce2b016238dc03d85f700ea0f9c11190131c7a01b40ea8217060638fc36582ed042a09f41f284970c5618a434986830b9238ec71c85e70c5e19cc432887b10f21c0a149c541092902c618d8e3f1c6202c4715807b1c6e17dc03a83e7052601841f2907d092e17bc2668e3d0d961c0c43e88670f9a074410181ff1c5a01442c5c2830e99003600680e6899b38c40588e2b00f638dc2fb807507ce0a4c03083e520fa125c0e885cb0c461a4c716831b1c7e17bc26680511bf6111471d828303fe1f443ff8869110219cc2cf8702899b01ec71b85f700ea0f9c149806107ca38c40588e2b20fa0c6c8578e3e86370a4c71b807507ce01ec2fb8e2d1c6202c4715806107ca41f40e884c31c2a015418e87f110ce1f3410181fd0bd63b7a15fc041078a0f0c2488450852702c471b807b045e41ea102d0791bd502c671b90a100f638dc2fb807507ce01b41f281d5198236fc10285cd0e6202c433c843b0d06393410c846d05da1c2415f84cd0db102c671b8dbf00ea08142e6807b07ce17dc03683e50aca075471880b105da086418d8e3f05ea385425e82930d86081471a807b1c6e01d42e683e71c7a162c2fb806d07ca15947188cc1197e10f407d852113fe124470682e70596277a149ce3700f617dc0ea806d05da086413e8e2d0e621a4c6df8485052637ec02380730f26210c3f282ae852738dc03d8e2d00ea0f9c2fb806d07ca15940ea8cc1197e10f414980ff01f6148483c848f1bd63c7471c827504ba272218dce3700f617dc0ea806d1c6236fc10280b105da086403a87310b9a0f9c1f28565198232fc25d86330d8636fc1028e3500f638dc03a85cd07ce32fc66085f700da0f942b28731097618cc71e858b098610f407d852113fe12440cb40b19c7638dc03d8dbf00ea173403683e70bee0f942b28497198232fc0588e3f0bce1b3c2668e3d0d961c0c43b88850fda0c6c1658e0d00820f142488f208d9f38dc03a85cd00f60f9c2fb83e50aca145c21e841509920f0c01e810f2175133671a8e3700f601d439883e70bee0f942b28cc1197e1b3c2648521091e1332367c5cd0a0e119c36786ed078a3cec01e865308711b0e2278509082a0f0c7d18f3a816301ec71b807507ce17dc03683e50986385402480b08c6717340ea86c3205e18cc3248521091e3cea102ce3700f601b48018e15009238c42ca8e3f05ea02c6242908b00e501ee05880451c660eac71b807b1b7e017402f805b1c2a38ac6fd81d10be21d242f985f51c7638fc146849f05ee08123a4c07b1b7e1d2471b822d213d1d2603d8dbf1c6202c402f8e2b00ba385445c8e3280f702c40228e3300ea38dc1f88e3520de01ec2ee85f90be638ac71d81d1219a38b22f6c2cb07a501ee058804500ea38cc1f88e351c6e0f9c2e686290c4601ec71682231c5617c42f646fd910e217a2f6c1870e9101ee71880751c660fc471a80b1008a1e8403480651c2a17b403d8e3e840b1dfc1024451882a1482226c44d0a2211421e9c2f31ea60aea058ce33075601d471b86fd215a38d41f880b11b7e38ac116909f00b217c42fa8183031238fc70a8e0d0932046417b815d0f52219c40483d2a1a3039c867c8850f3542b60c78e2d1c6e36fc026906f215a17742fc85f31c5638ec0e890cd8506432e10090c18f8e22143c580729fff013408c8ffea15b38b46df8187215942f67c482ac9fff0bdc24f8fff0d4d42b602680751c6e0f9c2e686290c46088c71585f10e93385471b82231c56074434985cd20de01d41f38cc1197e0c9c0398f9d0f2638fc42187cf0fca08041418e3b0d7238e4158825d1bd600f41e183c50a8210c423f84e50a421d2438946fd9c6638c437e8e2b1c6e016485685f51c7e42c617990af91620aea856c07507ce38dc2e686230dfa38ac2f880591c5a1a4c84782831c761af41d3508f83a242ba45cc05911713ece2e68fb2a06315842c448b985e2))) (q (q (ReplayFast.packedGroup 6 0x38fc24c90571016200c421888510b621fc41886130da6185425a84dd0b2616ec71e86931c723904381872f05da085c108838b0b5a3bac330424b80f600142f18e0d1c6a0fbc718803703aa0eac66080911d5e38b43e389991c7e180c102830b0d12214c42c888510ce200c3f883d1063e125c1658e3d0bae40bc34383c31e6e105c1258636933300141f7849920ae202c4018843110a216c4188f1f01fd1a1e366902f0d0e1c624c5ce311c1a01ec8138e3d05ce0b2c567903700f50aee15d8f8b0c2522e60ea830b1e1921f61d5901c8ef7178c17a849f0ef60c7243cc1d51fc6070a411d0271c790f3e00285e3075620241e7420d8a2e133a0e3c1d5041a081c0e347c79c1a32fc6f581ad13151e9e2b284c88f431054224463b83aa18ea3cec8470f372234411479389322e1234dce410d3638ea3bfc3ab0f391d3642187930b41071e7ea8fe3038d1d2e2488fee8c9b01040028613096a16ec2df8e391c7a1b34249902f078e1934376474983a20a3410044c38b7e184a101c1d104050c6e0e885e5213503fe01e80fe84d7178c7d5420580d207541858fcc80f701ec71640ff800a178c7f984b50b76426471c407d8bc63e9203dcdbf00f601f407f831b000a0fec24b82051c661d2c43c800507f60754778858b05da09ac70a87ff0f2a1eb4815431b81fe36fc03d807d092e081471980050c1208cc18d8e150986001471f85e1040a38cc03683011df60fec3a487ff0f2a16823a4c005198232fc41b885d0e910c6e00283fb063616823a4c6130c2a12d426d85bb0b7e1a4c3568e3908e61dfa18dc497040a38cc036800507f61e543ff826b1df609f43c588850f3621740248f351c760a743fa8dfa84d7220442e800505da0c0c71f85e11e55086602484cd1eea4212102c00507f60eac2f1804d040a0f4203ec0051b7e01ec1fd831b01fe01f43a582191c2a162c715826b0f8e22143c584cd02fe38322c5c1d50e9108663a5800507f6086443c426b800a17940e882010e12162a10cc1d51de20c0c71f849d15c901f607f831b000a36fc03d83fb0c1208cc0ea806d0c0a0f943a68e150602086413587ff0f2a05fc706802700f91336013807884d700146608cbf10ba133471f85e10c26185425a8f350b7616fc34986ad1c7238ec71e8e410c621cbc32f83b104d51d36036860503aa00141fd8cc1197e1d3470680410b421e543c587ff110a20dc42e84cd1c7e178424e90250c26185425a84db05da16ec2df86930d5a38e423982190eff38f41358e408e9b012400283fb004e01e43ca87ff106e21742668e3f0bc212743098615096a41ac26d85bb0d5a38e471e84731c821cbc7df44cd90d2133207fc31b000a36fc03d83fb0c1238c411c87a700821e8470a806b02361d3402580471c5637ec0ea8605042a03fc010474d823601ac002877f1c7e178443e8e2b05e64024259869f0e9921f602081d50c0a0854010827d013603fc2d08dfb21a21e2a3bfc77f10f338ac2d080050f2a1e4c3ff884310ba1f3c79a87090e991e8600283fb0f4221e471547a1809200141fd87a090f3075477882ed211616823f9c4370cbd1a260028f350c2638ec2df8689205e38f23d3c0050c1201ec6df8e3104720c6c1fd8e0d0f4e01ac3f9804b008e38ac6fd81d51de2181410a829d05da21de71d88659e6a217e42c88670fe20c723f9c027000a01e43ca87930ffe210c42e87cf0fe63cd471d84451bf61c2471581d520ea3bc23d3c07b09a2065a3d0c5e51f351e7624d83d08ee7074481e46338bfa0f9203dc31b1c6a01ec6df879d0c66125c25b84b91c7e38543a5818d1c1a009c08c80050bc23e740398e2b0f160754778888505da1e9c0ae46339b7e38d43b983e70f3a0634706802700f60c6c3a5863300e61e4c42187cf0f420f942ee86010c0a38fc7ce8e2a8f43001403680671c561c246fd479d8ee60f9c18d8e351c621e7425b84b91e5d1e766df80050ee60f9c18d8e3500f61e7470687a100d60f942ee86050bfa38ac71d804b05061a7c84747a19c6238543d083e50c02181471f831305ea2b4a3d0c00500da40b4715904f1c791e763b983e7063638d403d848d00820f140c085a507ca019c4cc47739c6a01ec3b9831a8e97012c3a581d51c551dfe0ea830b1de11dce71a83ff15b11d2e02580491c5638543a4c3011de11c262f28f8286370c6c71946d38b7e3fca16ec6cd0bae0b7231dc6030e950c6e6df804d000a0fcc2f183ab063501ee0028609047201ec319c1871c290c6e10283ce80f701ec1ff831a899b075400283031f9a1c4c13e868f0e7638ec2ef869f0ced0c6e03d83e71b7e01240028609047208cc71983ab0bc6081480d83d11c7e125c3018303063512163ca8fcf0c2101ee6df80050c1208e4119807b05da1214719806d0c0a3bec1f2827d031a383401381190999165e7e78794899b001425b8e3f0bc212ac24b85650092330465f84e500e61e543c587ff110a21a43d390151bf610f422285211c763c7434f90290ce512fe3478f3c890b012400283ab0bc60fcc102901b07a238fc24b860306373c4471e85bf031a38340139018840b00141f9863a81631a94308407b809206347068027023201ec719806d0c0a0f9424b904680f700141f9832716d9001605880051b7e01ec71b8075845a41ea002c31b0096074471b807b0bee) (ReplayFast.packedGroup 6 0x1cbc1768217042216bc14c8eb50de9041603d800b030638c40be8e0d006e32fc6608e2d02be219c3f8831f059638f42eb83c3078a10542a084830a421594082415f814a38cc07f80591c56002c03d8005030a38d41f780531bf6178c1d5880910b20f2c79a84991c7638fc14e8204820b01ec00581831c62029471980ff00b238ac00281851c6a0fbc0be8e0d00a637ec2f183ab0ad6111c71d8f3510a62164442886710061fc41e5831d063e126417682cb1c7e38f43018104814b20d40af800b0c0a1b0c03d805d07ca130465f8cc102e23bec22880a482bf20d4005807b02be4294715907d0016130465f807b198205f40b884511c1a0c6471e82e705962d3a0afc83500f6002c18a8e3f1c56057c6fd8051030642c471842bf8b2219ca0afc07b001601741f285a5006e0f0c20a850f0a8216c465f8cc108861144290874b1c7a04847068021013e37ac0c18e3105ce42dc16581ad14950416366871880171fec7188e1502be015c719807b0fa2013c6fd86051c5a0afc02f83e50aca111471d800b000a1a7c2ef8cbf00f633042288e3d0b7e217a005c0050ff638c470a815f00ae38cc3e8860500f6017c15f83e505ea38fc25b8e350976013c6fd8e2d088a38ec34f85df0aca002c0008cbf198204144328e0d08a2217471e860f08ea0b2c42a8f170261041670a815f00ae38cc3e8807b00be0afc0278dfb05da3bec0828155151d0afe15f80050ff638c470a815f00ae38cc1f3804f1bf638b42228876857f38540af80571c6601ec3e882ed012e430a13dc41d0a4109d613a833d04f5072e284844e82bf03fc3e8860500f6017c3fd81cb07ce0f9424b8e311c2a00140af8e350f8e062c71f8e0d0bc20bd408c815d0f5a1ffc44087030d96208a0afc0ff0fa2181403d805f0ff6072c1f383e5092e38c470a82bf10f237ec0df815f21121eaa228c0370bae143c1e1848f0906114243cc2bf00f61fec0e580051c6203fc3e8860500be0f9c1f28565197e330421e84451c76177c4d98e0d0e96143c2dd85d31c721a5442fc85f0c1d219600286090c0a01ec02f83e7088a32fc660843d07ca15943a5850f0ba600dc43286c1012238ec71c86951419219602f81d510ca085215fc07b0ff6072c002803701fe1f44302805f07ce0f942b28e311c2a182465f8cc105da0bd48618efb1c7e024425d8e2d10fa26cc70682bf0ba62b346fd8879037e269c6dfc6830d812b361f3860507ca159415f85d3053a10f436085210e960f0429d8a0909b227f24d9c7fb09a22666093819490bb01ec01b8cbf198216ec42e8451078521f603d8037197e001466086a50d3e38e471d85d30876143c78c83c290bb01ec00285bb0b7e143c2478e3c8ff71f4403d822103aa38543fd80571c66017c3028215009e37ec42e883510cb03ec04c4835880601ea3fdc7d100f608840ea80ff00be181410a830b197e100c81983e48fa33854715883500aa03fc03d840310fa38d403d805501fe00142f281d10ff6062470681191c5a1f4402a81d1050240547fe820090bb00dc03d47d19bf6111471d869f050608043e887ff10ba21a433985910c1d20de34f860e8ff71fec03d48359c2a38ac71882f1000a22c480641cb906a38d470a80ff00f6001471881cb1c5607442f282f120021f443ff883710ba184c2dd84030a1e11cc26d87fb892e127418a8e3e8397072c3fd807a839738c471680ff0c0a075403d8061012e024c778821505da0e444328e3b053a37ec70a8cbf0882072c7b0486590ca00124c5c09d01cd25f607d811090fb063c03d483581fe01ec20387fba1522b623e3c407096e0c523d9c6310cbd1ea6282877b8a12112a34dc5d31e6d19361c88ed68c771ecc19b884b0ff50c2e02f82210c75092e3ff87d081ff03fc0028e330bc60eac03d824b1c6a0fbc0c4817d1c62385424d83d11016210c3e7830b063638aa185c07b01fe092c71a8e3302fa385424d800507de178c1d583d11016210c42d81891c6207543bd8e3f000a0fbc2f18ff30da612d432685bb1c7a38e42fd84931e621a6a125c07b031603fe0028e3304960fbc1858e2b01fe38342f183ab00f6060c70a849b07a2200c404888510ce20c43d484db210a11cc23a82f71c7a38fc2eb86cd06561bca344c1d11e6a0a0c7c64687882a10e2125c07b049638d220bc1d105061a7c7c743cf8bc640e2185c0ff1c1a0014719807b00be088431d8e3f061638d41f7849920ae200c442883109b611cc23a8e3d0bae00dc1e281830126132c503430b80f6092e0c780ff9c66262c1258e2b00f600147188e3507de383420b80ff1c7a0b9c1658acd012626ca07fc0050bc638d41f790971c7e175c366830b096a38e407f83cf10ce1fc441a84df0af2390439790c70ddd03fe0028e3507de178c25a8e3900f6383401b8cbf08e603fc78d8deb036a06b4519430b800a0c2c71a441780f600147188e3507de38340488eaf082e38f417382cb13b5105e03d80050bc638d41f780370bae0f143438f371c72105c25a46879c1a32fc6f590b712f9105e002830b87de178c7eb424b9c66262c0028e311c6a0fbc70685e3075601ec0ea805f0496385408c849b10fa0f4471f88031012180c442886710621ea426d908508e611d41768e3d042e175c01b80970789092e719898b00f6017c0ea80051c6a0fbc2f1824b1172)) (q (ReplayFast.packedGroup 6 0x71e0188e29022e392473582eb0fda3c9476488590886071c75182251ca201540fe86a705063d1474141c78632392402d8e6b1b4618242e08231038e217418e8ea48887016c73582ed05e239446f5885d1d463a942e0831d8d3e177c30742eb863a0bb417582f11d460c6e1128e5085d70c64724805b006239ac30485c104622174752869f0bbe183c42a8f131eaa384418f82c913663a9a08bc09f00b6369c6d18227043a08ac7388e511d46015418d82f10f9a0bac2ed8f23022e057424d8e830806143c21e84431e2a1504833400f9c52003c705864d0eee2664113821d045639c47288ea31163015418d82f1116126660538e6b1c9209d445dc25713911dde02d803701311936326873f88063a0a326ce9d1c52025c1e4849b099626da177c6af1d25003e00780e1110d003e0078e29012e3d8212dc5f90b9e421c10a81f70c9a07d2015c5db03ed003e07080a7001e384401981891ce2221c1d38755005609461b4839f015f0d1413b402b9cd638a40df80af1c9203846d08da50056096c12882ef1d6a1cca177c37b07160e241c7899d133e26b414282ef0ffa1cfa057c0e1014e076c12b82750057221c4cd400f9cd60274714804f014e04640158999035a003c7248275039e095c45680af025f1e643bb400f9c52046474e8227006a0ea404c8ea700c211d474184cb025e0eac24d88bb001d3e362ed81f49f17159484a4f7187d63a4a4d2c577037e053426883c913493d4e2b68f489ea30fd47494f4d806e103c04c4f47827e0dc42a48eb09e8b11147524f3d87ce0fe44218ea29e73012c26648658be2016414188649e6f281c5058f3389a627fa798c6570d8138562f183eb1f4a201c7b487f110a6385242ec29d0bfe3c2a3bfc29d10b9056608c815880af015c3bf4f2f864a0e7a795c41f0cbd014e02981c9050a42e278fc60304293c7642a860c9e1b145428f844a9df7124c1e34ef18556039c127809b01b13b9e2d6865e8143028412647f5809e1fd276fc38f07493b6e1c683a49db317cc2e486b90c49207e357881e934b221c3bd89a488c315ec2304ed78b921892768c45914193b2e29d85829d5b1abc71f86149c8b15dc23046178e121abc764861682a305443ba4e419f4a1a748204e3f90a638f67b487189c771edc26f4e398c6240ba40fc461103e185209dc13b024938de101904907a138d676482029c6712341e24e1588be184420f8e1481d306fc0744e31806e22062e683c281d322040744e2d8d060852715c36b1d6138562dd83c29c1b0bc482e4dfb8d7a188a6f5c22500be026214dc5f5053533060ea8020951b06fc2bb8a8c997f0f0c1e085d70929185e42986158c2e163c30a4acd8ba61a1a4d9c4931d9522e6030884291331064787488d997632f429048878ada071240dc81b0e311c260288708910b1794100481f903e216a441c5e30d5e3e9440dc81b08c1220680381fc90cb219438c487f8d5e1aa4722487d816e008243dc76b074d21e644d8ebf100121de2b18ec290e314fc0da486780a61c642f8828110cb2034125820090bf3d642af81ca90bb17fc10a48518a723bf2425c55f0de11e8e2b6839b1d85003e3d1800e909318141f248438bee0f92071c0e30ee91dee7ac855f0ef521063018fc0907f01247ce4451880611420adc05702b520f62f2900890770fcc80c44178bca105a058c5bd01611a262f286888577179415d43d380960f4a41cc7251d5920d61b18eda9063011c38445ed809617b2411c04b1f05207602c905490330eac80d481780b24322409c1cf1e65202e38d8f4c8e6f1c7c7a8442d8e6e10b2404c5cd1ee1200e2a48ee68e5b1c6c39641e3839e078a0f0c1cf03c1079e0e781e6835f067c0d741c1834207020fec1d103f90f461d583d08403074410041ff83a207fa39fc71d0e7d1d1638e87448e831c743a048018e363b62394c71b0e511cae38d872a8e871c743a147b590021ed23d5c84b0f551ffe42588488ff7212c40c47518ffe1d423cac7ff0f291df6421877c8f3f210c3cf47f990e2205a3f3c8830fcd1e0644687808ef322343bc47f7911a204a3d6c8990f591fc643d881c8f2f221c3cb476f910a1dba2d1c8510b45140e41e85028fa320fc28147ad9072140a3d5c8410a051e0641d8502866f1fe419b47798fee0cda007c779001d1dde3bb800e8edf1dbc007477d8efa003a3a8c781001d1d3e2d986608e73068c85b41c980a6072239ac4e11ff11a9e02c86a685ff0fc417f473383a63fc20f2c5c503c91c6602c8fa68e071c7c7a246d987163baa361c7211e8d19ce2fc8f38824b069c09246718e461b62126c1d7049918de390874e8b271c843a8421583aa0852109c1d5042506ce0d181b2836b068c0da41bb834606ea0fcc1d303f107de0e981f683e7074c0f941f583a607d2108c1d504211646392863689bb1c7c39a44bf8e3e1cca160c1d9058107160d281c4838706940e144b58e3e1ce2241c3651da10f2e03488b8862b15ac25f42998c021b0a10bc0690ce1037e39080de82bf01b477d410586960d1418740ff835a264a052c5e30756410c1e5400b82c20082002c0a51c6603fc02c8e2b001601ec00281851c6a0fbc0ea80531bf6178c1d5805d020a025c45c8e3f09320f2c40588031086221442d887f10623fcc36984b509ba136c2c985bb1c7a38e472084730e06) (q (ReplayFast.packedGroup 6 0x166433b4999801e01cc6f348b98b8e079a441c2b7062121d62cf819a903f17342058628903717dc2009012902f01dc3facf9904011fbe2fb84050c51056e0ad8e828f9b0fdc74947c388020f0a2cdc605042911462f482ef809a00947c3421d801e379c0adc3ed1d25013e80287f4801f003c027818f1ce103a635783eb0c21015671e8e50809f003c735804f1ca2056c751821d0be217ac7418ea50b3e11147148e0b00aa0bc414080e8843b0bbc10e4411805a095c7b342ef801e0bbc72485c708210bbe0ad8ea3009e394418c800f04560614714831305e22b4a10ec15b1d46013c728831905de38a418982f1038e1f24789821d1c9208ac569421d82b63a8c00790271f663a9c70882cb04390bbe0c2800e843b00bc0f341c780aa0bc4101415b9cd6013c728800f0bca071c74182ef08a2183c4298ec9043a01540ad4451801e16fc208d0271d4d08762f287090402382c1418f44838f3dc400790271d4e16fc0278e510bca3f6a027c00f081a013a0adc1851c51013e00781c7043a392402782c702b50c6e4128502809f003c027815b83163842027c00f038e08747248e6b06363a8c8138ea7006e17040e7805f1b4e368c0178f550f7a1f0c789887510aa3a4c357860f0b3616742ef85e30dc23a947418473201e18cc22283c1095612e4705843b1c52013c29081190ede10d40ad41c7838e003c0c58e11159e0b2c1638ea71c9200d4204c5d903ed0c6e0e3800f1b4e368c2088225063617e40c58e492026384475382cd159d071e00790270632071c007818b05cd071e7358da31b4e0c6c751821d00be071c2049086838f368c6d3831b1d4639ac10e805f038e0854204c5ff1d4a1a7c3608ae8838f0adc18c800f072206141884117855a026e7c88614801f071c735811700c2026c75182ef001e114456b86c10bfa39ac3608dbf088a085470587cd1ca1026e0078117013639242e784090bee18a2228c00f022e026c72480351b4e368c1f387ef1d46173c45c81f70aca3c541e284510a82051c76047ef9ea23a723f1c1650249003e048800e822f003c0488e9d1d06045c75183ef038e2b623e6c2811581045e7418e9d022e3a4c6d18da70136392418d8e510456173c0e38e831d3a39ac2bb881b0d261a8431385f31d490c6e115803500be096a0e3c093001d026e0078e9d1cd6076c0e381091d2637e413a802d04ae026c74183e90636103c75185c10d5e204c2f184439e263c7218dce9d001e071c749810903b609d47358df904ae026c74183e901222ad204dc0370806111418d85cd1c62026c1e2431b9cd63a4c75286a11d461b041fa8b0a838f3a4c2218e291c163a742bb8e9d1cd6071c0288e5121421f3475141c7838e01743f1831b1d451f8e74e8e6b0f9b0fd440f47a790b6185218dc0371d3a39ac6d38da30b9a38c41e28541082a3d643bb88431d060fa4433831b15a91dde2338fd28887382c01b8e9d029a013c7498577038e110c75185cd1c620f142a0877707d23a0c45c84670f4d1dde0a688871eb22a32221c00f1c16013c7498e9d0aee071c0df814d07ea221c0488a72838f39ac1f38403081e3a0c4418ea281371504343400f806e3a7404d8e83001e045e1f48e92801f3a74007809b1d06110c08b8ea31c9239ac0e385c71d4e103c3bb89b31bd63844728802f0f9a1f8c0f047cd9d3a093c12b8df91d26219c2bb8e0b1fce27b20e3c1171d4639243e68e49058605f40c18e111ce200bc0e381e68fdb01642f887728fc738f43de47cd881e276c3bbc05d1e9a08b40be8e71058e384208bce490bc60fbc2e081831ce2184c42a8f131eaa045a312c6af098338fc308444381363a0c0078e9d08863a8c01a84c10c4a0874728462587de39ac7568e92898301748518098888700d4007809b1d06017474e8e6b1b4e368c115825b0b9e026472883e71d2621942bb8ea5137217cc2c6876b0c49026e01b800f1d3a026c70584030886394402e8e6b013205f40c18e111ce21304751822b1c923a4c22282c71d4a0a0c35082af0fc61cfe792831e89833a4c1fa89f0888739ac2018deb1d263a8c22286af07ea1b044f7409b801e100c04d411782fa384204dc05d1cd602640be81831c2239c404d8ea305de045c728821d1c920b1c7aa81c78fde0c7a08bc05105021794847409b9cd601740c18e7102fa384404c8da71b4637ac2fb88430456394425e84c11c92014414082c7005e045c7c1858f0bd6079c75287bd0f8210ec86787e10a42039c04d815b813a37e204dc2ab049e039c04d8ef10a92035208bc7c90f963c4c3f081e7055e16ec3498622801f39ac714800f1bf200c408b8e0b009e056c7418061038e3a8c2048deb108602647288497045a0a0473882f103fa42cc3e641c79d3a39ac74986af07ea185473586af10ae1fc4722415b822e3a747148e0b134a3a4a08bc00f1bf200c47148e9d00b6045c04c83e7038e394402a84031d06126c2f883d1101a092c40b8e710312384408c815b037a3f5413e8200838f016c0078df90062045c04c873f00b6045c3bf800f1bf200c404c8e291d3a0f2424d84cb038e103c75141c79d4a39ac304869f0d822b8a08bc0971d3a38a40078df9022e392473581c71ce208841168e511d4601542e084431d06132c1f7864d893627aa221cf51082e3d1218ec49b07d20f42175c5f31bf5) (ReplayFast.packedGroup 6 0x173400680410f86105400685cd008210041e284910f86029c21c400d814239440078de71c16011c0018da71b463844013800d1ce2056403980e31c5210142f885e51d063a8c03585cd080218cc220843b097a1484087803d086a0f0a202ce0b001e379c02380a11ca238440138462838f00ec0fa41599c22003c6f380a11ca2009c705804700e61e2c76484051c16003c6f38047014239447088027001a39c4749807301c638a42f885e51d063a8c2cf8e9d07ee172a071c78b213a3b243c681d1038e0bc408c859d03fa038c0ac45cb8b963a8c0078de71c22009c0508e51001a382c02380730f163da438c8e83080221d47388e511c520c4c17889e08b97003c6f38e11004e00347388e0b008e01cc3c88f250f1a3c4c2e58f551c92010c86387328b97093c708800f1bce028472880271c16011c039878f0fc239ac14082aa88c701cc3c58ec9080b3e0c7354307858e0782006ce11001a3a8c1838e6a8613176c6fd4307814239440078de7004e382c02387090f9e405c164ca8d00ed00360078de7004e382c0238073014239440078de7001a39240138e0b008e1e343c5878f1e263b243f087f11cd60a047c182af0b1e17c475384111d06172c6fc83071d3a1f341644307800617cc20290908593000c2008731007a0bac3498e930f863aac20f81318aea118a006ce6b1c1602847288281001e379c11485cf004e011c039878d0f163b248678f830b3a17c474187ef1d3a003478b800f1bce009c0508e5103a2382c0238775013a37e401d81f705860b6c09884751d4d0abe2e382cd00e61efc0f34295807e267a050c7a71d460abc0078de71c16000c2ff8047014238a41838e71052a392433983e7081610042d08e9d1d061e2c24d8f6907990a560078de70b9a011c0148295058e26641648e110f163a9c7d9849300823da474e83c507ce100482d8e82860f173400182231ed902863d38ea3055e003c6f38e0b1cd6000c2ff81d5008e01a410b8e710142421c785821f04fa392401480730f1a1e3c78987e111723a9c2e5829505860b1c708811b0556095c6fc8039092600841e380bf02950a560078de70052011c039878d1e2622e475385cb0f163da40f3858f0c46096e0078de7008e096a050c7a71d460abc70580030bfe028414a8e490b9e226214ac00f1bce011c01480730f1a1e2c7898f6903ce163c2dd862304b710041f38dea81430c1c184800f1bce39ac3d38ea3042e39c403482af1c16000c2ff80471b4e368c12d8357052a085410f8e4900520b240398ea70f1a1e2c33b8f131ed20f9c050858f1f4a100474140a1801e379c01480030c6a3d9c208824f014237e212dc16304b5226610f8f6c84b70cf416187a71d46085c738806903aa369c6d185cd04b6392416482c71d4e384402084931e9a008444c83c69e9b00e483642df807e176416f81f69e8b1abc30a4e33905612823d3c7a71cd527b601e83c08f4f27b474986af0f4d0c7e1ff8e32855f382c73582af063e27b434987a78f4e3cf600785a11bcd3c762e084109c5b176c02183c693731e9c03b49a587123ad218fc693001e379c0238ea30c42087c1118e491ce200a44cc878d0f1e1e4478987e11e4a22e41588ea704ae37e401e89b31c220b1c18f42af8d26382c73580031c5a3a8c35e8e93055e3aaa230c00f1bce0fb44d2846100ed0abe0078de7008e0abc0368e8307da1684230c78f0fe21182157c00f1bce000c2ff8da71b46085413e82af0fca405c4cc8023005226e2716c0030bfe3c7471647a7a02e1e9a78ec00f1bce011c0368e8307e63bc62f18fb69d5b1f841564ea58bc60fcc01485c10909093612683569c8b18d412644438b82177c34f8443082129ce5398e41804a011c03b4e318972408a6fdc043078937ae7d28e829b7f00942ef869d090b121403b49ed801e2a346f344b1896212ac290400380063a8c0078de713da2a361fc8e9294e7405c82849ed9cd63a940018ea3001e17a46f349b78e9a216a2f4c5a1202e216c79a448f891a3d0221ec5df1c81000e21e8e83043a3a9421e8e831cd6000c4328e5080073a9421e8e830bd2003c6f380031b4e368c032825b1f5a392212dc04304b5121e3fc87d0887b000c7358ea5001e379c74986a1090e0124714859f1d3a0fdc21e85a0890f39ac75280031d261a8403385f7001e379c6d38da3136e384401380730f161e3c764909d0fc21dcc728848f07ce3cf41fb84971d3a167c25585cd1c521b3c08c815d090e0bb41e28f0b007a010c13e8df91c92095c156448f9d4a39ac0078de7136e3844013807300063a4c350843d8f1e1fc43c68f131d26019c6d38da30b9a1004421843d08be107c79d8f150f861ddc724803d091e37e475385c7082126de0018e9300ce003c6f38da71b46276c4db8023005200947248df90b9e10041e28f1510861244218877693b7003c6f383f71f663a724dbce6b1d4a3a4c350800f1bce01dc3c787f1008226dc22f49b99c92096e10f825a936f107c2e687c28d9f10f436747738bd61dca001c0031c1526960078de7004600a40138e491c22267e11485cf0ceb0b640fb4003801e379c7358ea50cea000c0138e111f663a744cf878b0f9a16824cfc00f1bce0a1402390d091730b2445c46778b96188a33ace6b1d4a0a140078de7008e26643c787e1055e1a8474945998cea))))) (q (q (q (ReplayFast.packedGroup 6 0xb441c78a8d073e0e9475a8325065e1d543af8b6d17123b147418ea781923a9a762c23b16aa0dfc15a8b911d57068438d852906be1e9444487290dbe3a0c0db8b829d4f06cc13b8271027a17540fb42d185a22e4a529c38f06d218d63af83a485a704fc17242d186d20b4c1688a530d261cec1d386350ed93a8e0f48b870e5e09ca749c5fb1f892e1e0f482e285a70b447498b8706560c941b483a5068a0b4a74ec36913313a4e1b486349c17119c2634a5385a20da4529828b074a0e9c1a2832b05a618d64f88e830a9618d2169cb9105a61d645c442d385a63a0a529c2d114a62e1e16883691c163a0c4f880c90366062408a4a538ece27bc5c381cd14a639c6064888a9c171d545c88e0b1ce23a0e5c481cd14a939c61b4839f07120d14169c1b717122db44f88b55170614a406482b506be1b7c0d982710e52049c0ed888f0fce0b4a705c369171227c40e68a55027e382a714c6db05c9382e06481b285a3382c7148e7106d20a2c1d283a7068a0cac2c6831909de29545b68b9116aa2e0c29b82d09ce314f477e4e6b8aba13a42c34e299c1638a2728c4e91eb138a63b587690eaa156c1c38369171629545c883650a6e27c4708839f0db20d14599866d1c5139265c18e378a7213bc7ac4e298e86226c75f872b0c7218f413b80cd170138461978ad89c1b01940104e0b892203244f84e098cda1ad26f3c53f1bcd37ee44987ff0af937e632b8deb819a09da35ac6b50e85379e3b58efc9b4f158c766499f8e3a1c0415a899e8fd30db44cc47d3872e1f4a168c2b506be1b7c09682d10fd21f9c3c4888f035e1cb4053863904ed369619790c29b431c045db486f90de0b42546c38f0eca0e92539c16f00412786776872893b71eac45049b3904a11da4cfc7fd0e8926661c583a491730e2c15244818902148244cc53f1c5521d638087408f4f15743d34487890e108a42ec35b0a5a02b4416c12d035d1f4e07b88768f9b0cbc1d347a789c2161a3cac82d11411dfe3fd88928ce738240df8e248c6b03240dc45cb84e2091c32f44bd870e07043a0814d0df20c420f9c5cf03e5124629f8ee2866f14fc0dc428b87120c941d14055808e01ca007c7bf0b4100360318ec48007124419b800d0006003c6f38da71b46111c21f8055004600a40138e491c22173c3a583c480ab0154001800d088a3a0c0078de71d260fb4145807680ab000c0068491088a3a0c0078de71d260fb4145833700aa1e343c58f131ed21c647d28e510b1e087c1118e6b1c9239c420880291172079c6fc8ea7058e384401c89b289230a2c19b8055001a003c6f383e70802102c7418e9d09221e343c58f131ed21c647d283cd1ca2163c24d81d500ca087c1118e291cd6392473884110052079c6fc82c7013e00f47628e1089230f9c79e446380c6118608d8f22888317c410044059f261042145c003001a003c1458de6866f0034001800f1bce0cdc145c04d05150cde0068003066e0a2a08ec11d05810cde75185e3001e379c1f98fa5001e379c75183f3101a1e5479e42df80ca2172164c5c100521e343c58f131d92204c0f3888506b608f410e429180523e4c78e421d8bca012c442821d040501560068003088a015210ec2b506fa0a443ed833682b717942e086af0c21015674180551c92000c006825b1ca217c40ad800f1f5a379a0adc00d0006111410e8e8280ab0034001800f1bce0154222815a80ab000c00680550517111474140798076045202ac00f1bce015470880270006003412d90831ca1015616f8ea300060a2c0078de7001a096c728804b007e267c164811b00aa1e2c2028078886b125c1768e3680ab000c006825b00a90b7e16f84351c2200fc16c802a886b000c006825b1ca2003c6f3804b08690b7e001800d04b639440078de700960b24220828b001a003c6f382df02363a9c2df883b080b00946fc809f1e450a2e006806300ce3a0c0078de705163a8c1f982c90006096c7288405001e379c1f9804b05b211067088435804e417a202c01100550b26001800d04b639447148e0d1ce10a2e001800d04b639440338e830be2018c714800f1bce012c2f985cf051639c431483e71f350a2e2e7800d0006096c72880671d06003c6f3804b1eda1a4c35e8e9308c23aaa12dc0650efd05662f28612814316cc379400d801a0284728800f1bce382c0238da11b4a056412d8e9d1f663a8c2028e4900520b242e080290bca011c3c6878b1e263b2440981e71062221410182b506b60a1c14584318f4a1f4c132440581423944006804104b63a74246800f1bce176c18f83c51d060f9c832425b801a10147518e9313b6096a202c00f1bce0fec12dcf3d014239440078de71c161e2c764825b1d4620c4735425b8f163da40ac8df9001a01040508e510006369c6d185cd1d26276c38c8e8308021f0c1e2843108821d2a0acc00d008202847288e0b001e379c0ac8ea30bca096c4d98ea70b7e101474e83fb14e510160ac8ea3001a010412d89b31d4e003c6f38e0b004a011c24683c50bb63924202878d059110160078de7004a3c4c45c818d1ce1096e1f380a11ca2003c6f38e0b02b23a8c2f28e410f163b244118e6a82b3382c0078de7004a00340508e51008e3ecc74e81591d0617c41f884051f0a096a202c00d0b9a029c02083c50786124421c85cd001a010420a83c282b3) (ReplayFast.packedGroup 6 0x3d9c3de8ec91982179c610804b0ee5179e3178699183a17140118f671e2621543de909d1f1230e42fc82231e1630a460e81cf002e0cfc1a680410b9a305c17085b9058e1b2448a8af5109a179c3378c470e0e2c0a7c4c5df0c220f9c1f983fb185e30dc0208e311092057c60b8c1b092e0bb4024908499830cfc1a8827719822aec7c48c20a0bf00dc0f74285850a0ab282dcc691882147c2868041191610e46b48421034606b451c4f89842a17e43604cc185062aca2d8c2830bd6012c1568f89040107be0d381a91e4607bc19f835104ee069c1a381a90b6241e482d8cc10541416e63481a70352417c82d906d1b320a0c6608cf2a0db417c48e81a7035210846b482831982339a82dd05f034e06a4620828319823082634cc6920b630f2634c25704ba332a3b8c771050a0a0467b47718a3e1454286851b18a20a0c63445b1867e0d4413b851f0a1a34642d88c2483df0cfc1a882770a3e14340f78d19184a42042d8c439196e098448e84211a1907be0d381a91e460d1c19f835104ee41b40f7829f20fa069c0d487710b6200823b8cc21182a3074140825920bd16c683e825d067e0d4413b81ef20da24142d5851f0a2a41d422541efa0fa0cfc1a8827720da147c2868439088a069c0d481ef04ba24742108f2319ce34fc01080050be201642d581e507861ef41f3877083df069c0d481a518661aa48408c1d04b200842db85ab0b6216d4482892507861a0c0f78095020d42060d381a91e4541fe7cc8076923b069c0d4891d004141f619f835104ee41b40d381a9187a33cc01081d30b56332c12b890520ea352c2f88c3d03a6332c12b8905005a16ac83c83c307ce22ac7da8095180141e628f850d087141d628f850d20de10e41e1506f88061004119506d834e06a4660506b8bc63ed2833c8550c1d41962f18484a0bf069c0d489110041416e12c8c1c8e6f150c1b98736a0ab126486290568c9f081c193823683df188411981d3004207bc2dc46498c92193c2dc4179911600e4546417582ea05e401046e984920a92372c6e50dd216e2828c5af0b4a1bca0b4c39302d2070a827c56902d60712825c56902d63d220bbc39302ee070a106c565041a114a7e9c37909b92cd62a58fd2951b152c59a4209867a0ce41048a8c96db024408a42a78a962db2105c327041608ba151c2a7068a0a8a824c1410e7138a61b88e28a08b03ec34182a4a01f024411c480b8a4e37ec4054eab829a03840e04105840e04141504e8383822e56070810c971f14fc76a4b89913a1d025b6c13f1669032e065888a966b0de47584a73819606d2521c38f0eca40a2218c76b0b190b4629e900e83db0b44547843103d9084e301821283db2b645868b3516da07b41b58367148507b6197839f06862d5474181b7027e06cc17081d303da27c404880b70336064427a816514e52cd659a8b6d8f9a1dac5c54b35865e2cd43aa83a6966b2e24822832f16da2e3c59a837b073d2e3e5c78b6f871e0e7a59ad043065e3f8c8388f2f172a2cd47558b6e96db2e248228b8b070e410c1978fe31e5e2e445998b6d1d5708f415a8eaaa08f11bc092504586d63a0a821c38b1dd141061f086f0a07b0dac797503986da1da41455037831a1632218c43113e140ce1b68ef2a0630db43b483a4a057157427484c90a0e1612814c36706560e8a812c06504210996154823d0c8202b41325023a186113280ec29910920c3a7c8cf91111d406e3369011870e156c3a14e498ac2161a708c09102192d4e1c7875f0745290e52181cd16a518d61928fb088632a3c1688431161a2e24741855506d63bbc5c0864108b2392431a8b93070e38443ad8e09166538467088fb08c6b0e3c31a4e4997122e0422c8b0d0c8239241c78e11073d39265c48b910eba15543498b930eda0e1c7048999166538a609f81b28d6b116435a472d8baa07d2218ca8f05a240448008b0d14aa2e4421880ad170214ec7fe8b93070e156c3ab880111123ae43a1866b0cda1cb2218c63f06c210c45c0853b1ffa2e4c1c3855b0eae200444488911d721f5c3a18fd70cd61cb6599855f01f64252218c43116aa405472444318c7e14dc38d836103420d9c195901916660e0c11e82a91fae10c43ec87d705661e2444881af0e5a049c714501987163ad280ac36110ba1b7c3da88950e5940461b581b71dde14fc7a08eb08ba31da426e8ef3014317440508662a01f1da477950098b5e4112803c5330e55400e29f8ffc9c130aa4704411d8daa0472800c53d0ed23bf23f5c36707451d163f587449ffb1d948184ff9856a1ff2162c2c5035d3fce29f8efc8f4f14e43d34ff1885213fc2be4fef824e06ca7f3c36b07453f8e3b383a69fb717642ea84b49ddf032c7774fd7847a0aa4132472d8c8614cc3964fd386f23bca7e7c53310153f361bc81b690df1b7c4374f91904a11ea328c41d1f21192e328864b0b713f1604481149e5f0e247974fc181f60a7a7dfc35f0dbe1ca2168c2d1151d3ee6191839e9f6f07a415c82e09f5b0dd406481b3026604f403f80911f723a9a7d5c53b0b093e760628f9c9f4f1d542c64fa38cda1d0a7cec0b900413e460778f0e9f1f07a411745118a2210e27c3c5d307893dc6105830c9ec31dfc2114f518fd61d02437c35f10de1ca279ec5d707853c5e2ff82129d8b11ac0924a8d81e60a7a168c36913e2)) (q (ReplayFast.packedGroup 6 0x1c5c1da81ec8d570fd4686425f84be0fec01b8be884bf179449a861304a7216c80b80370e0d07be0f28d1503de094c01b8be907f23432129c1ef006e079468a81ef126a094c0118d1117d2097c3558076926b17040218cb68d571e3478988d71a4a1aac38bc0230086010465b8c7503ce0b0c16687171a411aae7898023008632dc35581e691af405c42d881b8bc2184a2dac043008232dc7aa8c7484bf013402580491a1233747188c9a84a7174c02a41ef83de344210ec1a703523f7a0f7c1e51a2a2f3c6128055034e06740d4802103a607542d58cb719ba00b42e085e503de16d4308885510a6216c7898ec9202e3d9c0f3825f04a61aac7c38f7707fe2fa468484511c820872355c48d091631d41668d208b6b074c65b85ab067e0d341f383c5091a122c63a82e9103634820f7c05503ca34540d481a7004216ac2da833f06a2074c1388cb71a1a0d3434986ab0cc234a43978d2103de0f9c1e2848d18ea0ba440dc2cd126907be6868d150d3a074c65b81d519ba30940168bcf033a07bc5f48233009622a403b810f01c20b220f7c1a5081a07b20f2c1a7035207bc01081e51a2207bc02a85c9184a074c65b833f03460d347d9840b18ea0f142458d2105d20b340d688d683cb30940e98cb7005a07540f7862900aa079440d83e720de103c6848be9009a015c826481b8b92188c68684d10a2a143435f8d290b0615d44b841e589a207945f481ef0c52427a02bc1d519ba01642f881a7034a3b247b4805707a2326c24b817b05da1a9a0f2cc2503a632dc01681d519ba07bc3148055009607941f380770f163da420087191a1118a60d381a920c5189e28f85150be617dc22441ef804601542e48c2506a20cfc1a38043006e01041388be918ea07bc20586271a1a206c66e86230d7e18a411183a09037206c6848ab78be20fb47da481b8096167c42185951936125c692811914720bdc7ba815c8c4f31d45f485f90bee17d466e8d091a4a3ffc64d81871a4a337463a8cb7067e0d1c1a68d0505c208bc18782c705e62b2a0f7c1ef006e2fa42e483e707661004684845120b234720f7c03717d2344468683f70de5079668885c90a2a143431386bf1a52160c686857507ee2b5202ac1ef00aa3464612881b008632dc130803717d2008c0f287c10f8a1e6480b8ab71a2a343421083f90166002403b4ab7808601042058c251a3232dc1308c75067e0d4413b851f0a1a0d3421c8d0d1e7610842458d2105d20b3457e481b806e2fa4688881b07ee343248ac7bf00e5206e01b8be9008632dc00781e48e0f16845f446f3834a07b202ac055067e0d4413b81ef187a008c0218037008231a46658c01190e1bcc40d89151af228e465487071b0a168403983f30096352c7188cf28e0f008c51c8ca90b3e1c1c6a54a39809201ca48ac5a107ee359240dcc3d0f1a1e2c7898ec91ed23d9c78e83070b1e16ec2e38d851a72367451c8d79122a352c40d822319e6012c7c1877318ca11146cc4a398a3e14342458439077d245602683f105fe2ad41e88da3064e125c85f46f3806e30040218ccb00460edc1da89150f1a1e2c7898f691ece078478e85c7058636146ce84010816352c6bc82ff0de61b346d1491587ce1682430c33f03460d3451c8b11156e04b457e832d05c11b2604e80b280ab0cfc1a8827703de0154430825d0a3e143401b848588722fd4208c4210d9101560d381a91e4610445818c2f090a07bc0118c1d0b8a24543e29017088a015460a4b03882207bc58183ed18652c0e011804d00ee1e347899081183a171448acc691ece30722f3c04d0d4a16f41f990648823104424281ef0046179c48a84211ac234fc021800515eb3c743e29017088a015462d49158a3e143421c825d00e20cfc1a882770d9121361fc84451a8d179e28f850d0872104412e807103de0cfc1a882770bce1b2608a89c08bcf01342108d6100861a947528004882312140f780230bce171420887c5202e1b24383c04d00e51b262e284110f8a405c3e0879904ba008c0398009008e02cc2108c5b088a34fa2f3c485034e06a43838f2304ba01c419f835104ee147c28686c9087200142f386a9162a18842228b0707da32ea383c25d067e0d4413b851f0a1a420421c800508422ada2f3c33f06a209dc28f850d0872043c002842113811216242827d03de179c383884d10c300dc5e9484d8d32097415687df1e2607943f2c043006e2f82383c0371809179e242827d03de008c8408c690bce17147b387c10fc20ab434c86a91ad1179e0118c69183a333c34c82ad0fbe1f943cb901700e6002436480b2890b07bc19f835104ee4204634905b0d32417c2f38be1090a16c46594485a102417c2f38be1067e0d4413b81ef20b61a646348023090a3c2c383878f10731f8415847078b42008c28f85150a1a146c1f38073009a01244468c9302e22122364c421000912162ee86050bf232ec663804d0b7a0fcc24245e78b8a179c82f833f06a209dc0f7908120b61a643178c6903ca1f04430864708422fd42f3833f06a209dc0f7908120b618bc63486990b8a07943e088610c8e10843f087c5055a0a0c67381ef0046147c28a844902be1b241f3840108863582364d017109205c4337c0730092328a2f3d05f067e0d4413b81ef2102416c34c8c690a1a145428f851b1072008c60e8bd30b8a) (ReplayFast.packedGroup 6 0x31e409685a10f7e0782157c025009a02d210bc057001200b409580550a3e0d4419f85150a1a146c8408271111a013401285c908a201dc667878b0d7241847b4821684331a8422f412f8b421e2c7b4805704ae093c02a8009005a04ac2e4812f08a2420466786b920c2085e0cb87191965065e2f981a70352075401083b30c4505768308448825f095c0d381a91e4632ea095cc3917fa35846a3804d07da00940d381a91e46331c05ac5c3080900b6004805700aa0d440d3833f035200b40ea80210046057461c8bfd1ac204ac6c486a10ba63c8c0208271198e320c12b80b5083e04bc0cb8d750b421e343c78f130fc20c1c1568d3504fa057c1768301060632946c8849d0431065e1ff884909ca0efa097c41f0352069c0ea80210082320c7918cc7067e0d341f383f708aa21241df8d75091613846c682e9059a2bfa05acc390352069c7918cc704ae0754010804119063584011812f07ee35d47188ca5016a28e2097cc390352069c7918cc704ae075401080411906008c2d080b58f1a1e5c0d680b482570154318800902ba30e40d481a7005a0754010860500ae0d4419f850d0ba63c8c7268271198e073c12b812b0cc6199c35d8f431b2a358428a850d069a146c3388f4f077e0ffc6ba85830aea2c7a095c04119062ff461c80230346107c1dd8445021e31844e18989115a011c04e86c9025604ba0aec0550f8a1004379805700aa00b419f83510352069c7918271057e1004424849703aa008402080230c0a065c6198c1d182e0fdc61b85950b3e311c60d8049023228e4157878b188a4274809815d04460bd461441978a2a147c200844f109206a40d381d5004201047918023067e0d340cb800518fe095c2cc821705c234bc16389bf01f605c40af4599994628e43c68f13060e41ec1118d2e832f100442481a9034e0754010804107ee16640af859b044619dc0b881968cef0d1c1a685950b3e0c422ccc1a9034e3c8c07d85991176333a2ccc27d080206a40d381d50042010479185c9004618140d18515068e1a844e48257198631bc2ca859f0ea6335464980490232166439e8cd90d7e188a2ccc8cb0b32265c464886901521d4215fc1a9034e0754010804100462f4c5fa8c050fca1a8412b907b17b6088c5f68307016720e43e0402d80ae069c0d480b317a62fd45f288cf180a0a0c2f586a11e462f840168257055a1f7c3ee8f1310c60afc7b3412980ee3e643b940b38166308402b81a703523c8c467866f11523102059c057016617dc02a85c9034e06a4012812907ce3c8c38b8ce719660fdc12b8ceb1f66167c6388c97009228e4157878d19f63c4c33b848b03c20efc16186530cc91c5e09480b3119e009402587171ad20fdc6be85950b3e01cc6d68cad0f1617bc17b8e34919f02cc3e280548e2f0d440d4851f0a2a0d1c0d2866b05421c5c22748a9809643043b9412980ae02cc2fb805506a2069c19f8515068e06a4791840104e21f14094804b0092339c67b8cb3192e1a8412b829916161d4c67f86bf161e1cf468041298352069c79180250b9201dc3c787e10252339c67b8cb30d42095c1584129804a01dc3c787f10f163b243c68f130352069c79181a303a21dcc667825703c2246c48c8a3700420104645862302521a4c3ba80ab08be35a23e2c6b90e6102ce004805706a2069c19f81a918722ff46b08cef0f8a36247918271198e08cc12b80b3135d1f1602581a703521a8414187730f961f8415682571e46331a3ccc10b1361014e6108cf719c6014c62846e3867e0d1c1cf466f8052009460e42ff809a3e1417f400980aa19bc318800907ce015c1a881a7067e0d3428d81a90ba63c8c13887c517a62f845fa8257005a3c741f583f50f822fc45fc87990bfa11143198bd7021e12dc36488ab083e16e41df86670dc619c23e2c1a9034e0024791866f00ae0fe41f98c33203e001457a8d3e8cdf069c0d48f230012015c0d481a50cde2f4c6028be10d3e095c78e87c10fc20a141568bd704fa1c5e08a81068cdf0fec1fc83f31aba30cc80f8d69000a34fc34f82571e3a1f043e287e1202e0ab41418ce71c6219ba383c0a90edd1aae0268ea484a7147c28a844883df016420b4053813a014a059c445021d002602b81a7035200245e98f2317c23c74789885503dd002602b805506a2069c19f81a91e4609c400489b70c2a1abc61940098ba600240d481a71e46168480b885b0c2a1abc0024009804a095c78e829108861f043e28f13001201343cc901710aa02cc30a841f0d261abc33182530c62353a2dac5b50bfe17ec67f45b59b5a180c67b4253986635a4720844518b507be30a81e58d5e2fd202bc1e51a2a07bc1298d0500ae2fa41fd85a10f1a405c789885b034e06a479185b5196e00842e081d50c26179466e405783ca34540f782530d561c1c0e981d5196e337411885c10bca2424309885300ae100c68447078e0e079468a81ef0d561bca383c1a70352023c010425383de079468a8c25034e06a40d282530d5607b43838189012e31d40d680210346233a383c1e504a6069c0d4802103a6075411981151151097e1ea81ec84a707bc26881e51a2a015428a851b126a097c66e87071a4a1c5c264825307ce0fbc4248d0884a724d4129881a8e2f34940c18be907f6235c2d04707926a06941858be907f616843c68f130ba6))) (q (q (ReplayFast.packedGroup 6 0x29c242859599e601940044485890a10161748c01014e1012242c2e91802012c01281a500ee1e2c7b481ed0823100438c8d4a85d307f463280a705d107f60fe8c0101c2147c05385150896018402a41fd81c2147c053851503fa3d6c00441fd814e07f4202c51f0a1a10e41f683f91a9636142e687c3002201520fec09d008e33cc0fe8ca9004a39043c580e5050234620feccf3008e097c720878b1ed21c646a584051d92080c17681fc880b17942f78d851b46100414c425f87da0fe41fb8d4b1b0a167c6bc41fd8f163da40d381a50e32352c035825f02f503960e890cf1d9208040fe80e50b3a053c3b742e980b60152163c3ed10990afe2de8610855714dc1b2872a83cb01b42cd41979d66264a0adc51f0a2a3d8a097c3ed08a104ae6798ca91a9634e46b285f107da3e6a073cbe9067e0d44073827717a6300412e851f0a1a1212073cbe901ce04ac60286a117e904ae318812f0be6039c34985c9001204ac5eb806317ba01945f2806717e200741a8833f0a1a065c76c822904e2198431183e7103a30340ad8f42832f018c5ee806517ca019c5f88bed05e2065c82e415b8e8e040c34840e7825e00240958bd700ce2fc40328be50be2018c5ee8bd317d201140088515068e0d3428d81e504ae039c5f0822917da0c3417882ab0d72056c5fc84c709362dd2155cbe517d23014141908e83cb04bc004812b17ae018c5ee806517ca019c5f88be9008a145428d815d180a1ae40ad8bf9098e126c07a8a0482b704bc0f083e702b5057614190bd0ee5056e097800902562f5c0318bdd00ca2f940338bf117d220744328c0d180a17d435c8808825f00240958bd700ce2fc40328be50be2018c5ee8bd317d200745fe812f050630145fa83eb103a30342fd815b0c6240bc60485bf0c49056e5fa8be917a6147c1a8833f0a1a09dc600843904ba1042097cbd700ca2fa45fe812f046e2f5c097806517ca01140338bf10be208043e587e102b630043e48f131e3a2f842ea801102ba093c19681f882bb2f5c0328be5008a019c5f885f104021f2c3f081e5055904be0328be5008a019c5f885f104021f2c3f0815b1802004407382aa825700240978bf100d62f745f4806d17ca0a041a380e106a20a7c095415b84ba1a94156412f81c20aba073c24f01cd04ae07081a5021606fc4ce40e784ae1cb45f040338b560082004c0090066075405a40a99e3a3ab43e0403380120d441a381a9034a02a40ad80330542041c0d381a90112008402bc091120d00ce0548057006604ac09782bf01cd056e054812f067e0d4409582710066002402b815d057e02a402b800902560cfc1a88271034a06a413e815b020d05760d281a904fa041c073815b82ba056c6598283199d056e12b815a82bb30841418c4082b700dc0ae40e78a3e1454286851b088a30bc4468d4704ae3c7435780b281530cfc1a8812b04e200cc004805700aa0d1c14f815b01521dc407382c704ae0c1c78e87c10fc200dc31480b50ba60ba434982b0860f31841408cee85d318c43308691124a1abc358875f1b290b1e6598281189d039e28f85150d721cc422540a980ae056c1a38351053e04bc19f812b04e2015428f81a30a2a0b1c48888d304ae02a465d8cb3189e014422780e70f3e1f3c3e28cb30e12331a163c009016b069c0d480b482b700240d381a9016a0d1c1a8829f00ae308460a8281022222ba097c51f0a2a0f2422583c9067e0d4409582710066002402b805502b6094c15f81a7035200dc01082c70de60ba412b812f012a22aa174c1a9034a331c3578093020e1a0c46042c7867e0d341f383eb07d23e1c6638d750916123412b8d8d19060ba41668912857f015400485c90c4e1ae47ca415b8792147c28a8c21183a056c61c840f03c211220adc3eb1c7e056a157c51f07923e82095c009034e06a40954217812607b2095c1d3006a0082019c12b034e06a47918c330012015c1a8833f04e2001412b803302bb0244097c1a7035224140104033834600cc0458c7f035a28b2095c1a703523c8c619800900ae0d440d3833f035209c40028257115602d601b8020805b0f241294009825e2fd40168d3f009a057402b8c33001204ac28f85150892112c157908319ce085c05a8004855f00b402b8009025601540cbc3e703c105760d381a91e4619ba097c12f083e015c004802d0256015428f8351034e0cfc28a81a91e4609c40ae412f834e06a409781971e462f8210bc21f04b5065e19f835103b609c40978bd300ae095c02a8009005a04ac2e481a7034606a410b8bdb04a61ae42f99061032e01043118021076224140a5832d045d085e016851f0a2a112419f835103b609c45e9805704ae0154004802d025617240d381a90c621ae42f990610cc2188c1d8840b07662fe40108925123e1ac423a8c110e5e30220f0c5c9042d04be02a8057001200b409585c9025e0f9c1f681e11a9e085e35c8f5c83c3147c28a8fe4825f015c004802d025604bc61781a7035207847918c1c83c3013402a85c900ae0d4419f81db005209c403b878b0f1e3da43f8821918821ae483081970e323082097c12f00ae085c19f835103b609c401681e1123a2c1c02083b510c20abc63c41e1867e0d440ed8271034e06a40f08021022a22aa0f0c33f06a2076c1388057004a00b40d1804107660eec51b8b09055e) (ReplayFast.packedGroup 6 0x3184652878d0f163c4c7b48f67039220642e38d891b2216d4208407b805201c402580770f1a1e2c7898ec91ece1dcc2c785c71b12208c6c68c6109161114209400f823201c402a81a30352003c16e8023005210dc03d42dd801e0f4408c82dd082e12ca16ec11907a20b7420bc03d03ed0b761e8800f082e069c0d48f23000a35a46868ce70b820b7220bc04500da019c686841719cd12ce673804b1a1a111420bcc5b20fe20c216ec04b082d003e08c803d001d0b1e4db8610801f046402a843707a20b7408c81a30352037412782c7001e204a163c0550352068c06e826d049e07dc65b8cb30d5e012c0ae8077199e1e2c7648831058d0b761e8811900aa068c0d48001004600a412f81f70d5e10dc06e824f04da32cc0ae82dd0c2e0b1e22282c687a30464038805507a212cc0118029004e10dc0d181a901ba09b463785d30d360f1c246841280f70374136807a896712cc8358d3e896700f42598f1300e2015428f81a30a2a143428d81a90ba610dc34d83c701ba104c245824f04da204c4468cd3009a178c2df80770b2e03a22ccc6af0d5512ce3c685a087a301540d181a91a12013412f80770f1a3c4c1e8843708bf00f406e43d180aa093c1368813196d097e0d181a904bd0bc628f81a30a2a143428d81a90252223216ec1a3035204a466742c7834606a40948c4e84bf008c0148cb7025310dc13680dc8233002412f82f100ca04641e881291842338c2288cf68253002417880650232097c1e8812900c601142f282c7004a009c6128c2f183612cc6208c1703de3e6c2df8c2905ba3112163c5e50012011403b878b1d92221416382831f6a3422163c5e51f6a353a094c009008a345461c8cef1b120094094411980120bc4032825f058e04646a38c3919de101601290828233097c1788405058e046402a86310012018c0328045003a0cfc28685990bc63ed47d28025100e174c6128c3309661fc435785fb090a3d0c795845e8b33097c00480451a1234fc3578598823300240318065008a09f407981191a8e338c2ce88848233002402283ab023230e467780250be2205a08cc009008a01c40d1859b0b3a221466e8c21192e1abc01289bb117e26444f78077046e104c3c5878f031a1f8463882ad02321c1a2cec74d0f9d166e6198ce7004a41fc44242c7858e35841f98d3e896730e460d8c21188e0fcc40e44058d260024178806300ca097c0228071034a16642028025004e30e460d8c21182e0fcc2f18f9b1852063420981ec880b0024022825f05e201943498599096610148418cee8b33351c6178d3f004a0fe44dc45958a2a0d1c1a6851b0ce21cbc31b44b38bc60fcc7da44858c621d1c35d8690882338e46c643d187a20fcc202c3ed1ac10f466a383f91a7d0bc612f8f0c840317ac3b98201051a315212fc071001201b412f82e9865e08da055cc5b194630cc67385a1004a027414080aa84bf0024038825f1a2a34341fc82f084bf0024033806d00e2097c18382e905e3019c1ec810f13690ba61fc82c999ce0a0462d425f868e0024033835100da0a7c038879880a7014c66e41538076054a115c2f7093a2dda0fec1710329054e2ea826d03e90396084800881c7004401880088067069c0d4803280ab01546b240ab81ca1e2a02bc5ef107d015628f851501c6112c0fe8055187a00f40718c6501560d440d3833f068e06a40fb806119e600841398d19053e054c140805683fb038c0558055187a0d4419f82730226054a0fbc1a7035207540368020833b3e4c7b340e39a3202ac6658055187a0d440d3833f035209cc0a98109180200a40718067033a00840ea8cf3088a22a46cc419d80aa00f461e40e380aa30f40d381a91a96038c67981d500ca00f401040e380aa30f41a880ab067e09cc0718153834606a401e80d481c702ac6658055187a04246008029156d02ae0d381a91e4602ac654819d1a3102ae0a9851f0a2a112c68c805b180202ac67981531a96038c0d2881d1b4616840f680ab19e6054c6a580e310ca36642fd85f1008a1e2c80b8ec91ed2216c10183d108220bb424b8d851e221abc30885bf1b3906760a98d4b01c602ac679806310ce31920a9c06b1952019c63280611802011407180ab19e60d441a381a502a6346414f828114e22b041ee8ac502ae12ca0a9cc651952038c0558cf300aa30f401d81531b0a17947cd8d391a320a0441886af0f961f3c3f09017055a01dc12780270e660b646434153995231946798351068e0d3420082291a320a7c69c830d05020bc459540e3815633cc840804502a630041f683f907ee097c6a58d851af232a40338fb318ca321c013819d045228e40718d38833b173c3f74153a1020f9c02a8c3d00760cfc1a680611a960fac1f48d851af208ac2e78fb3205a07dc095c18f05c902ae28f85151ebe015461e803b03a6069c0d4802080ab029c0fe8c65080a16540ce82e9180207f463280a70592361402a8025009601dc3c58f691d921e340fd81d10a3e143405384390346069403380631a9632a409583ab0be21a9c1e8822902ae054c53a8a1901561dd2164c2e9033a07f4632851f0a1a029c21c81a7035218247918f151c5a019c148c4f1082506761748c01004a07f45e8819d199612146c283f90b821664679804b1b7e01dc14882c88b3307f463280a700ca0152242c1fd18ca)) (q (ReplayFast.packedGroup 6 0x1c5225dc03d078d12ce02f8210894b07c413a448585aa0d5a22ec56f07361d4a229c63d200d114633c867b0b7111061218272887b0e14704443383ee3eb206fc28d01bd003e1f5800e857f179415f441787d610f2074c5e301d110461c28fa282a315440a8420b8b7e206a00ec5c700390216042820a87b3009c51c42d386e20b4a1e8c36f170d0f361fd8f3884a7156c1294219870208621a5c55f21290cce2af8eca863f14ec343431d8a5e3efa183c36d16a50bfe020831e85e30e3443b42dd8346200a168c36b036d039e2ea80e680bb175c02e42cd80863e32164c36d05a10abe2a58fd280db01b4424429580861cca06fc56f01be04c476685fb0e290a361c6904a84df158c277858684bf3c5434d827082f306e40bc80d884a70e1c3a0424b86e6051c37582e4843b081c7f042198aae21d2100c60109760f920fbc0c91c5107a61b881b683c310542a3865d087107263b38ef6836315b40adc0f91d85054626984a4826315bc1cd863682533b0c0f6411986960cec0f48272821f0a84152809f1c19040e2278fd500ce1122073c03b04da07e2072c42f08661482071c33306621f4204ec0290b8220ea03dc039036209bc7a6405d80823bea029c541082a1dda022c4b70e25007616681e6801f016421e400980aa003c00480e7008a007481d8bf0803b007415740458012003c03d80e700aa0114209869a808b003c0048bf517fa2fa4357801d17ae039c02a81a3035201140fb8be505021c243e584370fc2037412782ac808b00f4073401d801e002400e806717e201ec5fc806317ba126c0328be50be2145428d84c7008a2fa402a850d17ea0fa4432831d103a30144068c0d049617ec220827d090a160c60885751769007603d800f00122fe407385150a1a2fd42c28577034e06a401e8f2300420754081400980120074016c05b01c9007602a801d02b60f9c04e401d8012024c379400981c6015400e8009086e3eea00ec08700f60d4428a83470a3600b4004806100be016c02e829f098e007408781191a2a342464d8d1100a6193208cc07b005a00241a3805f06a2016c14f810f003a01841838053010a26d2029c05307d60fd46a1410f810a26c200ec02d001201540f08061003901ee087807b00c2101c0168008821f01ec1ff800f005a039a03dc00f00aa01ec087869b01cd043e03d80550a3e14547be809d8d36002203dc40d001e015407385d3007a10dc27883c680a70b24686401d8a3e145402d8452801f0154007801d07ce0784129800f00aa147c28a807b0012019c029844e80f700741f3802d8d36015200ec51f0a2a0464224811900aa003c00e802d0bf2075403d85c90c621ae421b85b902a2197a016c02d0232007403d8055013a076c178409d823200b4671804b013a007403d8055001e172465d802900ee1e2c76487731a9e18c435c85f30d3610dc32f81510b7234fc03d8055001e17240388515086e0f1c20584ed021e350a08cc1c90039043e2bb8103921a02ae197822e80a717dc2e486b907b2188a00ec10f00f6027401680090156014c022801d00aa003c2e48c2f004a01dc3c58ec91e1a019467187731a9e18c435c85f30cbe040c2dc410f80f6027401680090156014c02a800f0b921f0a055c0451a7e07dc03580670155014e20f8009013a01ec02a800f00e20d441a3811900a607dc033829f021e273c3e2877080a70024022802d013a003c02a8c2f03c2009403b878f0fe2014a08cc41f00120114016809d001e0154200840b185e350c01280770f161e3c76487f100a617cc786806500c6338c64f81191ab2097c4c08d5482331ac409840538432353a016c07b001e069c0d1802d004a009c08c866f182e0a5461485a10f223c9402990c70295014e0078119005a00940138c171f6630dc02685a10f163da482b8c470bea1e443db8ec900aa30cc00483c9013a11cc26d84df093615d460d8c4b00c601a412f805282330154007807b005a00a42e48119000a1a6c205843719860f1c23985770b4238ec3c8411980aa01ec0d181a9025100b6016811900aa003c2e486310d721fcc03d811900aa003c02680770f1a3c4c1e481510b92068c0d490831f6a163c100843701b9080602a8631049e09b47b38e4d196505462f986b90c6216dc10e8103820618c419f850d0b2a1d1c7a141198012003c1e486f31e1a018c032804d00ee1e2c7b4804d21060f3464b849b081633aa029c3c900a61dc422041038a3e14540818690813b0544007840b1a1a015404e8d090232013400785c9067e143468882010012309400e802508a201dc17f8d1d0f1e349431886b90be61fc412f8d291e8615d432f841f08b9097e28f8515090a040e081844a8403015403d809d1a12046402681a30352097c21b80dd049e09b465b80770f1a3c4c2e18f6682a3027468486f302330fb4686409d813a0f9c08c806718aa01ec0fb8cdd0096003c02a81e11a3a080414687cb200a40ec4c58c24813b04640338c5500f607dc0358c9b19ba012c0e88071034a072461285a1004a02743c6810f07c20f644f589a1116a05420e4c00f2076015208cc00f00aa40ec004407b802200f4004400f80aa046400783e70d35003e00781191a2a01540d381a30352174c01e84370d360f1c06e824f04da331c014807b19de07540fb80211a8e0114032806900ee) (q (ReplayFast.packedGroup 6 0x105458381d90b06159427584490a3e26022c1c4f5086e102c360437186ce072c08a832b073e0d0c3f8857106e204fc0f481f703ea26c4560437186ce072c08a832b073e0d0c3f8811301ea027c4d2815b20321d9c06e83710b063c2c7c789ea94b329b40e68aae93d729e42d7c1cd1465160e0ec85af0a3e160a1b8c1cb02260d9c195839f06861d9c26880e106f6056c3b18755028e1394278819105ca053436d83711377154c2aa855115490dc60f689eb06e215f422a8a591376222475e81c11521296652c81cd152526ee24189ba86e321144238ebd1d7e07045138483155d072e57e81cb0d061af41b8832b1daa26943d4815f15892c1e0a38a3989160b923b7c5530aaa26b2240c48105c9072e3b78371039628e2581c5130a3a113a57fc565098d2bf63b78a3695eb01ac1f2478f8032004406a45158c0a16e225dc4370975091e2dc82470a290b561b782d905a91b962d283e48cf704fc0cd4679809620f21b9c3730cf219ec2a3878f0bae1b941e2476f8ada0dc43b740d9803e005406c41d783a6075a56ac54b09690dc619583710d7a269416f8ac4814b12640524acb8a261474224444387f2110a09dc46b02752b1611b89bc83af075c13947e388de1f8a324c6050c912b061958ed5027e26047e34ab784b2095c6fa41798a96222c04f81788c37186c7854aa98b9a0f1217dc3811ea20bea51cced5146d0dc651c83711f8e3b52372c01706e61b9425a4a75839a26a2538c2f315a50dc61b88a399d6a0e3451bc9a9145b07344c9437180ce0dc409f81b31d6a0e341c58fd4840b08142624a2388aa27e250cc0930225281606380208573105483d844882770ae409d47e385721f8a4f5c5290a56149c52c49cf8a52149c4fd44898026004408344818912120222ec56b08ba0e6c14c8f48937f14a4295852514c126ee52a845514ad26d604a81128a3f00e428f49b18c4238b411c49af9ce63a141f98dd29343174c1df44bb8ba612ea242c061006a026216bc2d709090f460a181350201046608c832d07a1267e1f285af08e1262e22a880a9303066c0c884b909e91c0e2b88f368b5716bc2d286ec83b3074c0ec85aa8b6f2a842698a988b5716dc2d5870292e30bdc54549359be20984717492587ca112248fc5290a4e14945cc491d8aa22a823c8c50702491b3617286cd0b071e442c149138aa21282486c0f9209d24262ac81570381241e20a80cd1e511f567eb87d508212416048811291af03e43d148d3864a0e9a040c0811f5d233e2088eed08a5056e2b6838d02b523261038fc08f833bb43954313856a1f02107c16d041e0c4a460c36b1dbd0ca61c78328917f176437748bb827a06ca457c1831e9122ae00f801b020d22360a681c0905b0d74298882c896708442598069032122160cf81a1144521be2a4813d10dd21de1b48eda90330e9c1978ae68fd708f440c457582ae0be2194c3290fd515a62b4857490eb0e347a9486f81a206d2037c3e100dd1c5e0808717004121ae3008f7290d30cbc7f1484986fe0e1c5bd47c1847a0d6c3bc42318b4a1754118462990d618c4424451b8a362e8459086411781146e314863d0a3518a63e08b1c85bb15b40d18ee50a920b7420a8edd0c510d5e1bb83568cbf175432f46d18da21bba167c2b5059d072e28281ca8e8b0e043a282fa8fcb1f945bc40d7803e005406b48678eda3a72431c3891f7121861ea8412909b0d7c22946dd8dba213a424c5a50d2120fe1c68ee890770af4188483186d20e92326c6db09690e561ca864c904717dc2dc481d86760c4214bc6cd20a21c42051c297014520661be866d0aae267a406c33d073d0be61c0870105f20862403c5f909bd200e29b812d10dd00ae021802a8fe709dc1398409807610223f8c03b00720b823f7cb79178a1f963808bb48fa30e2c0e447cf8c4208e23e4c01900220362375c3730dd6150c25a47c583ea00d417047c3827e071c714477f884e1dfc7e747c18c862e723dfc4151e051ede81182a28f3f075c0ea82a083eb0b843c881f48e2b3fd413345ad8b5a1982152c715054915062a08f208147028c722479988de1482314c56d0c511e5e17287911eae1bb20e3c791038e0b823c8c2e10bb20b92118c2310472017c785478f8a8e194c25a4593871e164a3bac03d1fd91dc61c7876320511dbe1c68ec28ea31804388474d8ada3b3239ec38d1d691cce1c183851551164e3b185928e5b3f540088fbc8e2f059c44347158d1a421c14f42d584da06ea134c36f05aa09a21d1c38d0745145632585150b711c363b683a6862b1a3c18a86030a1909a613483568e0f222475c82188e071bb417146f387aa1b262b284488d73226c10c46b18bea1c42313c56d1e92189c761467f80be3c7a33bc2a5053e17fc338c05f210d19be2ab84108cc714cc210872a841b01a4106464d8e1a1d4a314c1011d85189e0b081008c4b195c13a45938cfe164a30bc6530e0511361ea844c8bdf05bc1ee84ca85a70d0c16945118a0a1442005c1670015098e31f823d04c5171e0b08ec4820304047f445938ad6164a2e1c4e508ce3fda173c4eb033107c60f8814305cd16d63aa8fce8b3b076c170459b9faa004472d459180d208522c7c56f1d99160e37682e48aeb05d47a4451f826a008228dc63f1625145620d85908a1b0a8415284df80ca421a26dc5a90b4a) (ReplayFast.packedGroup 6 0x2c420b821f1ac6359c35284608163105c1768007043e074c05885d90926352468586af08c102c600383cd08c618e45ce841705da001c10f8d490162342a231cb9d082e0bb400381d308c6176c2498d53136e130a058c9b70161124e39287230a29118e1768007043e1c9439181d31a92361c30285d50b7111864db8614882f0bb4003822717e60f363028b5285db001c1e487250a3a1c8c28985db1c9a11220ffc61501d2343c79a8d6a81d31abc34e8d1e808b1c8c39083cc800f089c0038be719be118c0228ce519d2039e1fc8b530bfa17a467c4045844e001c5f38ba119be118c67480e719fa16fc1f989b701d1001e11384630bca001c5f5841710a63b243848bd903fe0bb47b4804517f6124c5f9846107ea2fda230cb5305da12dc6078beb06a60d242fe82a1180e118414183db166512de39187210ea1124e390805907de415c3fe908d181d01162318227000e2e845f5841710a63b240228c0f2042061c5ef446197d60d4c1a487210542301c1418b4b0e022d020ffc1ff0d4e0a0c5ed8bf2808b01141768305201a2f7a022c7230e4201143c18bf30fda301a20bc007044e2e845f584630bca0f3c30785bf01ce302a1e7c6af17ed0f3630084b70e1d001e2318007079a0fcc02583ce879b001c764885308c617945d087230e3e2e1c16ccb53040616fc5e08d2307f23d12101c20307f218443578b768407343c6a085fd106e35aa003c04b08c6001c1fc83f303a3343c38487731ad635042228c5c81cf1c8c38f8b86800f118c5d087250a3a1c8c1aa85130a161c7c0e985db0406001c073886b1a4e082c5c38d2281cf001c0258d0b0da6348c13585db0e461c7c16d86f50926122c63b83cd1a25001e5a9804b10a63da40038d1f0bfa01f468540079a1e1a7442d901710aa1bf42ed804b0bca0744392851d06aa144c28581d305b20a541278077000e00940138c2718ee039c68d85bd0c5e105c323884f1a16107c435805d1a4e1b2c69142d985b2133463b42038096118c2f28ba104521dcc2308d6b0d5e080c16d82d91b5632342df80270b2f184415fc5971211080e02587730bb6179410182ed0e4a14741aa85130a161c840e982bf1b5e21ac6a885a1117f1e2c7b4908d0ff90afe02587730e1231ac5a987230e3e1be48108607195e019c15f8c43154a405c42d820b117d0afe02580e7013e366c79182bf0236216c646901709991186231804b17423bc45a985fb0bfa1c24391871f18b2355c8108ca108c2405c42d820b170e354a230c06300962a9403b8c31004e027c2308c7a917f22fc6d54b8785b622fa231cbe5174208a41138bff19e2012c68b87230e42358c5c38be91b1611146a4905d21060bb401280270f0630ec6428d93013e0bdc2318ca697d317ac14186a1211d2e1e28e851316062e1c2254be5974208a41138bff17ca17c62f88d4897cb2d4c5d0822919e2089c5ff8d1717ba17f414a8d8b05b2321401388a897c31a640ae4bdd96a617f46c5824f0096345c0ae86a11ac517c61f68d62886b17c402c87230e421c3c21a871090471c94391882297b711146034695804a009c60c45ed8bb61c8c38f8bda85772d4c2ed87250a3a0d54289850b03a621ac2fe82bb1b5e1a5400142bb96a617f45ee8d9b19f216f402582bb07ce0fec1848bd717a6122c64685ed1b552f7634a869d1acd28e651c830897b7122c3764bd79a8a2e1c6bf46b18e461c843584bd38bb60bfa5e8c35306920a841a7830f1ae2343c6748d311ad60bcc597c283165d2f3e1f58d5e978316fc6b64227844e2e861a48341073d2e762ee8b52973333a402c8d40970f17f45a947198e32342a5bdcd1f0d3a343a5bbc69d1a1617f468f4b538e4a1c8c0e985db0b7102c605884c31b3d2cae79a8f451ad51e5e1b68796964309647b34b1d84b237b2589c5d70dcd2c465888a0f0c8627da588c6410c7e27ea587c36b03652c2629d8efc960f3d240f64afd8ac60e347a44af5882a3c62204c2db08112b16350815c95830bb476486a6954b009403b49e9805201da484c04b00ed1ff62f88f9e8fe327bc22a89f68f3f116c4f44569871a15a23cbc76909b91b9e29c84e11d8119ee1d38659871e1db2324c3691e5d185e29589928ba30db43b386168b8f196437384b48b071c7411e87fd0821153618e86df1f210b561c381c084d3068c134850b05a9147e1bf890887470dac1d14351826e171a137c53904dd0076017801c867f0d440048639067e09da25ec55b0979120629e85d0821f1e7c087444786de3a8a21fc06b20390dce1ef8aca86e303e408941d789722bd20e5c1d50c91071e1958371154a0dcc35d81cb038e03bc07a836f03ae094428f819a86e7071c33d81cb06e21af40e38aa5088a104c07780f50d7610fc767819b028603741b983670b0510fe08a81ca838f0dc435e8aa5038e0cb411b89a505bd076619c8310838f0cac5528371088e10fc0e580ef01ea1aec2b881c706de075c0fb87671d6a09441a18347019a07642a6851f0f2d07661a483470686051c24041c7954a072c07780f506ce1d9c75a811506861fc40e38b07026a07640104aa58226072a4d8c019002203724c0ca5509ae29923f1c1350fc50dc60e583670ece0cac08a8113013e03d41b88ecf0336160e0ec851e86e30d9c0e5811506560e7c1a1811301ea027c3b3857106e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9439180e71aa631ec2df80271a161abc2cb820319ca215c42d8e4d0fc2405c6a882ad050a0f6413e8c5919420c0481240e783a6176c249811702ba039c66f415d96a617f407480070056045c0e985db0926144c28587250a3a0d5443580b105b6041c06085dd006a012c1358077202e216c16c4117800e041c166824f16a600d45f9821f0bfa2fac5ff80e9180e185408b40b1820e2d4c2ed80070e4a14741aa85130692142c1a781d302ba2fcc5f7849310d617f45f3830f181e0bcc058415d820e001c166824f16a6176c01a87250e4605742fc86051c9a35246858d5101d2105c79a415d820e001c166824f16a605742318d491a1633942f9804b158a35420aec10701822d4c2ee8035000e082c0a9815d1862342c6968ce5004a1abc305804b107a0a0c6ab85fb1aa105763048b530bba001c166824f0bb600d4392851d06aa144c28581d310d617f4074817502ba341c69e865f19c105760ae8cdf136e2caa0aec04b107a349c0ae8dae8417001c166824f16a6353468d8d3b19ea17f415d804b02ba366a083c3c90e4a1c8c2ed85e916a6041c1058beb079e1a845ff85f3180d082e08380c1006a001c10586af0d420bbc6cd8cf902a610141f142ef96a600d400385f31b0e33c40a984051875082e0608b530bba001c01a8d1b02a60bbc613410781822d4c003810707a2082c68d8d1702a617cc613812f1a3d082e01a8b53020e0f4406085dd000e082c2f985fb1b0e054c0ba8fb484170304003820b0182176c00382cd006a1c9439181d310ca366c6c585d91e2a195c56b43d1879217c45ff4107806a041c1e88beb17ce219460343d18c120f245a986070182001c01a8721009a0f442608077004a0f8c0a985d51a3513063c58ac1117d0f8e613886518850f460608007041733d467c8153025e308a083c60901822d4c00380350bf6041c026820b19ea054c0ba89b8841701345a985fb018209ac026803504162422135c6090bb600d4003802702ea054c0018c89107a0ae469d420b806a09aa0bac5db006a001c0128695057205d2083cb530bf6001c015803517ce303c02c883d17de0b6c6058e3f041503065a985dd0bb600d4003851d0a26074c31c80c106e6041c5ff86a30b7a0f445f984490bfe13045f343d197d60d4c1a484930bfa2f9c3608c0705421452083c007059a18e41a9834104ee138c1f18b53000e00ac021851d0a260d3c28c81d308961a3402d8109013e041c79183d10016049233acc53189a0bdc63644e3800e0b3431c8353068209dc56583e3800e0b342018485019a3c521b9c2c716a504ee2fd8aca818318e409d80c082eb30ec6118c490cf230aa09dcb530276087c2fe86c082772d4c2f885db0e46074c22886c0818303040388b530276118c1b985f1082605d21ebc49915c50dce35486971a2e17cc68f42c7843e17c209dc6a3027605d601a800715ad04ee30480c100e22d4c1eb8412818303043518b530bba00d42de82c68183001c1b98b5302ea17ec2ff813b07fe102c06080350e42352468b8cf11b261aa45768ae30e0241721b9c1750bb61c8c0e9845082eb04ec1ff8aca8277001c28e86391e2a0b342858439019a00d44f840c18c722d4c00382cd008600d428e85130692142c28c81d309c610e406680c109d60c2409d837302ea04a21b9c37316a504ee5a9800700560f8c25c813b1e4505d62fd84cf02ea018c346810689c73c542718e2c8b2f179435785968cbf0a0c30546478f8e06140c783108c331114094461584fa0a0c0f28be68c17012c40b42b18e4a1c7c32f409b81360ac22f8c5f3159517662ec8ae88bd33934565429b8e42361c14d80028bb318642dc45d590ca366a2d0c49910664152266c04d09990f9e39187210c060c0c38843cd8a260d2458342b9807e19d201ac3e71e2a00d4003851316a617cc15c42ed80962f8201ac3cd006a0bb42f88bfe879b00d417682279f022fdc1f98d40806b00d402d851305da14742254035800e0d041a78035044e00aa01ac3e7000e00d404c82ed06a60d041668f151bf218ac1e685a11a820fbc6b145a187ea0fa46a443cd9a8a2f3c6bb42ed87ce0f3417684c3000e12141e4872506a614741aa83410a260d24285834f0a32074c16685db00562d4c2878f15092621ac2fe81471bf221b4113849507522f441fa80e91a262f5c676851585062b1a113d027044d130e0038485043e0d4c1a0834903a60b342ed802b16a6143c78a81f7092617f40a380cd1bf233c46c58c851876345c15082831ac61a840d68a3c879b0f34231c21f03a6176c2498cf1000e2f7416643cd87f20fec1e681d30bb62d4c24985fd19d235ac5a985dd08c6183c25bc69f1a1d118e02588531d920f240e843cd87ce1c9428e83550a26142c0e985bb092621ac674800706920d3c015830917820b6c245830f1a6629c46c042ed843e0f9c0038bff059a3c5417685bd0c16300c32b8ae885db074c2ed8b530bfa301c289850b0e4a14741aa886b181e087c5ff8bf707ce0c242398b530bba001c01582c307ea1a745fd848b18161b2c370887320cd02c66038be706a60d2415080b117d5089e0c5812a843f074c2e7882281630a0c55f4007800e0f3405882ed000e087c1138bf31a920fe46a044179072215a058c0b105da105c6a044618d4a359a20bc0b11a1e074c00384930baa) (ReplayFast.packedGroup 6 0x304c0148813057e340c0ea84930ba60f8a15fc00719b636dc6cb85c1103600a415f45dd83060e821e6c5dd05330e8439287230b9a16e44a7907b045a0f3203ac51306920a6458380451b0601d41e6cc1307ee35ca03ac3a1079a01d46cb43cd808a360c2ed829907990276003809d19b517766cb85db87ea35ca2ecc5f90b9a16e21d0c34106920e822eac5a50e1d10d62fd84348b7f047c76e83391d6102a612b80a88b7b02ec50245a1818621f22c1c825102914562a984e388b6133613e84108987142c289858889830d940d744bf8ade121220bc389082d0c861908f26896f154c208448d871621b2242c75f0d85118e3ac8fce882f0c84441440f870a160a151c0fb054510361c4881d1e5d098613082571cb11016320843c87ff024c08a43e39b52096469543db800e001412c8d0e86e70d4c1b943d9871a07221ebc3250db10f4e1a18eb487a30da441f41ef81ee07ba1e7c7c120210ea619782ee86e7001c13942f38eda2662177c36b073d0b6e1c7875f1ded0b663f884590f3d0b363298b34858f0ddc32a84be85771d9c32a903283770de40dd428586ce0a1215cc39b20950ade2a48a7285630cac1d3429b8126066a142c2b706420b9213ecf3f0af904ae09581ec84d71d942c642698aba131a127c38b1efd087e2e28b2084170da4838420384ae37da0ffc5670a4107be1cb8ec283c7157c29040778a6e3d841554047808e0fe403b419d809a00a40ce41758b8218420acc5c50dfa3c4c32281e30e4e0b0c377413b86d62662095c5630b0d045e1b1863f0a521caa083cf3d0929039e0e68a6881830304073810707ea38740df8e00820f386c0df8dfe81cf0fa41f58672818303040df8e051c060fbc6fe40c19c4238641f78e1e816320bc2be409b8a72161201ac3a7073e0db43b640278a7a1e5a003c1d30a32144c3918725000e00d416685db00562d4c16180270136357c0588d31018211cc7168d0f06e6358c07386051c9a180c6a08d6b1e6235c4262869f07ad039e392851d06aa144c2858ce901ce143c4358bf707a635c2073cce91a822e6484b86891ae217ec6b540c1804e026c6af8b53006a03046b1821f0bea17e407340c1804e026c6af8b53006a03046b585fd0bfe17ec073cd41173241546b840c1804e02c4698800700560b0c01a866b03fe1cfc42c40b18136009c6af80070056176c285851905b60ae46b68495190211d4570409b8136009c0588d628137026c003802b06820d3c2058fb3147102c601385ed1ada16fc04d802716a61774003802b0bb600d41a0834f0db60b945e9848d1a823ddc5fb804d1fb1026e0138b530bba001c01585db006a1c9439182db013639340588d6d1ad616fc06084b70c190306013800700560b6c6b680b116a6026c3018d710b7e1b2c3028d410bb60ae464082c3006a215442d8873202e1b842398f77099a2fda058cb53013617e4058409b804e2d4c04d82c71ac5026e04d8027000e35c401582db1ada1b2c67482c3006a16fc0ac885510a621cc370847306120ffc71e8d408163009c6b1409b800e00ac16d8b530bf617d43008027006a343c6a08d6d19d2358c6b585bf03dd009e003802b06820d3c01380e70136409c246812a81372d4c04d86010275026e5a98007006a144c28c809b15ca2b641ed84c48137026c0738007004e03042ed80350e46074c56c817508060ec4083811708a20ac204dc00701620b3412780351a261abc04d417582a619ac0138007006a100c2428b0302bb03e40f641538cd62b2a08bcd4d0932000a073c0270bb61c94391850f0bd2039a083cd511b5e12646bf40e78bb6009c2878acb1c5a176c0138f770162030400382cd01ce35ec68986570d5e2ba2073c5130bb6009c2878f770a322d4c2fd84c51c5a02c40608007059a00d41a48721069e039c0a9811705720c3c0ae86af15d22b945698af10cae1c0400140e78bb6009c2878b530bf638b405880c10bba001c01582c3059a00d439181d3020e0ea40ae845101cd054e28985db004e143c7bb8519098a38b405880c1000e0b34391871f08ea1bb40a9415d9a16341c66f90971a4d045e63d8c771912045c64741539aa6367c6918db3022f195c35783d6820f041c6cf8d230cae039a083c5bf020e1abc073860d0cae214c6a68cf500063da402c9056820f342c66f8d2700b21b2c82b88050dc1039e3578ade8163009c0608b53000e00ac2ed82cd0a260d2428585190162039c207840d1b0e35246bb81531876041c1d482b904d2363c24a8c851c5a11d432b811702ba17ec6c984c5093206b452d415d99e2345c1a983490542362c35082831671045e39287230bd1041e01380e7081e345c2068d77016235245a985db006a1c943918d37020e17a467840e7804e02c40608b53000e00ac166803506920d3c78a830901ce045c6a68d491a1634b432b85f30bea17e46a88d57061e339435082f316d5045e0a3847305860d04289834f0a320b9481381170bea18ac2628657053632242d08d7a822f34dc68b8c851aee041c67886030b42364a083d09710ca364c2fd8d8a81cf0c2478a8027000e176c28c83a90572063c14940b18806130a013c5db000e041c05882b9022e039c2318b530bba00d46a48c7b0be617e40138d0b1aa2197c67240e7822e001c2ed80b1057200ac16d810716a61774166824f006a)) (q (ReplayFast.packedGroup 6 0x5d45f588551e2600a40f385d70ba6348c68d86c10c5e2e344a686dc805f144c1a4858b160d00961a4834f1a2e343c01183f907ea18145f58d131606088432384de8047345c68783eb1a15000639183490a161c7c28c8001006e008c2e98f870312063c24a8eb50ddd008e00080230a260d24457402383da000428e85131eca005c0008023065e00dc28e85130692142c1a785190306062404c8125031e22bc01284390b7a042406088ea804b142c28c8cbe8047008c05287230682144c3908519005e060c0c7804d009e015c0128b030c661324797878280af33a41fa8cec809f144c28c830b099201b2026c50b0a2616146b18d871aee09642bb8ab8805f008c0528353069208840178d631b0e33c412c86a9009a11143608d8b054201d2026cd631b0e1aa42e2825919e2318c1408051055a1f7c3ee8f13219e3dbc7b3402f844200bc67483f5031e33b2017c023044202941a98349069e009414f8b030c6600bc57d828118ba0fd462f804509720c5c33a8b04805f027412c83f518ce35ec140870909721f2c0278caa804b0d4c1a484450d820a84017802501d21182017c5130692042403940258a3a142c21c802f162a2be41418d9b1ad610846214023800e0014664800f07ea063c662400f8a260d240c18b068003005c0078007004a015c0548001000a21fc6648ccd17c632f402685e700463852000c0b3044e04bc42a88531e263da44098001005201f45f9412f9e8a359c6a086a50bc605d2059cd631b0e2ffc6a485c507da0672054c0a50e4a1c7c2e986610d762b2a02bc0a5000e1c9438f80570ba61a6c33086930d7602a40028be3197a307c0978cd08153095c61d8bd50d5630c202bc007013a02cc02b8ccd1b0e16646a64057816600bc01e800704b21aa46648cbd009a3852012c017001e001c0128057016602a466482591b0d02ce0038be304b2300a054c00f002e009402b809d0d5e0fe405489ef02ba044a054c51306921864360409d87b6359a02bc0250792001c04e80a9000a359c5fb85c100521a9402b88128153027400380a5004a1abc0548067088a1b0455d89c70466181407d83231e1502a605281131391027601280071992358c6c38bff0d52171401480b31ecd00be003809d005e333204ec25904ae30fa02bc7bd1e263b2442a809d00ae1784307409d80960742012c0a5000e1c94391871f0ba61a6c33086670d261aec0e5823302a600940028c351ad633a414180a8804b0d4c1a482a1004a001c5f38cb519f2110c6114025800e17940ac809d17c6334460f83f905060094305409d8b82095c04e8bd482b32ad455983f90506301a0a9c00719922ffc61d8d8b19e2095c2d840a5800e0d4c1a082710d360dca04ec3f90052165a039c8af1fa9015e6b883e719d1005e3928723002e07542ec402f84ba307a00bc00f0e4a0d4c1a48721013a00bc00b40498692144c094402f8bee111435e829f0d21005e83d8049000e0d4c1a085130692142c38f8721045a005c150827300ae01cc6038d7f1ad6366c01783f70d5224640a98b0a80e7001c0ac8073198a33b45fd80a51af50566003800519d2359c12c82830d320562039c0070d4201cc5f38be318060a0c12c815995f224440a94073800e0fdc0398cf5199a0a0c2f5804b0fea27a2039c0730b9a208a039c007123224b412c82831969015e1168d131a1e347c5f58d1b07ee1a5c4a78153171501260038353069201142cf907b045a0a840248cdf1972349c64e805717d501261a783490b3e0c5c3918187045633a467c8c9917ce1a84024802900e61e342e6873105fe3c4c35f8c7319ea0074317825902b233f2115c2bf045636bc14c8c0e857f167c6578bdf053300a4454422b8456301c02bc02900ad08ae17b8b2e830f0d3c1a48317000e33440028cb519ae325414186a105ee24ac59681538c3e208a052c25905d90276007851d0a26112402cc5cd05d500be0038cd104b2366a00bc6bf0b0a1db2007c00f1b2e005c1d085130a3200bc2fa86b100b20c142638153103d00be01780171ab6144c28c809d098a133c0c280a482a7005c6ad802f001e054c6cb409d813a00bc572800f1b2e005c6ad8153874208b4052cc1307da35ca04ec00f1b2e005c6ad83a1092e01646db8499093e360c0c38cb080b31c8c39085f50e1d00be0078d970e4a1c8c0178db10be6173414c402f802e054a007c0171ab6001c66d85c1005e360c1f7800f014a36da007c3a107ce340c00b8d5b00b236c40038cdb0b82003c6b94059802e356c0178d830e46144c390851900b2340c42080171ab600bc6c183ef0a2614646db84c50f2501661f7800719b6170402c809d1b6e206c81f9056813b0fbc21a407585062be2017c0171ab600bc04e8c12805f063c1d040178e4a1c8c1158d83005e365c2fb85cd1f5216e4421801709ca0f12017c0751b6e001c66d85c10bc20afc648802f1e2621546b9860f0d5e34aa15fc22b1b0606341d0402f800e336c01787230e3e079c00e82c31fd636d214cc94f0b7108ae14c85f71b2e176c03a82990c0a17dc1158d03057e1774609422b9b6e340c268851306920d3c28c8cb109920c5c115429989a201d46db800719b6144c28c82991b2e17041e6881b10a63b241f18cb1099240840368d0287c701d46db82991b2e001c66d85c1079a206c42a8f130bba) (ReplayFast.packedGroup 6 0x22f2299c71d0aae13b2263c15b11e9125629684250b0611e203bc4e900ed0e86168895480ef15741d08076890f131c47f4485875a14cc7b08fce80ef15747e58077090e09ac4ae88e9090a13244c2448584b2254c22b8fa70909121e2c6876b0eca25ea03bc0770b1a1dac4bb40778aba3f2c24a85bb00ee121a264c53d0ed2161a03bcfcb04b21324463815b2002163447a81ed12021d5403b44c98e3a156c228889b0f720e1c2ad855d1eb2163428387550e82404437c866b09923aac42f44878b761c7412c83af075a236c46e88a508ae056c80088cd11ce156c31e84868b77067c0d088a502b6233224ac5230b0e1da424a88e70a6a256a276c3af075613b222ec7a3088a11722dcc3af0b630c742d0c6df1ef5167e26a896a8b3311447194597951a25fa2c5c96312d6155c38e8259075e0eac1d689430e021284415879b0f0211e40cf812711ca27b4438458587820efc00886e48ad30c6c23c454f875e0eb429684d50846160c23b454d8266101a28ec71d075e0eb42ab89db043112161d6848480ef18f41d6845700ed146647f88d7118d13e628380e884b3231c0ad825889db114441584a2896f22443fc842a84b323fc25b853d04b112a61d783ab0e0212a2273c3d5216a1bca263c55b130512de279843112fe13cc7e5855f096e1464263851d0e3613cc0d083af075a161427685230a7e1eb43c084f91112226c273835f06ca236447088e92032104446a44e789ce114c4b0451d89e609aa263c4f30b1a1d94279854f0b0a142428385590ab616344b783d51ff61bcc3bd84c701f605c47494519896e13cc2af8f5909da1634291853f0a32156c3b288ca8a331c6c0d083af075a1eb444484f9114a0d9422988c289f3255446e836509cf1c6c1d783ad0a5e1eb444484b992ee114c4ac410d8126043225bc4f31f4d125629b853311b9124e31e82aa890b18f403b44818eca161a234c9b30a05118636d802688a30eb41d7878088972e1426c8ba880cf019c4214261956e0982224c1330869110e5b08bab0dbe2f0a082c39106460412220c5530aaa2a72006c56d082a1524080844106920d047a4800d1d6111060d185bf0a4104a61b5812882f30de40bc4075871e0db42a380748157157c3d04075815601d214cc0ab05310a7e055829e855b02ac156409d81560272043c0ab010d0136055804c80e702ac039408f8156023a0a9c0ab02a504be055812e886b02ac2d0442d815616f2006c0ab001910860558568883702ac41142478156091a203c0ab0e2d002e055800a87cf02ac3134101815604021f1c0ab0c9502d605580b487b702ac7834139815604e21e6c0ab1f390f26055842c804302ac01041b5836606d419c83bd8a0a3d221d0c53f0b090dce20387a886af0e14763435389de026a1a7ceb905ed0cde2948dfb06390c9e15a877883d707ac22043218e960ef40194317883a1d2a18ac46915e90c2e321877e860b0de456a41c5864a1c4a03ec1c50386141403e42ff824e06ba130c2611bdd015e269805685f30e4446442638552098a17bc75b096d06761cc819c85e30e2419042ed8a8e171a16ac55b05a9045e3ae811685bb0db424042d786b61faa15fc3990629091e228824684631724118426386c6098a003c00705ad0ab60298f0d0352069c1f083bb00410a7e2b3829986da0e3c03ac75f00ea1212141c3770cba37aa140c0cd0c4909fe38f835684b313cc7ac4257856a15d2119c6330de108b6279858c8457139c7ac42278eb20862112c0a7105908860a684a283cf154c3a141bb8a9606ea0ebceb90f4a09fc3a141d58eae10420e9c23d1ed5073e31d885c8157073c055890e83a303dc14f41cf921e024446240ab83aa074c05541cb829a0be20dcc339061906763408752830f2c444e089c70c7a272a0bac56507aa1bc20aec0f9110d05661cb80f7038501d603a8636825f0dac29f8337025e3ac20a9c70b0e0a16e2097cafd013a0bc2094c38d05b903a61ea8afe818315843b2838f0c6d02ce07d8904815302440cd40a58a7e3922047c68b0d0a16e2043c08f010e008204ec09f0072003204ccec300fb0ce40dc40758bf613e477940738c6217f42dc405788ca1544251404f8a761622026c16302da16f2025c56b08361a142274049807a12ec1e385d70969011e7c3831e808b1194017c52f0a99009601b83c080473c7c1888210802f3bb4129400f8bf2089433840019742001c0008045001e170465c400f801e00040128017004600bc0228cdf008e216c80b804b000e27a465c40478bca2dec308400f801e00045f5400f805e003a022c0170002345a017c0170002345c0128001002e008c0038cdf1a1e32e42f280e907f20fd42e0860f17d6344c42a90271e26348c00e818d18ed008e2898349069e345c66f8d0f005e008c1fa84450bfa344c62b804503ae3b0c6938317193a06fc4b8402f9a2e337c0038cb90b82179430988531ed201242228718804b000400b80250a260d2468b8d0f005e011c09483f9031e2faa023c5130692111416f802306022c1a017c7230e4a39342dd802f04b60c9c16f402f9a1e344c1fa851d0a26315c023802f0895011e1fa8007197208845f58029008e405c42d881b07ce349a012c001002e00945bd8d16804b005c0008acb000e32e40e78d1f1a2e177c2e0802503aa1c7c249802f0442))) (q (q (ReplayFast.packedGroup 6 0x23fc0d0830486373f3414fc0cb00910a660a682d484df0ebc1d6852f063609661d7852f08f10886472822104b225fc4c1854b053d096602b896a815f152c0574221930601dc294871b0a3206842aa8451108e231c110857d02d23bbc4bb845912b108863ae897702d30e3c3b18ef8815f15ac14c405791ca231c168805680fb0d44075800b0385015e1e483290092009c02b852309ee13ec48f8ed507fa25d202bc027075e0eac0578127027a04cc02b890112ea2594075816908f21e8c4a28821130a20a4380891280af02bc099813d024e0ebc1d6871b04b211e4410882710521fe402b80a7019201f447a822111d901f605b80eb0016221a02bc13f026604f4013805711f624cc03e833502fe1d541d14057826604f41d58057029a23fc03ec0eb00f90966013895f11ee03ac0b487a3128209644b3870104dd02be58780c3016e23fc00580ae86530f24194804912fd0ca62ac81a1075e0eb438d83291daa07dc29187ad0b3213b444486f9029a055c20b82b1127e16d448b43298e4e1c6c2ac81a107fa247c276815708ba0ca449b445da07a25021fec02712be0ca449943c99dde231a075c0f101d505a60b4817701d703ac01043bd871a0f9a19ac52f0b710ca638d83af075a14bc36f8468860b0ebc1d685250ad10a16005905282ef03c40bb426f8aa20ebc1d589130b321e1419a8b88835706ac57a425992ca1d644b342218c8610aa0d5c46b020104e609c873880930de42a580490376010402e83c70ba60c12095c0610dca143a057c38d077a38aa052c525075e222c5878901024e1d6423c879d0af901de013897280e3414c4458a8d013a1e8a013c077004e01c4052896f2006237a052c0a500e2009c0d5850304de02bc474853f092238ac05381270b7e0ebc1d68494815f400c28183c900e206ac137825911b6239c584859311ba238431e854f0dbe290c46c40a580e2009c0d5826f04b2134405784d512a6029446d40af80e2009c0d5807712de029446f407184de01dc12c80711296167c0388077004e25bc1e4896d04de14c40d58503075e0eb4584859312ae25a431e8423121620541948825126204b423c4071804e01c4057812b0ab208840ab8947071205341378531033e06ac192828b20720cec4c2858b062108861378531033e0ebc1d584a309da20ac38d879b130a118423b412b8ab209bc298819f075e0eac1e480c10df212842cc882b0e361e6c23c8a43025a24e2057c26f04b213544a840718356096405788f300e213442c640af84de009c0d5850309aa01c448183c912022c242c988f511fa18f42a786df148623ba038c02700e2056c465407184de0eac57e814d0ac614c412c83af0182117437c84a710561e6c23c81ab0a0609bc23982590756162429d81ad13da37ca013c26f075e1c742e28557004e067c29885bd104201c405784d50a66166423c8477029a1c04093812d0db62bf4478828511dd02be2ab871d08a220ac12c88f315fa05342548da7127901c612c81bd03da009c2e2826f0a62067c2de8821101e140c1d783ab09aa0ff4299847900e20534093812d03220cac49b402783562c2424385c50aae06ac281826f04b2009c09580af1292237426a853f025e160a057c4870b8a155c1378259075e02bc0d0851d102220544148825044214fc0978e2b11e6049c26a8478844309bc12c83af0756236c46684d504422bf228ec1ab0a060eb421184250c86029c24888d110ee2332057c4870b8a06ac28183ad0b7a204421184250c72190c053849111a20da4057883082570eb44ad88e7092204bc0538901084a06842de8810804f17140d5850304de096429e802709a213540954027804e1b6c16486390aae09bc1d783ab075a11dc4108827105216f43fc84a30342108c0a68afd11e9121e0d5826f0a5a2c244ac41ab80ee25ac0d588e50b0e155c38e876b0ed21d54137819f0a6214742de84511286222444d897f12ee0754400892f07ae249a0d5c765035614fc0978e2b024e260c2e2848704de1704297871b04b20ebc1d6895111fe13540d085688a0709bc281852f0b7617063b4897e8b77140c2918efc8a07140c3b289830ed61da43aa807712d609bc03b82590b76167c4a845bb8aae1c74137825912a225fc4bb85b908ae24dc46389591dde16ec29985990a3a053437c84171285140e12c89510a063bf22c1c26f075e0eac715836b024e0a2c23c8821105216f425081a10e0223c2281c58d09a2140c2c1458b8e361be42cc45838a76160c29f85bb0a7a1634268858b12ba256c060871b0df2166445b8559098d162e29d85830a7e16ec29e858d09a2115c4c180c1071e164c37c8979118606c438d88fd0ab216622c1c07712de255c22b859312d1140e29f853b0b7601dc28185570ab6160c47c45038b820534472826f075e0eb438e8503104a11e409685c50b321be4137847300ee162c20b89368b8b01dc4b545c180ee14cc4b545bd875e0eb438e85570f5909be13789630b7a260a2dfcb0912b916f629c8ffc8b330ebc1d585988b0f1d944c1426f84de12e6168896284df09bc472448780ee155c2ad88df025e23e2137c26f0e76258c243853909de2b440cf871d075e0eb43aa87690ed625fc29b83650f56224c7e584b884df01dc57e8da7029a258c4b5894304de155c25487550f0a227410c458382b6) (ReplayFast.packedGroup 6 0x9620e7c36f1f6d038e0ad80e28257100c09540078db2090c1c5833f06d2001a0ddc0bd1381026638e8098823b031478a8274813308f41b0819f056a073a01fcec3068a047404c403b83f200fc01d81ba80e73f74039415f87c6025c310815f05210f8e04b862105d108160af820515fd0f262fb84c4875f28543ad8a0c840b057c10243ad86d2218a12fcf1504be09ca1d5caab0eb62ac21d1caf10eb22bba1cac0bf0729086e12183691f92093c35d821b04e509c61ed819a800f001c13841ff8e4207fa1d0c5cd1ed908de1ef85f30d91016e032805b046d0e6e2d28ee68733395c1098e890d3e3a3a109c6990d4a3a2a108c5cb04e908360af90251e2e0844109820c872b13ac074433594aa136452f42fd834e1e6214bc0370082064a13fc4130b9a0f1a0cec9ff14261b7c4ef411d8a123c3a06fc6cf099d02fe0b78296817b091c0e6899301be02f43aa8e9c817b0dd406f8571033a3a7482183d7017e0f5c80c86d90716033c12181a3151a222c13f813302fe063408e80bd00420f8426540bf817e1db20e0c6df150d06760758a1301be0dd40ce8a1501be40641ba81b7051a06744ff876f13520704444831d13bd07061c383d706ea410c36c838b04863af475c825320221be43358fc9091a1434070860503820534265818d1f8e38aa123c28d135107ae22a8f4a833b090c2b383990d0206741ca87050e1614341f181eb048d0a5e0b2802081bf0bf42bc857b0eaa034c1ba82d1019e0a2c19a83510a962a3444582a714a6137459a8133017a0a5c1d38639004206342f780de86a3284c3ae8a0c869f2abc3ae8aaa866b03ac1058329942a1d64509430595621d6455742fd86ea0b44067830501a60bf418ac2d100910bf64eb82d113fe0bf418a832914290cc676889f886530e3c1d489bc862b277c509831d11120d3c50642fd85a227fc4eb828d13520e0c10582fd142a284c14689a90706155406989df063a222475c8221144607b2110c4eb04410bf650a89df05fa284a182ced5054e04fc19587e31c52141c28280bd004205bc0c88061099e0f4c36642fd8aa60c7419b888909a2136475c822103d90afe15f8a170eba284215fc7590eb6283a07ed04b0686413c0b580fd080e153482341df951a0e9c2af818d0991077600d83e4804f07740ef802685770cbc57240bf848602fa142c5a90e9d015e390856f062a015a13ccff5106906ae776831c817f1a3c15f848c804f06ac013400d8ada21bc2a4800d110e02fc04c426f871a033c1f34259827e0652067c13d019e2c3a06ac0d5008d04960928020846708cc1a54027804e168a0d5c0270ef905e623f8af482630e2c1b4824305fa1b62094c7651611037e4d08e8681470e6c38f81a506da12fc3af80df0146424c09840f187120c8c17740eb8a960aea071c38d0e3e15b409481791d8502fe05f800a81a31d9437b407d8ed604ea03bc4351175009e0138077039a23fc0ad88c680af0ee41dd808f03564252013c02712e6239402b897f00fa0a7c46340a5817e0344010408787c22bfa03ec0571f9a25fa02bc057010e0b4407585770af215cc294871b075e0eb405280e30c7a09e403e87ad1022109405380f080fb15cc2bc857704f214a40718639014a107c0d0807d04b2260c0d0807d0af209bc01e80bd060a0a1447b43058a5215e419887290aee0c7423a8937027e31f212cc921125223b426982b9124503c68248e2904b203c482489210416258213cc52901c618e4052841f0e360ebc1d6888911221eb43fc8425014e4124714825904df4124716826e84b3259c49d8259125109be7149049034214a413c826f11da23bc12cc3751fde0962137c39b209609ba13cd049124223dc1ba827920a606cc122813d00150ade01e8fc284b30ebc36f831d1ef211f2075c26f13060ae4075855511fd03ae15c89630a521c6c1d783ad11fe25640d085491e8e1eb47158937104203aa043c057010e0962137c96b09a6258a12cc96b09a612e203ecf09036e412445688ed06760ce406180b700f903ae09386df08f9038e1d783ad08461fe444880e30e55021e168805709a2258c26c825902d6412c075837b010e09bc1ea88b484df1d642a984cb0df21d0444d8ebf063a22ca043d04f02d604fc71487e30326027c043895084b3154c294871b075e0eb413782591e8e38a405388a703421eb42bb8811084a22da137c4d1056e096613787590aa614a438d83af075a1eb412c42b7827e1f8c714843502de01fc0c9426f834223fa12cc88901e30c7449b40eb81e2413c09e813301d508863a087430df219ac27340a58c861212006c0fd0019015e02b88e5044201dc182896b118e09641b58759014a14a41d683af0aa61c740d087811136404433587ad108a15f444482b71d6206cc28480c912b2118c22a86f3123503c60b5904b209e06d41a1833901e23ac43c8843484b3049c29485530e3a0ebc1d68eef014a06843d6826f11120e842318eef00ba01042e18eef078e38b449085d3019209d2052c529075a3bbc0528b0f014e03240618258814b3bbc29483ad014a029c01c80c904b302dc21088f511da190c25b8462814b3bbc2638ee30a8a049c3ac85530e3a0eac0ad88f7014a09641378455104a0cc40f6888f07aa198c616430591ca165c02b896b04421c7403b8553024e23940a0828d12c6)) (q (ReplayFast.packedGroup 6 0x6ec52b832b086a27e20ddc1cd0fc606ec158856f038e03d4077854883773d1c4c9404b839a402c0258a5706560a9c21a81ba8097012c26ac32b0ae21c32025c04b1e8e28b20ddc9f713f626340dd84d504f115be089811100fe10b22b5c76d056115a65d684d9171510d63f1813f1c5202dc0618435017e01fc0c8434d8a1e26a4548832b0fc60d9c1a685688a6313940a385308ad30cac2b8900b0e1a012e1b3832b0e3e012a26ec6b7022d12be04484dc869b0ac41cf8345038e022403f8021085a1942170c4eb0ad1012e20a87e30a8e012c07a80ef0042050c04480430322066c170834d095d15a6296809307fe044c04ec09d033109e611e82a904f2045a133c88911221e943eb82b30b3a099a127c06f049d156e5cb84d91701153e5d984d917250a0606683ff05011536294852b145114962958525143d15260448020894f18fc1b184a687670d8432080ad08d105d60ba80f5011f03bc1d9404b8aca1c7c2a3804b011d14ce2b290408a3b0c2c59440dd8eba037222ec45d13a10ece1d980208617143c28e8a81039a28fc4eb8eef027e2c3c0fb85430a662cdc0538afb168e116418545458a52045c22d8dfa8a873ad41a1832b074e0d9c28687c28a671d54158453187263b3a296c4eb053514762878b49054e2a040e68a3e8a3310b408a447d88fa2d5a287c15b0e7a277a203c76d05150b0636b82c08673169478541ad835a383a0d8c2a90a1d05762698a5e81f31c044f2407785ee29a2029c0530762000201fc0f90ada06c40ae833902c2059c21a8077007e101a287c5530cda190435a428186120a02286c091038d142648680f90ada05740b081670de210b484a810d0c6513ee58c84d91619139e36d8476898f14ac2928a5e894b1c0410c879502a11246501821913c511b6015828085f71c0417d427189ca09c21f7c0ed12090b1629b871b06b602b41f78fcf1112224c3d287890589100e02682bd08590fbe32180ad0e2a3f3a0fec4e503f90496044818902490a16142847086ef1f5c448880085c7058c41d42a5802a00440bd42879baa26bc1f78dc884db01041e1424f848a0082106c0c50949008e011830c82a7054c114815303c2206412781531d6a111c573406f8fc601bc03f83cc80df02e43f180bf041a01bc1e641f186ee1cbc0f882e305ca09b409a8245004201fc273424f82a60ddc797828700bf090c1c5904301f6093c152805f02250a1e20180a70eaa14241438bbf02b6054c1bb8f2f09f6131c5b08b45154e0d74336901b08da226c11d87b1092220b45d544918a861242143cbbf02a613ec2018091065e056c053875506ee3cbc5bc84c7173e2d845a28aa706ba14d415a866d0ab6406c236889b11421ec43dd882d035e2eac093819b032213940a687e505aa0a1c3a2450982a60ddc797865b04da2b9c19780910365100e5b68ae684531d9c1d384030451078606681e08a0b1d9c158450383220e4e04887c482ef1a0c151415382ee054a0dcc33b03710af615e81371d89070e17e842c82ef21a45734173872605dc0e181730221054e0a98bbe89f70b6c5e2415382a60db48218ae682a7054c57344a3812613c40cd4153865e0db43e68755107e0c1c0488bc5163e2d140a98aa688db1c745538b79034240441c38ff888670c4c44d43e1847a0aa4219437581223b4a132c36104c9028e05187a282e705cc21641ff822a02042164153855208f4251408f882a0bf42b28f8b0de201cc1f083748097159c2a3871f082a425437882fd00960f842168439159a023c0a9846d0b2a07fa27bc56b01f61efa1bac42d0d0d00ee1bc854b1fb600ea005c00b01120dd2173c09305cd0dc6048837089db0f6c0c944cf81720f3405f807f0331002e0d8815d068a05840b3800b079a1942251c66d0ab6128c1ab44338faa0d5c0538b9486eb057407c816102ce0f3408541b38472133c11740cf86ea032621980cf019206cc12281330042139e07a810a89bb01fc01044d5814e38a2267c5f9099e3c2a037c0f500dd133e0418622898f0c6c5334143826a050c01044c580fe3eba050c54b1daa3f3459a80a1055d09161228650888f0d141a1832d088d12fe1ea8fc7045512e675d851e896f1c1c7e744a9a01211c2253c66d079d128e07081128943019c227449593423cec363449186ee12d437587f2864f0d7c193413b8eda04ea204c9970eb626421cbc40914dd086e536875914dd07be57b8fcf1685020e07a8082826305640f7851301ee0e5c0d288770db2093c7828131043601a433e9086891b086454544878ae2219a041c083022510964d6875b134d10862108424890b03b4079802088fb2d947e78b00889b1a3c22644178486105a226c0fb0899001e064800688eb03ec34187b681bb116440540318222044c01880dc88e71904234c45908c61f647eb44638a4e1ffc3fd8ff088131d6c53442c789b20cda114c76706da0b1c32a827704e6102411486c681bf15941ea86f3089a3f1c06f4461931607b206fc51701c2223406f445d88b22752228ce7114ad10965e4875d179910863ad8759178d105e1b58ea686270e1438e831288070d140e443fd8b2629ba1f3ca171f9e27321f1caad1f9e29f21b7c36506be287219fceb70ed90bae7ee82ea85231d5c4674077802a01da039d00900e5084e354821280af069402b42598656) (q (ReplayFast.packedGroup 6 0x3402b810182b6085c08082d100190406080815b139104060ad8a150a1e056c4c98101033e056c10c889b062604f677f89d682031d344f240fd806a292a071c4d70a8901c659b823d162d01be11e819f058900fe52b8fcf1475003603780e300e20ae400680fd007e281c2a88bb1172e164c4e1870301ba27f207ec06f01c6003482981610f460ae40388eff0a1e00fc503855109a603f4080813d0b262c3c053815106620cda0a8c4d313f6272c0c38a0f06b611a207ec4d30aa2143c2c98b4908ba0cda071c03f13fe00fc037815101c606fc503816b01fa04f401e81b4837f143c3a689e50432226c75f831d1425038e071806e82a3285401fc03f00df01bc0ad81bf0b1e092c4e18eff0a1e05440cf89f313c6274c11e837d01460b14500424b837e0ae40ad806f1dfe143c0a8812d140e134c232802f014627644fd89cb0766164c50741bf82b600d412589c3131e067c4ee828d140e3bfc0df424b82b61d341468a07071a28542b68f49029a12944f2415182b6264a037c50913fe14240a8806f0572281c23284d30146143c096802f142501be284806f13fe134c10bc28d140d01be284806f13fd06fe4e9874d1406278c219849080df06fc0a8819f0a1217441468a0708ca3bfc287812d005e272c50b89d90e9a01bc4f341bf82a2067c2848035037e270c4ee8a0313fa0a345038eff0e9a274c16b89e2837f05440cf8509037e0a3450384651dfe1d34287812d005e272c5078a1713b20b5c4f341bf8e9a0a341c681a5006a1c7c2a3836d1dfe15b41de84151dba14840098471058216cc12641518a12264a0a3c12d11361e6c23c404589a60112037c3130d7100d601a85231daa185c01a85231daa14ac294814702a201bc536415182a226fa0a3c2c32032143c0df83670656085c26a83a71d6a3cbc1a18146842f0cac1e9824a837f00d42918ed5098d06ee5568459152503b60cc810b01da02fa01ac2c30a1e00d453c81bb06560d3428683a6837700d4555803503760d3453f832b0586406402581bf0aa20c2c13c8545014e0ffc0f641bb8586143c0dd8035054e2aba0ddc2c30a1e00d40dd8505155d06ee01a81bb02a22aba0ddc03506560d341619019009606fc17881bb06ad06fe24b84d109ae16dc10b8ece837700d455581bf058640640258551061600d40dd8a9115622a6427183b103d906ee1d981ba86af15c43b687cd14f506fe1619019009611942a8830b06ce00d45138ab115560d841d984110cda138c548889b03da1e6c04983e10c7206fa1a6c03513510bc6161850f006a29fa12cc55508b218f42be88470fee109a01ad00b006907d60e68a3a83d315140f641bd857e15bc07980d9885a3f140104035806a07d42b880d90a8615aa06cc2c30ae240640258497027e2c3c7a38ed5065607a40de859b207a036412c819106e613d20fac367006a07340de832b203213544c983a71d6a3cbc1a1834d05e2051e161804b092e051c28182a50a1a07d21a6c2c30096073414742f1839a297a147ca6f00ee294201ac151006906fe2a384e709690546195830680ef055c25240358ae20cac282807704960d0c01a4077854e073452f82c320320c2c2828363054e0d340e683bb00ee227444f87850fb629a411e8383039a1554154866d06ae06fc147815103f61be438082f114a10eee15381cd14dd0d8e161901900950d360e682a714750d1e26b8a5482bb057453243459636134c58c4277a18609dc84340d99c523d1c06c87c902f5095612a82aa85ff29a43ae8a6c857f0924076841901763c3a13bc6030995083633b811283ef0fb473d41f181ea03bc1dd802080df1d7c39b404b8a1e012c037820d140e07dc0f8420d940e150c0f8caa1039a2992037c04b0a1e2a840e6806f14ca15c4158865906560bba037caa1039a0a9c532404b86ce1474287804b065601bc3b88265041a141415889a5073e0d0c1a3834903e21d5421a81cd070614c4537824f147607342aa852706c63f3c3218889079e3af475c866b04a61be406f81ed066a262a127c1cd14d908363b88277065207344c98277027e38a4053836706561dc40e680bd049e1c741c181a1142608344e4424f870606844cb89cd027e38a411e80a7049d09de0e682a7132509963b8832b06ce147428782650a0a0ac44d2839f06f607c4182832b086a289c5588a7f0e3a067c195852706ce08f40568361155e3f3c13b889284cb143c4d4406f865615c4805870d057e0cac1b3806f04ca073415f900b065610d41cb8a69039a28ec0e68383036229ba15fc265039a0e0c0d0832b06ce02f41a2834d054e04fc71482bf014e0bfc5088a0f138e1c74106434d881226444c481b1132d0d164c9832b060e0d4405e838303420d9c09f8e29014e0bfc50789c70e36083611e820c85ff02f450982791391099619583670ae209941d38659073d09de3c482ff04190996132832b06ce09dc037cf2f074e01bc1cf427794fe0cac18383ab15620e140d88aaa84cb0cac05e8277134e0d14183834f1356261c249889113361f5c1324345884a269c22c876f133610144d642779c52029c15380bd155e29fc13c89a6841b08347e7424f942e0f9c38d820d86c6190c13341f18fc6071c044807f0122093a037c343068a111c0f8820d00de09da0ddca1b145628941c281b0809714741a681cd0096) (ReplayFast.packedGroup 6 0x11f41c3880b1112115475c822116a90436013903d1dde011401d800d155e2a447e78643111222444498eb90ff21ffc5588a991516154c10b838104422a3a013c045007626fc073832f0366009c0b8838910c60cec1ac83110df2050408640278366073402281b3021a093c07389bf120a03841ad86690e52223c3f388891d7a1c6c0d08a51024a238c537837f056a1bfc37d82d50f4a05540a782f5047e090401382ce821b04340d9c0e7008a003401a8a87001a289c5578a9902eb0c744498789044a2db20a0c24f039a04963348a6f002e1ca2073c00d13d50126022800d0ae20124777813b0eda1f3453c855515de2ba408b80dd11122b745618eb903a9012601a803b008a15c43b687cd01ce0a9c2aa8665024a3a7c0e684eb009104960e68669049d039e02280af8ae21db43e68099801a29e2024ca31146a15145174045801a00d41b680450ba21f443b3907103923cbc3e6837b009201d42d78099152101d61538a86808b0b6c18d807501ce00ec03a836d098e07345378387008a295c0d880af147d02ce07d88b8808b1c7c0068547024a28fc02280b2824b0db4057d043146501d618d803b001a02bc2b3875f00ea1fa45488a2715560ecc54040af801a0db401d80af0a4a0c940b88fb105ce02c2059c55309c607b2058cab115562a0428a8a8e815f00d40068a8706b60db45588a2715562a2c2a9819f056a103c5408085a08629e2022c56502e900ee0068035008a149c01d8085015e15540598169207a04940a0880b08aa07b450c80e101622ea40498115014e3f3c44887f90c86092c280842a81633f3c4448ebd0a3e02c45b94141977a2ec45e6807716fd04962aa81251f9e202c44484551d7a07b450c80e116ba147c5a7412596b62d7c5b4807716a102ce01a803b008a02bc0e68a4b0a4e29b452f8a650163119412540af810a00ec022800d006a0ae40b4903d155e3f3c4448eb9011f2ac42468aa0810b00ec0228527011e0214058838f075202bc5e38bad0496119457140af8076023c058838f075202bc022855501ba2bba058c0af010a023c01d80450a4e15c409d80b101662eb47e788890e3606841ad824b08ca2eec59f8387047a1e9415a8b7501e22b8a059c0b10ae200ec04780af06d62f2c5dc8baf00ee101c5be40b18ae200ec047813b015e15541b580450a4e190422c80dd0afa211c75f876d0f9a0a2c0598b3d016207ba059c43d15e502c65988077169902be01d8045001a247401a8527015e0f8c5568a9f111e209454b81c1024902be06e8aae810b00ec022800d006a02142aa8b6301ba2d92047c03b008a003401a80af011e15540e680b30162037453640b394ba037453040b18a4e29ac125846514c5023e047855114422a5480a8aa2811f023c51280dd1451023e293841f016206ec0478a9a8163405406e8a96815f02142aa81cd149a037452440859506154454480dd150900ee022841f001a0db401d87d120e20724797837b009200d40428099039a0a3a04cca2715322ac454080991515021654381cd028100ee01a800d008a02c401d8085015e26ec05981b3176e02bc5e48bad00ee40f45be41b386b62a34445844900fe029c093854b06da149c320845908e6118c2be88a1108e1fdc3cd84290a0240f40d98ae520862d020d9c1b316e608645d941b386da11ec326820f065e410c11881b2841f2bc403b8ad281672d8c546888b0892029c057864108b2118c4508b5d16ce2d6403b8253087a2d3c37c851d064a083a042caab15422a344458449014e02bc320845908c622845588219010902c605880e7008a07341b680b3057b0c1c0a3c32f146502ce1478a6f064a0e1c0d88fb1147d02c6022800d006a2a1c55085510a4e2aac5138a9908b2023e058885c808b00340478eef008a05a481e8a9117360af45cb4045811e3bbc0a38b9b006a0b147778b971dde2e945d18045024e2c3c0538279166e02cc56d42c59dde2d5a0a3c08f001a3bbc0a3903d05ae0b145cb42d79dde2e6a162c0af1dde0af65d3807716e1051e7778a90811f003401a8147011e0ae4086824f039a155452b8a5f063a222475e8eb9057a0c9446983891e5e1d8c19d8a6f097a0e1c3a080e10df20b8c2b742bd851e1cec1fe410d806a0a9a047c147001a00d415c81cd028e00d400682b9054e093c15e83250aaa295c5348a5f14ca15140228a55024e024c0c8816d02c60134047810c857b093c0e6871b06b6068452b8a69051e294408b837f056a22243d2823d09ee28fa15cca8715322a845138aaf025a01120a3c00d028e174452b81cd1521051e1b6814705720c1c19785ae85730734797828f94be0a3c53242a7839a292a0a3c4c706da003401a8a8715322a845558a27028e2ac4183828d865e29e20a3c465028e19bc10c8a810c6a2a2a0a0ca4f148a291c03b8a40824b119423b40b78282049439c83b5016e02fa126c00d135106de0068aae824b05042728467036e1ce40ca8193067602dc03f8124849716847e7421788aa149c0f584ff0845021653c8085151506fe10c86db13c106d60cc819109e2052a0d6c4e51ca905d620a82fd02e905ae0de815182c60af2080c16f010d028e01a8b0080af003401a8a86801b00340ad810100ae164c1de83b505b2056c02b81010b26003416883bd028a028c2d380db1326061c0d68df480af))))) (q (q (q (ReplayFast.packedGroup 6 0xd2002c261000900d601a8027007f0b444c940358092073403a871b00e20d6c02b80650f9a1d8c048832f0092068401382d1006a29bc1c3807709a20d1c0cd819914ca05140b880bf14a20ad41f78a3f047a1e944448085007d01de02b802705a2019403a832f00921554006803508c2021452b407580ae01943e68767014901c601382d101f9015e02481cd004e0b4452a802705a229a40388077071e0cbc1cf833d012201d40248555004e0b4422d80af04721824051863f022e015c2a284dd1122134415487870336299451f86b3028a04dc076866b021d02be01a8294814b009c051c2d114d901de2b8807100ee01d6038832f004e0b4401a836d10c63ec414a807480e301240e68065804e0b445194049849a009c0068049012613c450c8115051a01c2024c0490b26019204cc32503f90216482809103fe020407d829502a208bc30d823880cb00340428aaf1562154c04c832f01220194548846109a202ca032c091065e154c0068035150e009c4828b6d01760a5411781fb00ca0f6c138840303222a84545814d056a0bea042c049001a1d9c3e68a788093003402489a880af15440714049801a2aac02b8099065e009c0068091009202140ed8239045e182405181ed09e23abc0cc8145026e01a401080ef1369028e22d84dd05522a02042c11711221f5c1318a808093012404c87cd0ebe06da02bc00d15560264024832f004e0b4400687cd0ebe153402b835b010a045c44987890ffe028c2788eaf024e051409b84851c22029c0d78a2681471f341c7832f073e082401382d1001a1d7c2a6809103da116c051819b028a04dc1ed84850d1e1ba2051c4d109ca24742be40858f9a1d7c5574049809202ba03bc76d0f9901d60488239045e17e4785801b002201a403281b50216188c17689b0809301241b6802700ae0d6c168800d15562ac45138a810aa6067c20782b51516218c53c404986da00340424027804e2c6405180750092009c03b84fb068a07d477780c280ef01d40138049014a00d40fa903d02d23bbc2aa8b01164a2c5c5938b05066e115403b8b0d01862c6a052c075004e1d9c3e68abc80eb01d4051c027139101d60138b2300ea3bbc05285a70146009c01a8665164a2c5c36f84590c7a3a42052c29f00e9028e01380a280eb01240e68027147500e601c8fb08093003453f8027804e27fc0248035004e00344ef80a506b626a40d0831d11121c6c03a89d7047a0e0c3d282b5013d01d61b58074814b02940138a12814b009c05280dd90d226f2052c027141a00d40138049001a2a3444589a913be04cc06e80df065e0c1c197835b0aaa068450a89d7070e06c420789f905660ad405289e502da0e247b840df804e26f206ec02706da01d204fd03d13c901d682189bc8093009c0068a36808b26ac50b807713cd00be017893504ba2c72017ce430406397a013c02709a2027c03a809f005e011481e816906d63bbc01384d1001a00d45ac80490ab6153c2258527153203741c381a10e3a0d6c5d88b731f9e190c15a8889079e3af43d2866b047608f459d838b208622e415080e101e60a6413b40dd805e027c4348ae0813f00bc0228eef004e1344269809f012628640618115057601c204fc02709b200340f64045804e134404f804500eb024c50c811500ea01c2022c027066a027c006804481672db4482809d813a066a04fc02709a2003426c81ed0126286408a8071065e27aa038c093013a0a6a022c1cd153100ee0498a19022a027c22f402f80760cbc574802f006a00ec1978027008a0a7c3328ae1065e3bbc2d384d3016601c4577863f0dbe2b241548e68816715c409d844d15c901c601a8ace807700bc01a802709a2011414f809306d600347d8819900e22aac5d681a109a62d8c5e38b47176e0d6c38d831d047a0e0c0b8803a80e300bc1b58b6f005e0dac7d88eef053e247c00685710eda1f3453c8ac915e2129c5774045804e0034022807100eb0cbc5704071804e00340178eef0ad201141b58fb100e20e3c1d48ae080e3156c22c86410a9e110421e8b3a8093135c5c1404589b207b201dcfd116f900be01d81cd005e297a01cc33d016500be01d802f004e003401a84d9008a07b40e6855514da29a408b88891d7a051c04982e70a5a05340b281710296294401c837f1d05011601d81cd001a0124017803b004e13640f68a69008a0af4537404586da15540d0814706b63ec41738a3f02e2103c15a8a508077003454c802f004e003426c81ed051a0b82017c02f004e07340ae402f804e00342db4027804e164c0228027071e00340178eef075229e42aa8ae901ba2b6a017c045004e00ec00680e7065e0244024802f0aaa04540e680a714d209e406e8a3f09ee295a017caab144e2a64096802f05c213f40f44049801a00d403a4045808a009c1c7804907522bba024c00d008a2962013c0df0e3600ec02480271dde030c092835b021a15540d0903d06d600340a0838708c22dc45cb82b5063a22243d28071208611d20a0cba713162e4a061c09309d6286408a809f018602fc0c9844907ba0f1c30e841281bf04940868555034201140138eef207a0dac0d1803b174a2f345bf8bb1070e2bbc1d4904306922d24189889b0f72211c129901103d61be433580df172104960868045004e3bbc01d803516ca155401a8b6716ae) (ReplayFast.packedGroup 6 0xc7a06ec78f0c66212a067c5a50b5902fe5558aaf0c7a2a4205ec1870592038c06e864101d5012e0258a06807717342e986c6804f009c091803b02de02fc0b280bc8077048c1b4811d073e0d0c013803b208e12bc0c8403b819e009c091811d00760e9c3aa810d022603d40a180b1010e002c065800d02ea0202091c649015e0da408e839f071e0e9c32480830eaa056c04f80df01620114482825301c212e208ec32f0161045e10983990d421abc750410f8bf2137c089403b89ca00ea086c0910161002e00581528217002c22141038016221207ec00b109103e6005851a81db002c39940eb80162822073c00b173d038e00589f481bf002c5da40dd80162712069c00b177d033644c876c8033006420e83208197002c53340c99eb203ec3d4885f1432044c03f8632818b024c31540bd81120f3408a40bb8eda017a05cc38f075202c2059c1ab04a5012e0258b8f00ed012e4ef804b0eaa3fcc03b404b80ee012c1b582d12086400c05c903d15de2bc41af8ad301662b8205cc89907161da481b8fe681671b7c297808e8163002c57340af80162de2052c00b163d027e0058aa6809701dc5c7804b13bd023e3838728810f002c5b0404b809604bc03b404b80ee379c025408380161fba025c0770106012c4ce89a705a2400c4d189ad0aae07543ab81aa8097275c03b808320060b442ac808701a6283450a89ff139214bc025408786be283450a829113f102160058b44810701dc509876903bd02060058baa80ef002c50540658952040a02fc00b103101160058bc4801b2f0c005c00d00ee017c0058a74801b0214022805f001a3c2400589fe808b020402f800d008a15dc00580bd140e14a4232808300ca226c3cd84770db6277c19582d31d69020e23285b08103017c0068f090016011405e8a070aa214a4799857d108a3ae4032c05f001a002c05e8a070106027c1138a14808b017c0438045011e021c02f8080808b0294022805f04de0032022c0650106017c00682d1017a2804503903d0089029602f80eb0019023e0058994810f023c0438084814303ec2b2803f082a070c0884087814a0194507855300be003404382d1014202f44e789fb14022764503845909a61332052c0870629028e06688968143017c0068083090d023e02f800b011d014e02981a706aa07c4156408f81062852043c05f01a60032041c2db010601de03b83d100be002c4de408380ee021c2c9808300be002c04789a900be002c05e82d10e06034c48f8a070aa227e419889ff066e277c71480a704b1023e02f800b1419021e02f800b146d021602f800b1325020e02f800b142501de02f800c80cb002c02fc07700ca017c1d7407780ca017c06e832880eb03e450a406585b6164c1a8805f80ee019402f839702b601d203bc05f00ca235c16d82ff039a0d3a03ac1cd075501c619d81d880cb01941ec87550f9a017c4f540658b26017c10d815b039a0c1202fc0650eaa017c0658e710141019602f8755059a0abc1bc82b71115017e02f84210eaa230202fc75502d20e9c19783a280af056c0f6403b832a066403f83da8017017c0e6803b001a009c00580650106015c0518a7880af00ec006802700ca005403a83ff014e002c041864900be14ac02b8071071e3c0453c407195160ad41ae8aa101262ac4047889b0f6220b40d78a99024e128c0528319039500ee02f81cd007600341c78f0102b629e202bc50f150d00ee006803b03da0da441f8ad88077003401d824300ae15c41b4807705e500ee02f803b02b60734558403b80ae017c2b8815b00761db43e681cd14f100ee02f81cd00be015c006864902b601c41c2871d06d214ac0cf8aab01622a2c17b803b056a226c1ae8779047601de141825e80e30734540405780e2015c0f64071801a01c4040805f039a0034295800b010a01dc01d8649150e2a44558826508aa154c13e808e80ef0034005802700be0734295819f06ba1924548845515022abc5588a8b0e36154c15a82c7153202bc26884d715421594233820500ee22243958639023a02fc7059035010e0f7c38883db00421b5482340778aa60e1475c87a500ee079c1448e4a815f2ac42a9857d108a3ae403b81ad011d00ee26b803b150d0206114800c80bf0034067800d00be082c040800d00be024c08a80c50172019403a80710016289c324828f02be28ca052c4f109d90206006805f04160202051c32d0286073a040ca55001a017c042808114ad021632b89070501020653784550a4e003402f800b004e154c5198091120a02040708a270c920cbc3e68a511fc6071c5368a4b058e297c138898114ca15f40a4851e80ef0e1438e81d680e3090c34180fb208a24141c887b680bf00341b480c9001a017c1c78f011465017e02f85710eda1f34519405f801a39c4534807100be01dc29384590aaa003473882db147e29bc80d88a10f761ffc2be84d114660cbc048819b0332053408d82d500ca038419a8347021605142678a6480ef00340f0845080eb11bc1ca405f801a19241b4805e80e30034738800b144d01961ff80830799015e005800c80971d5c2534007800e105a024c36b1f6100fe07a853280770b0c025403582460b02013c0b9048900360138035001a073453f4027806a009c1688a3a806b01240e68027007e009c01a82d1076200ea01ac049039a)) (q (ReplayFast.packedGroup 6 0x4f60b88325033104360868076820b173431640e180ee1cec0708a0d0ed6041443d832b0b1a13a4277818d00ea1c4c0ce86651c26277c09689fe820b0384506816b00ed03861b289f90a6a18f43ab845311123ae407083cf020a27e429a83650eae18f41e78246820b1d5c503866f02090386070866d020b04f44d440e18cda19ac4fc83650eae114c4448eb91d7a1cec12986f901c201d44eb81051379038612986f900ee13a40dd814d05aa038442f41bba05601da0dbc03d022906ce04b81b4816f02dc06a40bd817a169c00140298052245410f4095812a1f3a0d8cddd02e639f2098c53b02620c7c02380cf00220f9405541ad872201b421f8fe083573d040cd418383062b9206ac9ed004a045200fc01f002a03520d3cacd1eee04520d1c00105f902ee05d8b6283430cbc0c4c3090471060e569870115e1055e1a58059066504ce2ae8540826318a4343407f8162063c2c6807f0016024c19580b103062bf419287550eca281c18c8ef5159e29e412b8ad280ff02c40d1800b8262063c0c180b1001609ac099855d0656062444c832506323bd45678a3315a62bbc3ab82b500fe200c0ab903515c1055e03082011f96068203fc55d1c1609a403f8ae08263069c574407f8a0e200c3aa8e6a801702c40c78fcb034e18ac19580b103060c940c781ab02ae002c0988ae48017069c4de807f0c5618cc1f2800b0736045c574415781822bf418c8a7915ca055c5b18bc916fa16343aa825682af0c6477a8acf15a6055c12b87010d5a385a0d5c26b0389069e058818f0861068e0c1818f09f23d620d0c0370782041e29c810680af0fdc02b419587e6015a0bbc3f100ad05ce1f6805682d30fac02b415f87d2015a0a9c3fb00ad053e1fc805682830fd402b4131828204c205ec6390179051635e82ea8187102c0a240b7816e030a0a4c5cd04d9051e1b2871b03a620020a0c1411c4a127c74d414589de3cea0a1c24306d241a2098ce1d1cf612747404121822601da08bc11707320484098412f9146050a091c37704c504861cc869d0d46399a08fc11f0242064a07bc45700ad038e07b853d00ed03763aa805e80eb01d450340998826026402b403b80760f12064c0e30d0e03741a5400ba002002a02bc05713e102fe1e18b130781009e013807681671dac11640a996c62f1c36f8bac81470554006405180a23b240af4099828a05240a3814f1b95022e19780a880fb2f246d08b7c80f3022c03c40318006048c34c86971cb9005e1d3838b074a0cf41978007071603ec1064007871605a40038755074e0e9418180b2800f00c40688031071640c409780310132001c00b835d0fa614dc051807d017e054c0968a9909de03220acc5a90ba901f60d5807d1c6e00c2059c33d1f8101f60518169000e1be403e81590341028e003816900621f4c37c80b300621f4c0b486f90146222475c816b1792094c55540a381460f5c0a881951645028e0b98030802f005c01880a314d205ae192887a814700c400b8007071640c453681690df21f4c5138a6f04a6226c75f831d14be0d7c229816b14ad026600b800700620e2c81881690df202640518a6d14de094c44d8ebf063a1cd452f40a3814600c41c59031025f06ac57740a3813204bc0b486f90146226c12983251e5e05c419d821d15e1028e0188ebf10020aac31c8735000e0c740d080a3163102660978017000e00c41c590310fa626945578a2706de14dc05f8153024e04b404c8a98817f0e2c01890310fa62abc3498801055629fc31c80a3017d054e4498789035e029c4be412f8062001c3e981690df21cd4059c325074e21ec0978bc9155602cc5d640bb94ee2bb456f80b315d501f6018816901f6157c83b8fcb0f8e1bc200bc03101e201f457480f1071600c48188eef000e1f4c0b486f915de29e457880170345001e018838b20621f4c0b486f9134a02ec0a98a4b150e3bbc0788007200611f40acc01715e1054e05d838b134a1d5477c8a4a81770c94018838b20621f4c0b489a50db20e9c43d87550eca2a1c5808b6716c61be4129887916c900e627983ff01260274089403191a626940438031013e05a437c89a5017606ac0ac846d0072054c0d380a482b3039c0a98755036219240d6403182ee02ec0d58169071600c440681588363222475c8755007206ac0b486f907163cbc19e8159008a094c04f415982b20f2c0e84177817605a41c582ef060605da0d6cfcf014902ee01c800b017500e646981690e8e00e418182a2807305a43a3803883570c8c1c5839f067a0be20d3c755008a094c44d8ebf063a3f3c040816b01cd05ce3b588508263398434b8e6281ef14f4005403181ee069c0988173049200c20d3c39101ee221c18081d08347213456d41a1909a0c745cb4169864a05a401c41959f9e06f45d141758a7610540f141699f620cec1c8830f053a05a4188811302e2061406441699f620e4419d830f02cb081c058415d82ba0f0a0afc5eb0e91057602086e682ab002c03b4153801600320a7c14907d6376a0a4c145028e0fd41f48dcc828f0fe41fb81f6828b0a1c4d783fb07e239d20a1c73504560f120a0c4990936389a09dc4b1133d04de2b084808267157427484c8825f1da45e341258726066a091ce6d0d523a52075c165026e411a04ec109013901ce20a855f109601cc22740e38eea) (ReplayFast.packedGroup 6 0x440098dbd027203fa017c005005e373c6eb81691bbd00be017814f02e639fa017ce89032a39da00ec1490335001602a801d00a201b40028085015e1054034803d023a039c0178aa90eee0164250406d9b0e173420d400580a200740798005005f0204744400581363c54440803d04ea272401780570009014600e8ddf0b9a01441df83c3015a004442180b7004d01462e68c0300aa10540348111007a0f1423f812500ce049a00ec12d003a37740a08dd6803b03cc00e84ab18060154088401d98060154095806d1b8a300c02a8f15091e16146e08dbd015a122c23f80af0d9e37942908dbb003a10ec3de80511bc504b60a781531d0e053c02a80f31ace04b42558110825b01540798d670257043c094c47f0221047605a80b1021f01a4088803d078a16a42d281dd08e103ce05a80b10b0901de03b8dd1029e39e204dc0af013603cc06a40d3815a02144f640bf8be601e204bc0b501a9020e04180b5134102361ce809d0421020e4d0805d815a009a005c32f001500660418097011a02c403080bf078201740be80d30eaa0062080c1a904f503b60588060810702c40628083137903a62e6810e803303b423380b1018a040407483db0002006408e4105820a01e428b8236820b031403c81050791047e0208f1a820f0a940bd83c1023e041a059c0af01050036059800c824f055c0064107820e003200fc01f00190496099800c824704dc00640c381860032064c0c900190486094800c817f02fc006411d82ba0032088c175001900e601c800c821f04bc006407380e60032085c35300190426135800c820708b400640fd897e0032068c0d10019011e023800c81f710c400640f989920032055c0ab001903de425800c81e73eac00640f190a20032060c0c1001903be584800c809f013c006409b81360032076c6e7001903ae44c800c81cf0ccc00640df9ca2003206ec87b001903667fe800c81a71e9c00640cf85ba0032066c85f0019032e451800c818b157400640b98afe003205bc4e1001902d6277800c816313a400640af8abe0032056c5390019029e279800c814b1d8400640a38ac20032050c5630019027e3b5800c813b1da400640958eca0032049c58d0019023e2c4800c8117160400640878a7e0032042c53b0019020e0068fab01260d4c06a408180ae3a62030cfcb001900fe0068415007e018203dc00d00a6157c29d80fb014208ca030c00d0e6a14ec1158439006e3e1a016c00d0a76157c030884b021200b40bc81a680c300342af8061025602d40bc407782d206546ec406f801a105429d855f026203243c78629019e2492034c31f0019017e03a80bc80a7003400087550985009e7ac800c80473bf4006400f81ee27e2006c00d004605540078eb5027e0e3c06682b0801f0554011800d00ee3bbc01385a701f20b4406e866502163aa405c876c801b032c0b58103004e003c01180dd01a601dc0aa800d014a014c1928007010a048c0ed900f0161014e029832b00de02c2029c16b013e02bc1bf802301ba009c05280d302aa0034400888906ca1c6c04382b5028e1e94042823b0046055403b805f0eda03ec34788b8801f008c00780530bf201e40b2806880f31734311406980f2003c02985f9134a40f41928069042a164400d8011036901a60078077064a008c02985f9136a0ffc404809c801f014c00780230bf201ec2e6862300ee02040aa876d071e3ad411183a900d241dc78540698036004403481b2810301dc029800f0f9a043a03dc053001e201c090405380a601e6011807701220312029c11d00a604f2037c02302aa0cfc1d340538b9e008c03b815500a60e9c3b6838f073e0d9c0f9807903f1014e01181550cf63baa022c39b1dad008e06e859300f6008c051806f0a6e0d940cf871b00ee05ac0aa809f008a02bc073802701fa02940298081010e0ad4047889b04a64044041866b012a06bc3d787b50f4a225411d823d0906021408582bf037a22e407983db0115025603b80a716da02c2047c537033e1c6c3d88ebf064e09542604081804601bc03d80e7015e0114051853706ca01dc1b3832b1d6a0d0c04087e3026a037c0df82e4810313142b780ef01b1014e011806f004e01ec07380af008a028c29b836500ee049c029836706563ad41a18503024a0b940c286db098a023c28c87e301bd014e0b5809f00ee021c0968081012a014c06f4095856a14dc1b2808f059615d2045c46b09ca03ac14983b90da101ee01180a300de14dc1b2819f0e3605ac03b809f008a02bc01380fd014a02b43218fcf096e224c06f87890982049c03d8087202a0204272808b016101ee01380a506ce40641958085047a099a037c0cb00460b44013804500ee3bbc05180af014a039c25b80b701bd008e4d280230eaa234a011c59302d601dc003808501da009c07880cb010e008c05180e700de0292011c07b071201dc0038593004e0c94262839f0676044407780d9002a05440b182e3004605641ba81f9012a13d2088c9050222013401140f181e202c20b8c6c70d8a044c08a8445013212ec278869a82d702c41b88076829b2aa401bc037036d04f611780b0807f14ec77e8755082a157c01f822b034610b2086ce2d04ea174c3d940f781ee283203dc10d00ee009c192813d09ca15940b889a50dc63cbc0c8834100e212b408a8f2d00f5))) (q (q (ReplayFast.packedGroup 5 0x18400c871309b602540918103015a0efa013c013013201840158193052e21d400982e9003a0cac06080af01f200640068093004e01640858755010e047c018814a8057004c174801d065600ac0308019001a00dc0ad83bd007a024c02c8057076e023201bc01d02fe03ac035801305d20cac06080af01f2018400c800d02f60a940838103004e042c3aa8f1b006300dc222811700fa00c201bc0af0216040c07c80610032003450c80cd01ae043402b401d8032066c0cc8041023601ac1de817a8027004c192819b004e173402080ca8027004c00c8093006e0cbc0308039003900de030800d0c5600fc0098093013a00640228027015a09fc01b803d008609d402b4013803204240ac81c503360104009403f880200fa018c031017500fe2fb800d00f1006602e800d003202c40824019801a017400c832f074203f200cc019016200fa02ec01900b9017e197807e80bb017419789bd0162017c04d405d816203b403180b1033205bc02e80c5015a119c080827080c706ac02fc0b10032218202ec50b01bd015e04e809f0182017a01cc0a70072012c030809d018200a2006c00d00ae03ea02cc05d0b09015e05a809f01de125201fc19b07aa026402080e8802b01640774011810a043c0728f87007e0054008813a80ab105405784a10155013e05580f7005e096c186402980522852026c0771d1a37840b98e80807f10bc4d04033801e3a32017c9bd005b061405a8115007a0f142d48f9713da044c029806300660442014c99301c2284a002c0a7016a053401780b5014e001404880891f0e009406e8ae8800b029c05880b5005e00fc0028189006e3e1c0168ae8800b06240898171014a1c4c18480371f0e1b04002844505be060c03b8e471b8639940148de0807f00bc1d380951e5e02d405880a701aa00dc1e2815900e206140268114805f02d4053802f01a900ee05a80a701a900be0c78115016a029c063832f086e0094574809f007500b600286a30d52045c6e3817320e6394a012c0a7005a045c0128693022a044c06a803701a60f1406c8fdd01ea01ea016c0a7029900960538025005a144c0008755009d00b60538025007e00b2009c0cb004d001601780051e762aa401e8068800b0014009817302ee02d47434005802600bc00280551cee353402b81b108fe04440614013805e001402a8dcf1806375c0af81b100260144078814c80a302e40a68115006e11fc796888080270014017801300a237a402cc0590155014600980051b9e375c0af81b1180600bc02a80510eaa004c0428511011d014601e81291551004e002802f1b9e375c0af81b11f66220479d803d1b72) (ReplayFast.packedGroup 4 0xcbc192800b007618ac08a8121018e07140c18d6f009a3e1c08e40118026029c00380b500320e9c04a8011012206840a28055012d004600883a7012a004c00280a7003200340168017214e1c4c0c1862b1cde388c72788b11d19005e0c88007096619fc2064011800e004c05380b5003200340c581810226005c315801103ca096c055809680230e9c05c80950dc6014c85381830e26123c008804c802f004c0c586e3074e029c02980b500a20682004c0130032012c777803a800f004c00380eb031a0122003c38b002602d40068007013a3a7481480ef019d001e00d8013014e014c00b8007010a0e2c05a8019001a03bc75a8021073a00240648243061209ca004c6390012044401a8143003e0a12010c0850db21b8c00f80c9050a044200dcf2f0026029c00c801b064a001c1c5833b035a013a00dc3250036004c3279043040e06140dc401b8716004c053800d00f218ac05f85f91dc2410a00bc0070026029c0de801b00f5001e00980a7016a00640068021000a001c00b9019012a020c3328713004a01f40548e9680430344014401d832e169c06d81871be9004e00980b30032017c1d38095013a012c0308028802702bc00983251e5e269481e819b03321b8c1a08041023605b401083170295004e009802b004e02646d2801c8057)) (q (ReplayFast.packedGroup 3 0x26f400a80b517421b8c0d08017030a388c8558e06802b002c00280070026029c05a8489002a011c02d8fd4802b004400580050012001c00980a7001a1cb405e808304a1000e00c80130e26001403a8007014e02d4006801b115612240018d931b2200cc0578111082a019402340038026029c00c8067002a000a00dc01900261c4c0028075014e003400d80790bee03dc001c013002202d4053800d00f216ac3158005001e0e6c00181870232067474b401b80321c4c00280751b2636447468017800a001c00980a7001a003c07b807302390046071809d0045002e19789bd000b004c05380b50032003400280530022) (q (ReplayFast.packedGroup 2 0x3e5c09d90090155002600583a6800b025406084db01de0efa001c0110016001400980a7016a003400180a3012a402c5b78665033a0da40478085001e169c0c38e908007001400180150022001400480070026029c05a8019001a01bc007801c802b0eb44de40038032004c00280750e26000c30480a70016) (ReplayFast.packedGroup 1 0xb000e004c05380b500320034001874d10ea059c0b08185000a00243aa808b0002003c0618309077e00bc19c8234801f02840d284150a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31710 : (runProg 6 (evenMask 217) (s31710,get4 s31710 0) p31710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),(R Z4887 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1847 98),Z6010,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2615 113),Z7139,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z173,Z3857,Z173,Z173⟩,⟨Z1154,(R (R Z5232 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2165,(R Z6204 u104 104),Z2165,Z2165⟩,⟨Z2822,Z7785,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z344 103),Z4247,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1394,(R (R Z5440 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2306 45),Z6446,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3018⟩,⟨⟨(R u76 Z595 76),(R (R Z4725 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1566 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2473,Z6648,Z2473,Z2473⟩,Z3327⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3707,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨Z1940,Z6050,Z1940,Z1940⟩,⟨Z2673,(R Z7371 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2210,Z6260,Z2210,Z2210⟩,⟨Z2850,Z7833,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4343,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1440 96),Z5501,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2328 109),(R Z6482 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4774 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5809,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2501 49),Z6681,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3739,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u29 Z1051 29),Z5115,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2020 103),Z6086,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2750,(R Z7545 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z283,(R Z4034 u8 8),Z283,Z283⟩,⟨Z1304,(R Z5330 u20 20),Z1304,Z1304⟩,⟨Z2233,(R Z6372 u104 104),Z2233,Z2233⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u76 Z498 76),Z4487,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1488 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R Z6572 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3234⟩,⟨⟨Z750,(R Z4804 u8 8),Z750,Z750⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5864,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨(R (R Z2055 u8 8) u39 39),Z6146,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2782,(R Z7673 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z300,Z4175,Z300,Z300⟩,⟨Z1354,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1354,Z1354⟩,⟨Z2269,Z6408,Z2269,Z2269⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z539 76),Z4659,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1508 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),(R Z6606 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3298⟩,⟨⟨(R Z904 u20 20),(R Z4839 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1809 103),Z5974,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6872,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,(R Z4894 u8 8),Z968,Z968⟩,⟨Z1854,Z6018,Z1854,Z1854⟩,⟨Z2628,Z7152,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z178 76),Z3873,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1161,Z5245,Z1161,Z1161⟩,⟨Z2174,Z6216,Z2174,Z2174⟩,⟨(R u103 Z2829 103),(R Z7803 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z380,(R Z4274 u20 20),Z380,Z380⟩,⟨Z1403,Z5466,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z6458 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3041⟩,⟨⟨(R u76 Z605 76),(R Z4753 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5780 u60 60) u124 124),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6658,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z5071,Z1030,Z1030⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨(R Z2678 u124 124),Z7390,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z255,(R (R Z3986 u8 8) u20 20),Z255,Z255⟩,⟨Z1205,Z5306,Z1205,Z1205⟩,⟨Z2215,Z6274,Z2215,Z2215⟩,⟨Z2856,Z7847,Z2856,Z2856⟩⟩,⟨⟨Z465,Z4367,Z465,Z465⟩,⟨(R u96 Z1450 96),(R (R Z5518 u60 60) u124 124),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2332 45),(R Z6490 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3181⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z5840 u60 60) u124 124),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2508 113),Z6688,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z5123,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6096,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2763,Z7559,Z2763,Z2763⟩⟩,⟨⟨Z287,(R Z4045 u8 8),Z287,Z287⟩,⟨Z1322,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1322,Z1322⟩,⟨Z2238,Z6380,Z2238,Z2238⟩,Z2893⟩,⟨⟨Z503,Z4555,Z503,Z503⟩,⟨(R u93 Z1492 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),Z6580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3254⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R (R Z5870 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6848 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z5187 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,(R Z7679 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4187,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1358,(R (R (R Z5412 u20 20) u60 60) u124 124),Z1358,Z1358⟩,⟨(R u76 Z2275 76),(R Z6420 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z2990⟩,⟨⟨(R u76 Z544 76),Z4679,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5652,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2421 109),(R Z6614 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u96 Z3306 96)⟩,⟨⟨Z920,(R Z4859 u8 8),Z920,Z920⟩,⟨Z1823,(R Z5982 u88 88),Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6877,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,(R Z4900 u8 8),Z983,Z983⟩,⟨Z1864,Z6026,Z1864,Z1864⟩,⟨(R Z2651 u20 20),Z7285,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u76 Z184 76),Z3877,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1172,(R (R Z5282 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u98 Z2180 98),Z6232,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2835,(R Z7809 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4314,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5474,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6466 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4764 u8 8),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z6666,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R Z5084 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1957 98),Z6068,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2708 113),(R Z7514 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z3997 u8 8),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z5311 u60 60) u124 124),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2220,Z6292,Z2220,Z2220⟩,Z2860⟩,⟨⟨(R Z483 u12 12),Z4447,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1471 29),Z5530,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),(R Z6504 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3196⟩,⟨⟨Z714,(R (R Z4785 u8 8) u20 20),Z714,Z714⟩,⟨(R u98 Z1749 98),(R (R Z5850 u60 60) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2514 113),Z6700,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,(R (R Z5135 u60 60) u124 124),Z1098,Z1098⟩,⟨(R (R u103 Z2028 103) u104 104),Z6118,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2773,Z7625,Z2773,Z2773⟩⟩,⟨⟨Z291,Z4131,Z291,Z291⟩,⟨Z1330,(R Z5353 u20 20),Z1330,Z1330⟩,⟨Z2242,Z6388,Z2242,Z2242⟩,(R u113 Z2928 113)⟩,⟨⟨Z525,(R (R Z4579 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1496 93),Z5596,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4817 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z5935,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6854,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R Z1142 u88 88),(R Z5194 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2133 u97 97),Z6182,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2809,Z7725,Z2809,Z2809⟩⟩,⟨⟨Z331,Z4207,Z331,Z331⟩,⟨Z1368,(R (R (R Z5416 u20 20) u60 60) u124 124),Z1368,Z1368⟩,⟨(R u76 Z2283 76),Z6428,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u76 Z548 76),(R (R Z4698 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1532 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R Z6624 u104 104),Z2435,Z2435⟩,Z3318⟩,⟨⟨Z926,(R (R (R Z4865 u8 8) u60 60) u124 124),Z926,Z926⟩,⟨Z1827,Z5994,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z6975 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R Z5057 u20 20),Z988,Z988⟩,⟨(R u109 Z1906 109),Z6036,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R Z7362 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨Z1191,(R (R Z5295 u60 60) u124 124),Z1191,Z1191⟩,⟨Z2197,Z6244,Z2197,Z2197⟩,⟨Z2844,Z7818,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z408 1),Z4330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5491 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6474 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3051⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4768 u8 8) u20 20),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1594 93),Z5800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z6674,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z5093,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1974 u104 104),Z6078,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2734,(R Z7541 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z276,(R Z4021 u8 8),Z276,Z276⟩,⟨(R u93 Z1286 93),(R Z5322 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z6356 u88 88),Z2224,Z2224⟩,Z2867⟩,⟨⟨Z492,Z4463,Z492,Z492⟩,⟨(R u93 Z1484 93),Z5568,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨(R Z721 u80 80),(R (R Z4794 u8 8) u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u98 Z1755 98),Z5858,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6726,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨Z2044,Z6136,Z2044,Z2044⟩,⟨Z2777,(R (R Z7662 u88 88) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z296,Z4139,Z296,Z296⟩,⟨Z1347,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1347,Z1347⟩,⟨Z2253,Z6398,Z2253,Z2253⟩,Z2942⟩,⟨⟨(R Z533 u12 12),(R (R Z4611 u60 60) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1500,(R (R Z5635 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6598,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3267⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4824 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1798 103),Z5960,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),(R Z6861 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3533⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3853,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1146,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z2158 u34 34),Z6198,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u103 Z2816 103),(R Z7774 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z335 103),Z4231,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1383,Z5427,Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2999⟩,⟨⟨Z556,Z4715,Z556,Z556⟩,⟨(R u93 Z1536 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2454 16),Z6634,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3323⟩,⟨⟨Z934,(R (R (R Z4873 u8 8) u60 60) u124 124),Z934,Z934⟩,⟨Z1837,Z6002,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7029,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z960 u20 20),(R Z4888 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1848 98),Z6012,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2616 113),(R Z7145 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,Z3861,Z174,Z174⟩,⟨Z1155,Z5241,Z1155,Z1155⟩,⟨(R u98 Z2170 98),Z6210,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u103 Z2823 103),Z7789,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4251,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1395,Z5442,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z6448,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u76 Z599 76),(R (R Z4727 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1567 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u104 104),Z6652,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3331⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1024,Z5068,Z1024,Z1024⟩,⟨(R Z1945 u34 34),Z6052,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2675 u124 124),(R Z7375 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z5301,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2211,(R Z6262 u104 104),Z2211,Z2211⟩,⟨Z2852,Z7835,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z452 65),Z4347,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1444 96),(R (R Z5503 u60 60) u124 124),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R Z6484 u88 88),Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4777 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5811 u60 60) u124 124),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3756,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),Z6088,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2754,Z7547,Z2754,Z2754⟩⟩,⟨⟨Z284,(R Z4035 u8 8),Z284,Z284⟩,⟨Z1307,(R Z5331 u20 20),Z1307,Z1307⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u76 Z499 76),(R (R Z4503 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5575,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z6574,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3235⟩,⟨⟨(R Z771 u80 80),(R Z4806 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5866 u60 60) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2527 49),Z6812,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,Z5179,Z1117,Z1117⟩,⟨(R Z2056 u8 8),Z6148,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2783,(R Z7674 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z314,(R (R Z4177 u60 60) u124 124),Z314,Z314⟩,⟨Z1355,(R Z5404 u20 20),Z1355,Z1355⟩,⟨Z2270,Z6414,Z2270,Z2270⟩,Z2978⟩,⟨⟨(R u76 Z541 76),(R (R Z4663 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R Z6608 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u96 Z3299 96)⟩,⟨⟨(R Z905 u20 20),(R Z4842 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1811,Z5976,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z6874,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R (R Z4895 u8 8) u60 60) u124 124),Z970,Z970⟩,⟨(R u98 Z1858 98),Z6020,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2640,Z7165,Z2640,Z2640⟩⟩,⟨⟨Z179,Z3874,Z179,Z179⟩,⟨Z1165,(R (R Z5255 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u98 Z2176 98),Z6218,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u103 Z2830 103),(R Z7804 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4291 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1406,Z5469,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z6460 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3042⟩,⟨⟨(R u76 Z606 76),(R Z4758 u8 8),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5783 u60 60) u124 124),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6660,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5072,Z1031,Z1031⟩,⟨(R Z1949 u34 34),Z6060,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2679 u124 124),(R Z7493 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z256,(R Z3990 u8 8),Z256,Z256⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R Z5307 u60 60) u124 124),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2217,Z6276,Z2217,Z2217⟩,⟨Z2857,Z7848,Z2857,Z2857⟩⟩,⟨⟨Z466,Z4374,Z466,Z466⟩,⟨(R u96 (R u76 Z1451 76) 96),Z5522,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2333 45),(R Z6492 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3182⟩,⟨⟨Z671,(R Z4782 u8 8),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5844 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6098,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2764,(R (R Z7570 u88 88) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z288,(R Z4047 u8 8),Z288,Z288⟩,⟨Z1323,(R Z5340 u20 20),Z1323,Z1323⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,(R u49 Z2895 49)⟩,⟨⟨Z510,Z4567,Z510,Z510⟩,⟨(R u93 Z1493 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6582,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3258⟩,⟨⟨Z776,(R Z4811 u8 8),Z776,Z776⟩,⟨(R Z1786 u39 39),Z5871,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),Z6849,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,Z5188,Z1131,Z1131⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,(R Z7680 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z328,(R Z4190 u20 20),Z328,Z328⟩,⟨Z1359,(R Z5413 u20 20),Z1359,Z1359⟩,⟨(R u76 Z2277 76),Z6422,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z2991⟩,⟨⟨(R u76 Z545 76),(R (R Z4683 u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5668,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u96 Z3310 96)⟩,⟨⟨Z922,(R Z4862 u8 8),Z922,Z922⟩,⟨Z1824,(R Z5984 u88 88),Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R Z6951 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R (R (R Z4901 u8 8) u60 60) u124 124),Z984,Z984⟩,⟨(R Z1869 u104 104),Z6028,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7290,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z185 76),Z3878,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1186,Z5283,Z1186,Z1186⟩,⟨(R u98 Z2182 98),Z6238,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2840,(R Z7810 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4318,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1410,Z5476,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6468 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R (R Z4765 u8 8) u60 60) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5787 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z6668,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5085 u20 20) u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z1967 98),(R Z6070 u104 104),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2713 113),(R Z7531 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3999 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5313 u20 20),Z1254,Z1254⟩,⟨Z2221,Z6350,Z2221,Z2221⟩,Z2861⟩,⟨⟨(R u76 Z486 76),Z4451,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1472 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6508,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3206⟩,⟨⟨(R Z718 u80 80),(R (R Z4786 u8 8) u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u98 Z1751 98),(R (R Z5851 u60 60) u124 124),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z5153,Z1101,Z1101⟩,⟨(R u103 Z2029 103),Z6120,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2774,(R Z7654 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,⟨Z1332,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1332,Z1332⟩,⟨Z2243,Z6390,Z2243,Z2243⟩,(R u113 Z2933 113)⟩,⟨⟨Z528,Z4587,Z528,Z528⟩,⟨(R u93 Z1497 93),Z5612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6592,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),Z5954,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6856 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3527⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3843,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R Z5198 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R Z2810 u39 39),(R Z7769 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z332,Z4215,Z332,Z332⟩,⟨Z1369,(R Z5417 u20 20),Z1369,Z1369⟩,⟨(R u76 Z2286 76),Z6430,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z2996 u124 124)⟩,⟨⟨Z550,(R (R Z4699 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1533 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2442 16),(R Z6628 u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3319⟩,⟨⟨Z931,(R Z4869 u8 8),Z931,Z931⟩,⟨Z1828,Z5996,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z7001 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5058,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6038,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2661,Z7363,Z2661,Z2661⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1192,Z5296,Z1192,Z1192⟩,⟨Z2198,(R Z6246 u88 88),Z2198,Z2198⟩,⟨Z2845,Z7821,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z434 65),Z4331,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5496 u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6476 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4769 u8 8),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6676,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5099 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u103 Z2015 103),Z6080,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2738,(R Z7542 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z277,(R Z4025 u8 8),Z277,Z277⟩,⟨(R u93 Z1287 93),(R Z5323 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,Z6366,Z2229,Z2229⟩,Z2868⟩,⟨⟨Z495,Z4467,Z495,Z495⟩,⟨(R u93 Z1485 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨Z722,(R (R Z4795 u8 8) u20 20),Z722,Z722⟩,⟨(R u98 Z1756 98),Z5859,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2522,Z6743,Z2522,Z2522⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,Z5172,Z1109,Z1109⟩,⟨Z2047,(R Z6138 u104 104),Z2047,Z2047⟩,⟨Z2778,(R (R Z7663 u88 88) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z297,Z4151,Z297,Z297⟩,⟨Z1348,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1348,Z1348⟩,⟨(R (R Z2266 u12 12) u60 60),Z6400,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z2946⟩,⟨⟨(R Z534 u12 12),Z4615,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z5636,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6600,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3272⟩,⟨⟨Z883,(R Z4828 u8 8),Z883,Z883⟩,⟨Z1799,Z5962,Z1799,Z1799⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6863,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3540⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3854,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1147 u88 88),(R Z5206 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,Z6200,Z2159,Z2159⟩,⟨(R u103 Z2819 103),Z7776,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4235,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1386,(R (R Z5428 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u45 Z2301 45),Z6438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3012⟩,⟨⟨Z564,Z4719,Z564,Z564⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u16 Z2455 16),Z6636,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3324⟩,⟨⟨Z936,(R Z4874 u8 8),Z936,Z936⟩,⟨Z1838,Z6004,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z7087 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,(R Z4890 u8 8),Z962,Z962⟩,⟨Z1852,Z6014,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z7146 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3866,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1158,Z5243,Z1158,Z1158⟩,⟨(R u98 Z2171 98),Z6212,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u103 Z2827 103),(R Z7797 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4254 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1396,(R (R Z5451 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R Z6450 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3037⟩,⟨⟨(R u76 Z600 76),Z4731,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1568 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6654,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨(R Z1946 u34 34),(R Z6054 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2676 u124 124),Z7377,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z244,(R Z3979 u8 8),Z244,Z244⟩,⟨(R Z1198 u88 88),Z5302,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨Z2853,Z7844,Z2853,Z2853⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨(R u96 (R u76 Z1445 76) 96),(R (R Z5506 u60 60) u124 124),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u45 Z2330 45),(R Z6486 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4779 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R Z5814 u60 60) u124 124),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2506 113),Z6683,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u93 Z1076 93),Z5120,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),Z6090,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2756,Z7552,Z2756,Z2756⟩⟩,⟨⟨Z285,(R (R (R Z4038 u8 8) u60 60) u124 124),Z285,Z285⟩,⟨Z1315,(R Z5334 u20 20),Z1315,Z1315⟩,⟨Z2236,Z6376,Z2236,Z2236⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u76 Z500 76),Z4507,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6576,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3237⟩,⟨⟨(R Z772 u80 80),(R Z4808 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5867 u60 60) u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,(R (R Z5180 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u45 Z2084 45),Z6150,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2784,(R Z7676 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4179 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1356,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1356,Z1356⟩,⟨(R u76 Z2272 76),Z6416,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z2979⟩,⟨⟨(R u76 Z542 76),Z4667,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1510 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u96 Z3300 96)⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1815 u97 97),Z5978,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R (R (R Z4898 u8 8) u60 60) u124 124),Z971,Z971⟩,⟨(R u98 Z1859 98),Z6022,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2649 u60 60),(R Z7207 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u76 Z181 76),Z3875,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1167,Z5272,Z1167,Z1167⟩,⟨(R u98 Z2177 98),Z6220,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u103 Z2832 103),(R Z7806 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4294 u20 20),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1407,(R (R Z5470 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3044⟩,⟨⟨(R u76 Z607 76),(R Z4759 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5784,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6662,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R Z5073 u20 20),Z1035,Z1035⟩,⟨(R Z1950 u34 34),Z6065,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2680 u124 124),(R (R Z7504 u88 88) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z267,(R Z3991 u8 8),Z267,Z267⟩,⟨(R (R Z1224 u8 8) u20 20),Z5308,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2218,Z6278,Z2218,Z2218⟩,Z2858⟩,⟨⟨Z478,Z4382,Z478,Z478⟩,⟨(R u76 Z1453 76),Z5528,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3183⟩,⟨⟨(R u16 Z682 16),(R Z4783 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5847 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6694,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,Z5125,Z1091,Z1091⟩,⟨(R (R u103 Z2026 103) u104 104),Z6108,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2768,Z7599,Z2768,Z2768⟩⟩,⟨⟨Z289,Z4123,Z289,Z289⟩,⟨Z1327,(R Z5342 u20 20),Z1327,Z1327⟩,⟨Z2240,Z6384,Z2240,Z2240⟩,(R u113 Z2921 113)⟩,⟨⟨Z512,Z4575,Z512,Z512⟩,⟨(R u93 Z1494 93),Z5586,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2381,Z6584,Z2381,Z2381⟩,Z3259⟩,⟨⟨(R u16 Z781 16),(R Z4812 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1787 u39 39),(R (R Z5872 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6850,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5190 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,(R Z7683 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4195,Z329,Z329⟩,⟨Z1360,(R Z5414 u20 20),Z1360,Z1360⟩,⟨Z2279,Z6424,Z2279,Z2279⟩,(R Z2993 u124 124)⟩,⟨⟨(R u76 Z546 76),Z4687,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5669 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z923,(R Z4863 u8 8),Z923,Z923⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6952,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R (R Z4902 u8 8) u60 60) u124 124),Z985,Z985⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6030,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7312 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z186,Z3879,Z186,Z186⟩,⟨Z1187,Z5292,Z1187,Z1187⟩,⟨Z2185,Z6240,Z2185,Z2185⟩,⟨Z2841,(R Z7813 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4319,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1411,Z5477,Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R Z6470 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4766 u8 8),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1592 93),Z5788,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z6670,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R Z5086 u20 20),Z1039,Z1039⟩,⟨(R u98 Z1968 98),(R Z6072 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2720 113),(R Z7539 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4011 u8 8),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5317 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2222,Z6352,Z2222,Z2222⟩,Z2864⟩,⟨⟨(R u76 Z488 76),(R (R Z4458 u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1475 29),Z5550,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6510,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3207⟩,⟨⟨(R Z719 u80 80),(R (R Z4789 u8 8) u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u98 Z1753 98),(R (R Z5854 u60 60) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2517 113),Z6708,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,(R (R Z5154 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2041,(R Z6122 u88 88),Z2041,Z2041⟩,⟨Z2775,(R (R Z7660 u88 88) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z294,Z4135,Z294,Z294⟩,⟨Z1335,(R Z5377 u20 20),Z1335,Z1335⟩,⟨Z2244,Z6394,Z2244,Z2244⟩,(R u113 Z2934 113)⟩,⟨⟨Z529,Z4595,Z529,Z529⟩,⟨(R u93 Z1498 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6594,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3264⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4822 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),Z5956,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),(R Z6857 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3847,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1144 u88 88),(R Z5199 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,(R Z6186 u88 88),Z2152,Z2152⟩,⟨(R Z2811 u39 39),(R Z7770 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u103 Z333 103),Z4219,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1370,Z5418,Z1370,Z1370⟩,⟨(R Z2289 u124 124),Z6432,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z2997⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨(R u93 Z1534 93),Z5694,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2452,Z6630,Z2452,Z2452⟩,Z3320⟩,⟨⟨Z932,(R Z4871 u8 8),Z932,Z932⟩,⟨Z1835,(R Z5998 u104 104),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z7011 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5060,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6046,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,Z7364,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z5297,Z1193,Z1193⟩,⟨Z2199,(R Z6248 u88 88),Z2199,Z2199⟩,⟨Z2846,Z7825,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4334,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),Z5499,(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1438 u12 12) u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2325 109),(R Z6478 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z618,(R Z4770 u8 8),Z618,Z618⟩,⟨(R u96 Z1645 96),Z5807,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2497 49),Z6678,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3737,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u29 Z1044 29),Z5111,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2016 103),Z6082,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2748,(R Z7543 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z281,(R Z4027 u8 8),Z281,Z281⟩,⟨(R u93 Z1292 93),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,Z6368,Z2230,Z2230⟩,Z2871⟩,⟨⟨(R u76 Z496 76),Z4475,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1486 93),Z5570,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6520,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3216⟩,⟨⟨Z724,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z724,Z724⟩,⟨(R u98 Z1758 98),(R (R Z5860 u60 60) u124 124),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2523 49),Z6759,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z5174,Z1111,Z1111⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6140 u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2780,(R (R Z7665 u88 88) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z298,Z4155,Z298,Z298⟩,⟨Z1349,(R Z5389 u20 20),Z1349,Z1349⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6402 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z2953⟩,⟨⟨(R Z536 u12 12),Z4619,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z6602 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3278⟩,⟨⟨Z900,(R Z4831 u8 8),Z900,Z900⟩,⟨Z1800,Z5966,Z1800,Z1800⟩,⟨Z2575,Z6864,Z2575,Z2575⟩,Z3545⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3855,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1148,Z5218,Z1148,Z1148⟩,⟨(R Z2161 u34 34),(R Z6201 u104 104),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2820,Z7777,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z341 103),Z4239,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1389,Z5434,Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6440,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3015⟩,⟨⟨(R u76 Z593 76),(R (R Z4721 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2456,Z6638,Z2456,Z2456⟩,Z3325⟩,⟨⟨(R Z957 u20 20),(R Z4885 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1840 u34 34),Z6006,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2613 113),(R Z7137 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z967,(R (R (R Z4891 u8 8) u60 60) u124 124),Z967,Z967⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨Z2626,(R Z7150 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z176 76),Z3868,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1160,(R (R Z5244 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u98 Z2173 98),Z6214,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2828,(R Z7798 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z347,(R Z4258 u20 20),Z347,Z347⟩,⟨Z1400,Z5464,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z6452 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3038⟩,⟨⟨(R u76 Z601 76),(R Z4751 u8 8),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1569 29),Z5779,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2484 u80 80),Z6656,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R (R Z5070 u60 60) u124 124),Z1029,Z1029⟩,⟨(R Z1947 u34 34),(R Z6056 u88 88),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2677,Z7386,Z2677,Z2677⟩⟩,⟨⟨Z247,(R Z3983 u8 8),Z247,Z247⟩,⟨(R Z1199 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2213,Z6272,Z2213,Z2213⟩,⟨Z2855,Z7846,Z2855,Z2855⟩⟩,⟨⟨Z459,(R (R Z4359 u60 60) u124 124),Z459,Z459⟩,⟨(R u76 Z1447 76),(R (R Z5507 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2331 45),(R Z6488 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4780 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z5815 u60 60) u124 124),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2507 113),Z6684,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2023 103),Z6094,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2757,Z7555,Z2757,Z2757⟩⟩,⟨⟨Z286,(R (R (R Z4039 u8 8) u60 60) u124 124),Z286,Z286⟩,⟨Z1321,(R Z5336 u20 20),Z1321,Z1321⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u76 Z501 76),Z4511,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3242⟩,⟨⟨(R Z773 u80 80),(R Z4809 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5869 u60 60) u124 124),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2531 49),(R Z6823 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,(R (R Z5184 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u109 Z2110 109),Z6152,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,(R Z7678 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4183,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1357,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1357,Z1357⟩,⟨Z2273,(R Z6418 u104 104),Z2273,Z2273⟩,Z2989⟩,⟨⟨(R u76 Z543 76),Z4671,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5651 u60 60) u124 124),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2420 109),(R Z6612 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u96 Z3305 96)⟩,⟨⟨(R Z907 u20 20),(R Z4847 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6876,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R Z4899 u8 8),Z979,Z979⟩,⟨(R u98 Z1860 98),Z6024,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7267 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z182 76),Z3876,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1170,(R (R Z5274 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u98 Z2179 98),Z6228,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u103 Z2833 103),(R Z7808 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4302 u20 20) u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1408,Z5472,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u76 Z611 76),(R Z4761 u8 8),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5785,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R Z5078 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1956 98),Z6066,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u49 Z2682 49),(R Z7505 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z3994 u8 8),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R Z5310 u60 60) u124 124),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2219,Z6280,Z2219,Z2219⟩,Z2859⟩,⟨⟨(R Z481 u12 12),(R (R Z4411 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 (R u76 Z1456 76) 96),(R (R Z5529 u60 60) u124 124),(R u96 (R u76 Z1456 76) 96),(R u96 (R u76 Z1456 76) 96)⟩,⟨(R u45 Z2335 45),(R Z6502 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3195⟩,⟨⟨Z696,(R (R Z4784 u8 8) u20 20),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5848,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6696,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5126,Z1095,Z1095⟩,⟨(R (R u103 Z2027 103) u104 104),Z6114,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2772,(R Z7610 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z290,(R Z4126 u20 20),Z290,Z290⟩,⟨Z1329,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1329,Z1329⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,(R u113 Z2927 113)⟩,⟨⟨Z524,(R (R Z4578 u60 60) u124 124),Z524,Z524⟩,⟨(R u93 Z1495 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6586,Z2382,Z2382⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4816 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u39 39),(R Z5907 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z6851,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1141,(R (R Z5191 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2805,(R Z7710 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z330 103),Z4203,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1363,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1363,Z1363⟩,⟨(R u76 Z2281 76),Z6426,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u76 Z547 76),Z4691,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1531 93),Z5671,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R Z6622 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3317⟩,⟨⟨Z925,(R Z4864 u8 8),Z925,Z925⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨(R u49 Z2590 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z4903 u8 8),Z986,Z986⟩,⟨(R u109 Z1905 109),Z6034,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7341 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z187 76),Z3880,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1190,Z5294,Z1190,Z1190⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z2843,(R Z7815 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z406,Z4323,Z406,Z406⟩,⟨Z1412,(R (R Z5478 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R Z6472 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u76 Z615 76),(R Z4767 u8 8),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1593 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z6672,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3732,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1040 u88 88),Z5092,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 Z1969 98),Z6074,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2731,(R Z7540 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z275,(R Z4015 u8 8),Z275,Z275⟩,⟨(R u93 Z1281 93),(R Z5318 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z6354 u88 88),Z2223,Z2223⟩,Z2866⟩,⟨⟨(R u76 Z489 76),(R (R Z4459 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6512,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3208⟩,⟨⟨(R Z720 u80 80),(R (R Z4793 u8 8) u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u98 Z1754 98),(R (R Z5857 u60 60) u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2519 113),Z6712,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,(R (R Z5162 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2042,(R Z6124 u88 88),Z2042,Z2042⟩,⟨Z2776,(R (R Z7661 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z295,Z4138,Z295,Z295⟩,⟨Z1344,(R Z5378 u20 20),Z1344,Z1344⟩,⟨Z2247,Z6396,Z2247,Z2247⟩,(R u113 Z2939 113)⟩,⟨⟨Z531,Z4599,Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6596,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3266⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),Z5958,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6858 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3850,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1145 u88 88),(R Z5204 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2157 u34 34),(R Z6188 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z2812 u39 39),(R Z7771 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6434,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z2998 u124 124)⟩,⟨⟨Z555,(R (R Z4711 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1535 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2453 16),Z6632,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3321⟩,⟨⟨Z933,(R Z4872 u8 8),Z933,Z933⟩,⟨Z1836,(R Z6000 u104 104),Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z7017,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5066,Z1019,Z1019⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨Z2667,(R Z7370 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5299,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,Z6258,Z2209,Z2209⟩,⟨Z2847,Z7831,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),(R (R Z5500 u60 60) u124 124),(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60),(R (R (R (R Z1439 u12 12) u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2326 109),(R Z6480 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4772 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R (R Z5808 u60 60) u124 124),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2499 49),Z6680,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2019 103),Z6084,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2749,(R Z7544 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z282,(R Z4033 u8 8),Z282,Z282⟩,⟨(R u93 Z1293 93),(R Z5328 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,(R Z6370 u104 104),Z2232,Z2232⟩,Z2877⟩,⟨⟨(R u76 Z497 76),Z4479,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1487 93),Z5573,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6570 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3233⟩,⟨⟨(R u16 Z729 16),(R Z4800 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5863 u60 60) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2524 49),(R Z6798 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R (R Z5175 u60 60) u124 124),Z1112,Z1112⟩,⟨(R (R Z2053 u8 8) u39 39),Z6144,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2781,(R Z7668 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z299,Z4167,Z299,Z299⟩,⟨Z1353,(R Z5399 u20 20),Z1353,Z1353⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6404 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z2965⟩,⟨⟨(R Z537 u12 12),Z4655,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),Z5641,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6604 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u96 Z3294 96)⟩,⟨⟨Z901,(R (R (R Z4835 u8 8) u60 60) u124 124),Z901,Z901⟩,⟨(R u103 Z1808 103),Z5968,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3856,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1152,(R (R Z5219 u60 60) u124 124),Z1152,Z1152⟩,⟨(R u98 Z2164 98),(R Z6202 u104 104),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u103 Z2821 103),Z7782,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4243 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z6442,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3017⟩,⟨⟨(R u76 Z594 76),(R (R Z4723 u60 60) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1565 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,Z6640,Z2467,Z2467⟩,Z3326⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4886 u8 8) u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 Z1846 98),Z6008,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2614 113),Z7138,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31710 ok31710)
