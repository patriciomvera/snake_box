import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s17854 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86871887822876) (lf 90119) (lf 90119)) (node (lf 35737416622097) (lf 6124985639985762959368) (lf 35737416622097) (lf 35737416622097)) (lf 8389369933) (lf 3162439)) (node (node (lf 109960357789828) (lf 105563719991326) (lf 109960357789828) (lf 109960357789828)) (node (lf 1581237) (lf 1153029266813255702) (lf 1581237) (lf 1581237)) (lf 15638241445) (lf 107213926793232)) (node (node (lf 118208171532435) (lf 7896107278036934131756) (lf 118208171532435) (lf 118208171532435)) (lf 57729259970569) (lf 9372026984762366017710) (lf 1080958479508570156)) (node (node (lf 88859811120685952352403462) (lf 139650057355316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1990867) (lf 3227907) (lf 17046683715))) (node (node (node (lf 1597587) (lf 7895990175650529263644) (lf 1597587) (lf 1597587)) (node (lf 132504104607919) (lf 7969786148149640167432) (lf 132504104607919) (lf 132504104607919)) (lf 15101321431) (lf 3375457)) (node (node (lf 42334217805837) (lf 864785690750451752) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243487) (lf 6789194543922755797030) (lf 4228243487) (lf 4228243487)) (lf 16040911047) (lf 138549404860432)) (node (node (lf 5973155849) (lf 9372080991117006307372) (lf 5973155849) (lf 5973155849)) (lf 119310502109321) (lf 2007157) (lf 12080144436)) (node (node (lf 31339370061861) (lf 9298122889031309770816) (lf 31339370061861) (lf 31339370061861)) (lf 990910679371776148) (lf 3211535) (lf 100059182333968))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 7969633027961332547596) (lf 64324987297813) (lf 64324987297813)) (lf 1843423) (lf 3285391)) (node (node (lf 9961448981879765196806) (lf 1144031961552699432) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 17248559289) (lf 1153040263674527792) (lf 17248559289) (lf 17248559289)) (lf 130857723322570) (lf 1080971123422527516)) (node (node (lf 10551960982613777399830) (lf 117659421818926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12249124504285601153036) (lf 140204310323383) (lf 13087801408)) (node (node (lf 59926672416781) (lf 139651399532616) (lf 59926672416781) (lf 59926672416781)) (lf 135804116066455) (lf 3473695) (lf 1008901980485435408))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (node (lf 135252279746710) (lf 8560181039900245147660) (lf 135252279746710) (lf 135252279746710)) (lf 1892515) (lf 3473789)) (node (node (lf 10134659219) (lf 7084360466799689891884) (lf 10134659219) (lf 10134659219)) (node (lf 15369543813) (lf 1153051260267364422) (lf 15369543813) (lf 15369543813)) (lf 69826572574823) (lf 1144003926154002462)) (node (node (lf 319523) (lf 8265042163909842763828) (lf 319523) (lf 319523)) (lf 1958031) (lf 140204243271902) (lf 1080981569252753494)) (node (node (lf 61026049777679) (lf 9298240000213807661152) (lf 61026049777679) (lf 61026049777679)) (lf 123159866687688) (lf 3195187) (lf 963880277192015888)))) (node (node (node (node (lf 1106053) (lf 10469310492) (lf 1106053) (lf 1106053)) (node (lf 26941055115281) (lf 6125057697579801018376) (lf 26941055115281) (lf 26941055115281)) (lf 1810637) (lf 3342663)) (node (node (lf 1138699) (lf 7896125284738862252062) (lf 1138699) (lf 1138699)) (node (lf 1482925) (lf 9076861016248450646038) (lf 1482925) (lf 1482925)) (lf 15369543845) (lf 105557613084688)) (node (node (lf 819742003734659206) (lf 8265060173910305767468) (lf 819742003734659206) (lf 819742003734659206)) (lf 13490512069) (lf 1657386792662171696) (lf 878307492130979886)) (node (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14564352149) (lf 3416479) (lf 918820090991050768))) (node (node (node (lf 1409359877) (lf 9297942725255005323292) (lf 1409359877) (lf 1409359877)) (node (lf 131953275027628) (lf 8560117987306438590472) (lf 131953275027628) (lf 131953275027628)) (lf 1827031) (lf 3490145)) (node (node (lf 112710479093893) (lf 864786790262095912) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356228145) (lf 1153022670817132582) (lf 35738356228145) (lf 35738356228145)) (lf 15503777959) (lf 139646432993296)) (node (node (lf 1261056277933621256) (lf 7084369475098456277038) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 15638012041) (lf 16980549861) (lf 1080963977066709046)) (node (node (lf 57728185999397) (lf 131954281152576) (lf 57728185999397) (lf 57728185999397)) (lf 1098999269854576788) (lf 3457297) (lf 783720896249823248))) (node (node (node (lf 11074183301) (lf 8855355975473992138780) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 6789068428839538032652) (lf 101716973625493) (lf 101716973625493)) (lf 2105569) (lf 3178869)) (node (node (lf 10671480967) (lf 16107044904) (lf 10671480967) (lf 10671480967)) (node (lf 614467) (lf 1153029269094957112) (lf 614467) (lf 614467)) (lf 68727060930605) (lf 1135014318951071772)) (node (node (lf 122056462221454) (lf 9298167915131978907694) (lf 122056462221454) (lf 122056462221454)) (lf 13758931085) (lf 1040507) (lf 13423370312)) (node (node (lf 11068532859376786292748) (lf 8855446073854818779212) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 9076770979996205891734) (lf 3260709) (lf 1144009971319816208))) (node (node (node (lf 10134610055) (lf 7084324430306089467934) (lf 10134610055) (lf 10134610055)) (node (lf 4362543159) (lf 1153051256375050252) (lf 4362543159) (lf 4362543159)) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 10537312403) (lf 8855247897879028072492) (lf 10537312403) (lf 10537312403)) (node (lf 98531217821732469624815622) (lf 1153052360986968152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13503584177088541573166) (lf 131952334995496)) (node (node (lf 1368227) (lf 112162266251316) (lf 1368227) (lf 1368227)) (lf 1071978770662473870) (lf 141304358904033) (lf 1144031961552699459)) (node (node (lf 130853696299174) (lf 139654083887216) (lf 130853696299174) (lf 130853696299174)) (lf 680011) (lf 3350935) (lf 13690830864)))) (node (node (node (node (lf 1138823) (lf 7895981168451274506268) (lf 1138823) (lf 1138823)) (node (lf 35737416572945) (lf 8707601867903835865096) (lf 35737416572945) (lf 35737416572945)) (lf 14832738461) (lf 3457357)) (node (node (lf 111060205011083) (lf 117658348077086) (lf 111060205011083) (lf 111060205011083)) (node (lf 2072749) (lf 8707610890496253411364) (lf 2072749) (lf 2072749)) (lf 7047274535) (lf 112163272884240)) (node (node (lf 3825393685) (lf 9371909854331165917228) (lf 3825393685) (lf 3825393685)) (lf 15638012103) (lf 132507192074417) (lf 864790095440904244)) (node (node (lf 22542605918217) (lf 139650191573046) (lf 22542605918217) (lf 22542605918217)) (lf 16443482329) (lf 3383707) (lf 810734797835190288))) (node (node (node (lf 2483134469) (lf 8855247889082935050268) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 1153030365385375752) (lf 3691421747) (lf 3691421747)) (lf 1826975) (lf 3260771)) (node (node (lf 918828891447050372) (lf 12080021544) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223028272) (lf 8560118009296671146032) (lf 175926223028272) (lf 175926223028272)) (lf 13282128667113555558440) (lf 783715955829489692)) (node (node (lf 1279038238836817932) (lf 105564793733166) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1679563) (lf 2023543) (lf 900825483422752832)) (node (node (lf 57727649128457) (lf 9372081002112122585152) (lf 57727649128457) (lf 57727649128457)) (lf 103366625961301253300994070) (lf 3375389) (lf 918828887084204048))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (node (lf 1098979476296204436) (lf 1153011673955860492) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 876647) (lf 3252619)) (node (node (lf 26939175854093) (lf 17046683688) (lf 26939175854093) (lf 26939175854093)) (node (lf 1663171) (lf 1153052358839484472) (lf 1663171) (lf 1663171)) (lf 110016382146554406048989228) (lf 900806791725080606)) (node (node (lf 15101075613) (lf 139649654702126) (lf 15101075613) (lf 15101075613)) (lf 1663175) (lf 1711436586065756252) (lf 1008918477656555596)) (node (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348809) (lf 3227943) (lf 1135006070465789968))) (node (node (node (lf 13355901063) (lf 9297933719155262193694) (lf 13355901063) (lf 13355901063)) (node (lf 4362543145) (lf 9076861011850404134926) (lf 4362543145) (lf 4362543145)) (lf 7047258149) (lf 1335363)) (node (node (lf 1237015) (lf 7084369473998944649260) (lf 1237015) (lf 1237015)) (node (lf 48933166964805) (lf 9076870070726705397868) (lf 48933166964805) (lf 48933166964805)) (lf 17114734831) (lf 138549404860456)) (node (node (lf 88255274414894044026257412) (lf 8855446060660679245876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1843401) (lf 1157564759124345056) (lf 16107462768)) (node (node (lf 1450033) (lf 1108015258624950299) (lf 1450033) (lf 1450033)) (lf 1827027) (lf 3473729) (lf 15033171984)))) (node (node (node (node (lf 1204363) (lf 9371720694350722990108) (lf 1204363) (lf 1204363)) (node (lf 91882494582086001678942224) (lf 8707610875103090622472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510338079) (lf 3359063)) (node (node (lf 24740152582149) (lf 9298239963929923944478) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362592287) (lf 8560118002699601379364) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 131948912074768)) (node (node (lf 5973155863) (lf 131952938975276) (lf 5973155863) (lf 5973155863)) (lf 128106595147913) (lf 141303419314353) (lf 963869282075697204)) (node (node (lf 57727649128487) (lf 9298077853035035983936) (lf 57727649128487) (lf 57727649128487)) (lf 16443482309) (lf 3293449) (lf 1134993975837704208))) (node (node (node (lf 4630814725) (lf 7527136358968959959068) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 1153049057083326472) (lf 64324987412517) (lf 64324987412517)) (lf 1585320401457348696) (lf 3342697)) (node (node (lf 25840603766799) (lf 13422362664) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581233) (lf 8560172052492199690288) (lf 1581233) (lf 1581233)) (lf 128108541542600) (lf 900827138327379996)) (node (node (lf 10537312397) (lf 112161863598126) (lf 10537312397) (lf 10537312397)) (lf 1679437) (lf 13798700558169410289718) (lf 1008911880586788928)) (node (node (lf 24741897609229) (lf 9371909869724328706120) (lf 24741897609229) (lf 24741897609229)) (lf 135804250415255) (lf 3490077) (lf 1144008871808172048))) (node (node (node (lf 2617368583) (lf 9298167905236374257692) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 7969786150348663422988) (lf 101717107859607) (lf 101717107859607)) (lf 1892581) (lf 3219847)) (node (node (lf 1225005488064806924) (lf 8264925065921484406828) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11953940559313576148996) (lf 9076861041537218084932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298240007368015970476) (lf 1080953531370700830)) (node (node (lf 15033958558) (lf 8855301945472603127860) (lf 15033958558) (lf 15033958558)) (lf 1958087) (lf 14093884496544902398014) (lf 1135019269370642508)) (node (node (lf 1433647) (lf 9372026971011221946454) (lf 1433647) (lf 1433647)) (lf 15101272279) (lf 3457325) (lf 1080969471201902608))) (node (node (node (lf 40134926016521) (lf 7527082316872943042590) (lf 40134926016521) (lf 40134926016521)) (node (lf 516139) (lf 1153022669609173012) (lf 516139) (lf 516139)) (lf 7852564517) (lf 86865915133968)) (node (node (lf 5838725143) (lf 8855301941074556616748) (lf 5838725143) (lf 5838725143)) (lf 48933166964745) (lf 16040943791) (lf 963864884028997667)) (node (node (lf 1026919682161262724) (lf 131953475846196) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 131956429390024) (lf 1157563658807279808) (lf 16912769148)) (node (node (lf 62125695688749) (lf 1152998479547695112) (lf 62125695688749) (lf 62125695688749)) (lf 1810525) (lf 3178821) (lf 16912449552))))) (node (node (node (node (node (lf 155659) (lf 783712100156768284) (lf 155659) (lf 155659)) (node (lf 62126769446959) (lf 8707529810309797806088) (lf 62126769446959) (lf 62126769446959)) (lf 6241755165) (lf 3211591)) (node (node (lf 109960357789828) (lf 9298023791147809767454) (lf 109960357789828) (lf 109960357789828)) (node (lf 1581229) (lf 1153030366324899862) (lf 1581229) (lf 1581229)) (lf 15906676933) (lf 98966985670672)) (node (node (lf 100615985488007) (lf 8265042159511796252716) (lf 100615985488007) (lf 100615985488007)) (lf 57730333745161) (lf 1974385) (lf 11544059948)) (node (node (lf 819750800901554310) (lf 7379562420672666271798) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728659) (lf 3293443) (lf 17047249022))) (node (node (node (lf 7158066364012550996100) (lf 8264925057125391384604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 8560081958509419560968) (lf 132504104607917) (lf 132504104607917)) (lf 1843423) (lf 3408225)) (node (node (lf 81000834017446539126980612) (lf 963864884028997672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341871) (lf 8560081975002093977638) (lf 8523341871) (lf 8523341871)) (lf 16040911015) (lf 138546787147792)) (node (node (lf 1261038683465875464) (lf 7527082325669036064814) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 128106595131529) (lf 1675403390463279156) (lf 13087703092)) (node (node (lf 26940786647049) (lf 8855446067257749012544) (lf 26940786647049) (lf 26940786647049)) (lf 1098999269854691476) (lf 3244303) (lf 105557411561488))) (node (node (node (lf 10000375941) (lf 9371846795140289593372) (lf 10000375941) (lf 10000375941)) (node (lf 12416622757) (lf 1152999579327774732) (lf 12416622757) (lf 12416622757)) (lf 1843421) (lf 3408241)) (node (node (lf 96217938911371) (lf 1080987063388209192) (lf 96217938911371) (lf 96217938911371)) (node (lf 17248559281) (lf 9076861030542101807152) (lf 17248559281) (lf 17248559281)) (lf 1941613) (lf 10940022812)) (node (node (lf 10551960982613777399822) (lf 9371909855430677545006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13758980293) (lf 140204310192311) (lf 1135012670153392192)) (node (node (lf 59926403915789) (lf 8855401037858544992332) (lf 59926403915789) (lf 59926403915789)) (lf 9076798002144061571270) (lf 3490079) (lf 1080959575597105168))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (node (lf 1107986675685179542) (lf 1153030365653811212) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1925283) (lf 3506557)) (node (node (lf 1220629) (lf 7527082324569524437036) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 1153049062452035672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826572574767) (lf 94568939094056)) (node (node (lf 352291) (lf 109963242962996) (lf 352291) (lf 352291)) (lf 13624729743) (lf 141304359002353) (lf 14362632278)) (node (node (lf 97318524477583) (lf 138553498501216) (lf 97318524477583) (lf 97318524477583)) (lf 778333) (lf 3424567) (lf 13422362640)))) (node (node (node (node (lf 1138821) (lf 1144000075715117084) (lf 1138821) (lf 1138821)) (node (lf 35737416605713) (lf 6493992579054663139336) (lf 35737416605713) (lf 35737416605713)) (lf 2072797) (lf 3457353)) (node (node (lf 1006739467) (lf 112160789856286) (lf 1006739467) (lf 1006739467)) (node (lf 1482909) (lf 6494001601647080685604) (lf 1482909) (lf 1482909)) (lf 1892455) (lf 107215269134352)) (node (node (lf 963857191810515078) (lf 112161729380396) (lf 963857191810515078) (lf 963857191810515078)) (lf 119310502125765) (lf 1657386792527921200) (lf 1008901984982138926)) (node (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443400389) (lf 3482023) (lf 1008892084880637968))) (node (node (node (lf 2483101701) (lf 9371729701549977747484) (lf 2483101701) (lf 2483101701)) (node (lf 1080969475564880044) (lf 1153022668803866632) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 17114587351) (lf 3514795)) (node (node (lf 112711552966797) (lf 1008901980485435432) (lf 112711552966797) (lf 112711552966797)) (node (lf 1441187619047669808) (lf 8707908129171172032550) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1908841) (lf 878288799225069596)) (node (node (lf 237595) (lf 7527136368864564609070) (lf 237595) (lf 237595)) (lf 128107668906121) (lf 16980549813) (lf 12215148598)) (node (node (lf 57727112224777) (lf 9298239982621621616704) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 3522833) (lf 810742494416699408))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 1153002877862707212) (lf 134702591025301) (lf 134702591025301)) (lf 876645) (lf 3277173)) (node (node (lf 11745353871) (lf 1135039055815114792) (lf 11745353871) (lf 11745353871)) (node (lf 680003) (lf 1153040264211398712) (lf 680003) (lf 680003)) (lf 62129722466349) (lf 1144021518205829148)) (node (node (lf 12953313437) (lf 131953073193006) (lf 12953313437) (lf 12953313437)) (lf 14832738445) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 11068532857727317475340) (lf 123158993305676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9076798002144061472918) (lf 3309861) (lf 864790088797028368))) (node (node (node (lf 11208351879) (lf 7895981169550786134046) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 7969786151448175050766) (lf 35737953542185) (lf 35737953542185)) (lf 1876069) (lf 3408255)) (node (node (lf 10537312389) (lf 98967589650476) (lf 10537312389) (lf 10537312389)) (node (lf 14430052551) (lf 8781713156148537688168) (lf 14430052551) (lf 14430052551)) (lf 13503584177088541540398) (lf 1335336)) (node (node (lf 29140078370853) (lf 9298077846437966217268) (lf 29140078370853) (lf 29140078370853)) (lf 1679561) (lf 141304358904001) (lf 15033172035)) (node (node (lf 130853696299150) (lf 9372081028500401651824) (lf 130853696299150) (lf 130853696299150)) (lf 104576584825608356753915930) (lf 3375425) (lf 1135019264605519888)))) (node (node (node (node (lf 1204359) (lf 8264916049926136627228) (lf 1204359) (lf 1204359)) (node (lf 62126769446953) (lf 6494001586253917896712) (lf 62126769446953) (lf 62126769446953)) (lf 16980353181) (lf 3490125)) (node (node (lf 1155085) (lf 9371909846634584522782) (lf 1155085) (lf 1155085)) (node (lf 2072733) (lf 6789194542823244169252) (lf 2072733) (lf 2072733)) (lf 7986864231) (lf 117653516083216)) (node (node (lf 5972877333) (lf 8855446056262632734764) (lf 5972877333) (lf 5972877333)) (lf 13490512009) (lf 141303419363505) (lf 900818886352986164)) (node (node (lf 57727112241189) (lf 109964048269376) (lf 57727112241189) (lf 57727112241189)) (lf 14832836757) (lf 3178761) (lf 900806791724777488))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 8707836055084459556872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 17114587295) (lf 3178857)) (node (node (lf 918828892453707914) (lf 1008911876090232872) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1441187619047669808) (lf 8707691961886615994416) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1080992019110461640) (lf 878297595318222876)) (node (node (lf 10478164980977407000588) (lf 9298023799943902789678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 13758980235) (lf 69826975260759) (lf 918839888039215168)) (node (node (lf 57728185999369) (lf 112163608428616) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038939215151126) (lf 3391773) (lf 1080958476085461008))) (node (node (node (lf 2617319431) (lf 9371909845535072895004) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 6494001588452941152268) (lf 1499191) (lf 1499191)) (lf 843843) (lf 3277175)) (node (node (lf 26939175854089) (lf 1144052852273938472) (lf 26939175854089) (lf 26939175854089)) (node (lf 1728707) (lf 1153030369411907652) (lf 1728707) (lf 1728707)) (lf 139104396091627) (lf 918823944785068062)) (node (node (lf 12886196380) (lf 100067638165556) (lf 12886196380) (lf 12886196380)) (lf 1958091) (lf 1711436586065690716) (lf 13691543628)) (node (node (lf 11879686285) (lf 139651667968076) (lf 11879686285) (lf 11879686285)) (lf 6510288983) (lf 3309863) (lf 1144013269854748688))) (node (node (node (lf 13356032135) (lf 7895990176750040891422) (lf 13356032135) (lf 13356032135)) (node (lf 105565532897460) (lf 1153003977911222292) (lf 105565532897460) (lf 105565532897460)) (lf 7852630117) (lf 89620666875920)) (node (node (lf 2080563219) (lf 100067101294636) (lf 2080563219) (lf 2080563219)) (node (lf 57729259987013) (lf 9076897092324469669996) (lf 57729259987013) (lf 57729259987013)) (lf 140203907735727) (lf 810742501865848876)) (node (node (lf 810742502000967812) (lf 123157382692916) (lf 810742502000967812) (lf 810742502000967812)) (lf 1974473) (lf 1157564759124213952) (lf 16107044931)) (node (node (lf 26941189365801) (lf 1108015258960576620) (lf 26941189365801) (lf 26941189365801)) (lf 1827019) (lf 3506497) (lf 16107044880)))) (node (node (node (node (lf 1335435) (lf 6715398554930970476572) (lf 1335435) (lf 1335435)) (node (lf 91882494649641645491159056) (lf 6789194527430081380360) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 8523604055) (lf 3359067)) (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523358271) (lf 1153022670682914852) (lf 8523358271) (lf 8523358271)) (lf 16040927463) (lf 1335312)) (node (node (lf 3825377289) (lf 9372026947921477763116) (lf 3825377289) (lf 3825377289)) (lf 14564270277) (lf 16175145137) (lf 1008905279020367907)) (node (node (lf 31338833174537) (lf 9371864829330008408128) (lf 31338833174537) (lf 31338833174537)) (lf 14832672917) (lf 3326217) (lf 1144001175226662928))) (node (node (node (lf 9463472261) (lf 8265006121918684200988) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412501) (lf 9003074032256896827400) (lf 64324987412501) (lf 64324987412501)) (lf 193520556818524) (lf 3178861)) (node (node (lf 81604190059559036492267526) (lf 13690830888) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2105537) (lf 1153029268558086192) (lf 2105537) (lf 2105537)) (lf 131957033582792) (lf 918823944650850332)) (node (node (lf 14832345229) (lf 9298077843139431333934) (lf 14832345229) (lf 14832345229)) (lf 59928551661581) (lf 140204310421719) (lf 1080969474624847936)) (node (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (lf 135804116164807) (lf 3522845) (lf 819750793317302288))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (node (lf 135801968320663) (lf 8707655913298387664908) (lf 135801968320663) (lf 135801968320663)) (lf 1925349) (lf 3375485)) (node (node (lf 1225005488064806920) (lf 8855220876281263800364) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 13758963909) (lf 1153051260133146692) (lf 13758963909) (lf 13758963909)) (lf 9298226494919463764140) (lf 10940039198)) (node (node (lf 15033958556) (lf 105565196386356) (lf 15033958556) (lf 15033958556)) (lf 1630351) (lf 14093884496544365527102) (lf 1144026466477916236)) (node (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (lf 14564384969) (lf 3506477) (lf 12885426192))) (node (node (node (lf 4899282953) (lf 98966650126366) (lf 4899282953) (lf 4899282953)) (node (lf 516123) (lf 1153040261795479572) (lf 516123) (lf 516123)) (lf 6778560549) (lf 107212987154448)) (node (node (lf 5838921751) (lf 105564659515436) (lf 5838921751) (lf 5838921751)) (lf 57729259986953) (lf 17114718439) (lf 963864889196724268)) (node (node (lf 8412526040113556504708) (lf 9298239976024551850036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 3162371) (lf 16912449603)) (node (node (lf 35737416622121) (lf 7969633025762309292040) (lf 35737416622121) (lf 35737416622121)) (lf 6510321741) (lf 3195205) (lf 17046683664))))) (node (node (node (node (node (lf 286731) (lf 864776894657396764) (lf 286731) (lf 286731)) (node (lf 62125695688721) (lf 1153002877594271752) (lf 62125695688721) (lf 62125695688721)) (lf 8389369885) (lf 3227975)) (node (node (lf 13422895238) (lf 109961766567966) (lf 13422895238) (lf 13422895238)) (node (lf 1581213) (lf 1153040261929697302) (lf 1581213) (lf 1581213)) (lf 15906676901) (lf 107214463729680)) (node (node (lf 118208171532423) (lf 109962706092076) (lf 118208171532423) (lf 118208171532423)) (lf 12101460469257547055112) (lf 62129856946281) (lf 1144008874291871788)) (node (node (lf 1035927981531652258) (lf 8855301946572114755638) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14564352197) (lf 3326211) (lf 1144052856904466556))) (node (node (node (lf 1089541) (lf 8855220867485170778140) (lf 1089541) (lf 1089541)) (node (lf 105564995961004) (lf 1153018270757289992) (lf 105564995961004) (lf 105564995961004)) (lf 17114603743) (lf 3440993)) (node (node (lf 112710479093899) (lf 1008900880973791272) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341855) (lf 1153018272770555942) (lf 8523341855) (lf 8523341855)) (lf 16577781959) (lf 138551552344080)) (node (node (lf 1261056277933637652) (lf 8264952088618760306734) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 15638143177) (lf 16980549875) (lf 864791194952532022)) (node (node (lf 57727649128485) (lf 123158187999296) (lf 57727649128485) (lf 57727649128485)) (lf 1098997070428668052) (lf 3375377) (lf 123151745089552))) (node (node (node (lf 11074117765) (lf 7896125283639350624284) (lf 11074117765) (lf 11074117765)) (node (lf 12416622741) (lf 6051198665889813790732) (lf 12416622741) (lf 12416622741)) (lf 1843417) (lf 3457393)) (node (node (lf 10671480971) (lf 15033172008) (lf 10671480971) (lf 10671480971)) (node (lf 565315) (lf 1153051258790969392) (lf 565315) (lf 565315)) (lf 68726792478797) (lf 10469531676)) (node (node (lf 10671546511) (lf 8855446057362144362542) (lf 10671546511) (lf 10671546511)) (lf 14832738501) (lf 1144050111280365782) (lf 963880277192015939)) (node (node (lf 11068262641749675245580) (lf 117661435084876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 8191327264458147414166) (lf 3178789) (lf 11677319184))) (node (node (node (lf 11208302727) (lf 9372080982320913285148) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 8707908114877520871436) (lf 1515577) (lf 1515577)) (lf 1990851) (lf 3539325)) (node (node (lf 1946329107) (lf 7896017206044386557996) (lf 1946329107) (lf 1946329107)) (node (lf 1630279) (lf 9076861052532334362712) (lf 1630279) (lf 1630279)) (lf 69826438324271) (lf 98966985670696)) (node (node (lf 417827) (lf 8265060178308352278580) (lf 417827) (lf 417827)) (lf 14966907023) (lf 141304359002337) (lf 14362001475)) (node (node (lf 131403519221927) (lf 139653010145376) (lf 131403519221927) (lf 131403519221927)) (lf 761883) (lf 3359035) (lf 1008918473160097808)))) (node (node (node (node (lf 1335429) (lf 6420241642551826022428) (lf 1335429) (lf 1335429)) (node (lf 62126769446957) (lf 6789140484234552836104) (lf 62126769446957) (lf 62126769446957)) (lf 1810589) (lf 3162443)) (node (node (lf 2885804043) (lf 9298077834343338311710) (lf 2885804043) (lf 2885804043)) (node (lf 2072757) (lf 6789149506826970382372) (lf 2072757) (lf 2072757)) (lf 7449944167) (lf 112161125400592)) (node (node (lf 963870385950048390) (lf 8855401020266358947884) (lf 963870385950048390) (lf 963870385950048390)) (lf 128106595147973) (lf 141303419363561) (lf 1135014320159031342)) (node (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (lf 14161584277) (lf 3514795) (lf 10469212176))) (node (node (node (lf 4630585349) (lf 7527082315773431414812) (lf 4630585349) (lf 4630585349)) (node (lf 131954281685166) (lf 8707745983091911983112) (lf 131954281685166) (lf 131954281685166)) (lf 14967038111) (lf 3539297)) (node (node (lf 774704907278172292) (lf 11677319208) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1441187619047669808) (lf 9076861025044543668262) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 62129453998121) (lf 89620666974236)) (node (node (lf 253979) (lf 8265006131814288850990) (lf 253979) (lf 253979)) (lf 1663051) (lf 16443547829) (lf 12214362166)) (node (node (lf 31339370061833) (lf 138551351017536) (lf 31339370061833) (lf 31339370061833)) (lf 48934106488855) (lf 3408153) (lf 819749693805658128))) (node (node (node (lf 13221798021) (lf 9298077833243826683932) (lf 13221798021) (lf 13221798021)) (node (lf 12148056213) (lf 6493992581253686394892) (lf 12148056213) (lf 12148056213)) (lf 942181) (lf 3162487)) (node (node (lf 783713206178758790) (lf 1144046255204073512) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1614019) (lf 9076861034940148318264) (lf 1614019) (lf 1614019)) (lf 68726792429645) (lf 774708756708950046)) (node (node (lf 15100797085) (lf 9372026949020989390894) (lf 15100797085) (lf 15100797085)) (lf 121509793800333) (lf 14020088513050675347548) (lf 1144024264971190339)) (node (node (lf 11068532859376786243596) (lf 131955086458956) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 9076798001593970114710) (lf 3326245) (lf 1080962874132037648))) (node (node (node (lf 13355835527) (lf 8855211861385427648542) (lf 13355835527) (lf 13355835527)) (node (lf 4362543157) (lf 1153018271159943182) (lf 4362543157) (lf 4362543157)) (lf 7852597349) (lf 3441023)) (node (node (lf 12147990677) (lf 9297969755648862617644) (lf 12147990677) (lf 12147990677)) (node (lf 8486466154191170060422) (lf 9003074085033454960744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735787) (lf 548904)) (node (node (lf 88255274378863047984037892) (lf 117659824472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1843405) (lf 141304358772929) (lf 15033983072)) (node (node (lf 1071953480082833550) (lf 139654889193596) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1810643) (lf 3408193) (lf 1144026463994478608)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (node (lf 62125695639569) (lf 6789149491433807593480) (lf 62125695639569) (lf 62125695639569)) (lf 6510338135) (lf 3539277)) (node (node (lf 15944059559947) (lf 123155906297886) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362592311) (lf 8560081973902582349860) (lf 4362592311) (lf 4362592311)) (lf 7449927751) (lf 123156241842192)) (node (node (lf 3825393673) (lf 123156845821996) (lf 3825393673) (lf 3825393673)) (lf 128107668906183) (lf 16175194289) (lf 918841538447507508)) (node (node (lf 31339370061863) (lf 7896125303430559924288) (lf 31339370061863) (lf 31339370061863)) (lf 14564237461) (lf 3211529) (lf 963857187447488528))) (node (node (node (lf 2483200005) (lf 9297969746852769595420) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 1153040260990173192) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3211625)) (node (node (lf 918828892453707908) (lf 1080969471201902632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 175926222979120) (lf 1153022671488221232) (lf 175926222979120) (lf 175926222979120)) (lf 131957033582820) (lf 864780749122306076)) (node (node (lf 1279072873654468628) (lf 9371810776238875213870) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1925323) (lf 69826975162455) (lf 918841539252813888)) (node (node (lf 3154485291) (lf 8855401035659521736776) (lf 3154485291) (lf 3154485291)) (lf 122610110881991) (lf 3440925) (lf 11543085072))) (node (node (node (lf 4764803079) (lf 8855446047466539712540) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796951) (lf 8707610877302113878028) (lf 31339772796951) (lf 31339772796951)) (lf 942147) (lf 3449251)) (node (node (lf 26939175837705) (lf 7084333445201925619756) (lf 26939175837705) (lf 26939175837705)) (node (lf 1613893) (lf 1153040265016705092) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 918841536971112478)) (node (node (lf 15033680028) (lf 7527136372163099492404) (lf 15033680028) (lf 15033680028)) (lf 1663119) (lf 1153060609204256988) (lf 13690830915)) (node (node (lf 11611185293) (lf 123159664394326) (lf 11611185293) (lf 11611185293)) (lf 5973401673) (lf 3326247) (lf 918839882200645648))) (node (node (node (lf 2751602697) (lf 95668115193886) (lf 2751602697) (lf 2751602697)) (node (lf 12886417590) (lf 6789194534027151147028) (lf 12886417590) (lf 12886417590)) (lf 7315693637) (lf 85766403489808)) (node (node (lf 5838659603) (lf 7896071249239915102252) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 1153056760375722092) (lf 40136939708425) (lf 40136939708425)) (lf 16175194287) (lf 819749701120606252)) (node (node (lf 1026919682631049378) (lf 9298167918430513791028) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1974497) (lf 9482770506746634698944) (lf 16107724912)) (node (node (lf 35737416622125) (lf 6493884492663606050824) (lf 35737416622125) (lf 35737416622125)) (lf 1728715) (lf 3522881) (lf 1135039055815114768)))) (node (node (node (node (lf 1597579) (lf 7379481341585722294300) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 7231916385199915925512) (lf 106114751783085) (lf 106114751783085)) (lf 6376054815) (lf 3391835)) (node (node (lf 42333143965709) (lf 139648580960286) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309023) (lf 8707908128071660404772) (lf 4228309023) (lf 4228309023)) (lf 15638257863) (lf 548880)) (node (node (lf 5972860937) (lf 138550008840236) (lf 5972860937) (lf 5972860937)) (lf 15638012101) (lf 17248952497) (lf 1008905279020490804)) (node (node (lf 57728185999399) (lf 8855401031261475225664) (lf 57728185999399) (lf 57728185999399)) (lf 16443285653) (lf 3178765) (lf 94560953106448))) (node (node (node (lf 10000343173) (lf 8855301932278463594524) (lf 10000343173) (lf 10000343173)) (node (lf 31339638464533) (lf 9076861008551869251592) (lf 31339638464533) (lf 31339638464533)) (lf 193520556818520) (lf 3162479)) (node (node (lf 9961448974183116652550) (lf 1080981565829988392) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953526449) (lf 8560181059691454447664) (lf 12953526449) (lf 12953526449)) (lf 131957033566408) (lf 918841536836894748)) (node (node (lf 1302559) (lf 9371864819434403758126) (lf 1302559) (lf 1302559)) (lf 12249124504285601153092) (lf 140204310421687) (lf 12886237248)) (node (node (lf 26941055082509) (lf 131954818023496) (lf 26941055082509) (lf 26941055082509)) (lf 135804116164759) (lf 3359007) (lf 864786790262095888))) (node (node (node (lf 4764917767) (lf 9298239962830412316700) (lf 4764917767) (lf 4764917767)) (node (lf 101167352037526) (lf 1153018271025725452) (lf 101167352037526) (lf 101167352037526)) (lf 1876163) (lf 3391869)) (node (node (lf 1225005488064790536) (lf 95669054717996) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 15369609413) (lf 1153040265150922822) (lf 15369609413) (lf 15369609413)) (lf 9298240007367613317292) (lf 10603749406)) (node (node (lf 1335331) (lf 9298023803242437673012) (lf 1335331) (lf 1335331)) (lf 1958111) (lf 140754603131102) (lf 1144026463994478659)) (node (node (lf 61026184060967) (lf 139652339056726) (lf 61026184060967) (lf 61026184060967)) (lf 123709622509769) (lf 3522861) (lf 1135012667535654928))) (node (node (node (lf 79791760605864921497911300) (lf 100066161770526) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1007679) (lf 8707908119275567382548) (lf 1007679) (lf 1007679)) (lf 16443580645) (lf 10939072528)) (node (node (lf 47832447049751) (lf 9298023798844391161900) (lf 47832447049751) (lf 47832447049751)) (lf 57730333745221) (lf 16040911023) (lf 1008900885470511148)) (node (node (lf 25841275035655) (lf 9372026952319524274228) (lf 25841275035655) (lf 25841275035655)) (lf 12470512451469747699730) (lf 3195139) (lf 16913031292)) (node (node (lf 26941189333009) (lf 1152999579059339272) (lf 26941189333009) (lf 26941189333009)) (lf 8389402717) (lf 3293509) (lf 1144052852273938448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880736284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 1153003977105915912) (lf 35737416605737) (lf 35737416605737)) (lf 1843421) (lf 3293511)) (node (node (lf 13422895236) (lf 9298059819944828796958) (lf 13422895236) (lf 13422895236)) (node (lf 2072769) (lf 1153049058022850582) (lf 2072769) (lf 2072769)) (lf 16443547813) (lf 105564055535632)) (node (node (lf 118209782210711) (lf 7896125292435443646508) (lf 118209782210711) (lf 118209782210711)) (lf 12101532535098123517960) (lf 62129856913457) (lf 864786796906020910)) (node (node (lf 1035923583015338118) (lf 105565330604086) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16443449555) (lf 3350935) (lf 783712100156669968))) (node (node (node (lf 872488965) (lf 95667980976156) (lf 872488965) (lf 872488965)) (node (lf 1080969475564880044) (lf 7969822176946659196936) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101321375) (lf 3473761)) (node (node (lf 112711552835723) (lf 11543085096) (lf 112711552835723) (lf 112711552835723)) (node (lf 1581121) (lf 8560118003799113007142) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 139648916504592)) (node (node (lf 1261056277933637640) (lf 98967723868206) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 14564270217) (lf 16443662517) (lf 918834390481076278)) (node (node (lf 31338833158153) (lf 9298167925027583557696) (lf 31338833158153) (lf 31338833158153)) (lf 1098999269451923604) (lf 3408145) (lf 327696))) (node (node (node (lf 13221601413) (lf 8265060165114212745244) (lf 13221601413) (lf 13221601413)) (node (lf 16443187381) (lf 6493920523659648335884) (lf 16443187381) (lf 16443187381)) (lf 17248821465) (lf 3482023)) (node (node (lf 96217938911367) (lf 1135030259721961512) (lf 96217938911367) (lf 96217938911367)) (node (lf 581699) (lf 1153055656837546032) (lf 581699) (lf 581699)) (lf 68727060930637) (lf 13087506460)) (node (node (lf 14966579343) (lf 123156980039726) (lf 14966579343) (lf 14966579343)) (lf 15906480325) (lf 1024123) (lf 13422362691)) (node (node (lf 11068532859376786292772) (lf 9371909871923351961676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9076798002144061571222) (lf 3195173) (lf 1135002771930857488))) (node (node (node (lf 13355786375) (lf 6420241643651337650206) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 9076861010750892507148) (lf 3825655861) (lf 3825655861)) (lf 1990819) (lf 3359103)) (node (node (lf 3557007381) (lf 8264952087519248678956) (lf 3557007381) (lf 3557007381)) (node (lf 12027736542807803314182) (lf 1153051261475323992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13503521126143666995246) (lf 105564055535656)) (node (node (lf 1351843) (lf 8855355988668131672116) (lf 1351843) (lf 1351843)) (lf 16040648847) (lf 141304359002305) (lf 14362894422)) (node (node (lf 96768768655502) (lf 138554572243056) (lf 96768768655502) (lf 96768768655502)) (lf 778315) (lf 3391803) (lf 1080976068271767568)))) (node (node (node (node (lf 1597573) (lf 6641602571436743295004) (lf 1597573) (lf 1597573)) (node (lf 62125695672337) (lf 8560027915313891016712) (lf 62125695672337) (lf 62125695672337)) (lf 16980353229) (lf 3391821)) (node (node (lf 9597722763) (lf 8855401012569777553438) (lf 9597722763) (lf 9597722763)) (node (lf 1417373) (lf 8560036937906308562980) (lf 1417373) (lf 1417373)) (lf 7047274567) (lf 112155286855696)) (node (node (lf 1543675913) (lf 117659287601196) (lf 1543675913) (lf 1543675913)) (lf 14564270279) (lf 16175194345) (lf 819754099167117364)) (node (node (lf 31338833174565) (lf 138550679928886) (lf 31338833174565) (lf 31338833174565)) (lf 14832836805) (lf 3547567) (lf 1144000075715018768))) (node (node (node (lf 1409392645) (lf 8264952078723155656732) (lf 1409392645) (lf 1409392645)) (node (lf 131954281685164) (lf 1153029265873731592) (lf 131954281685164) (lf 131954281685164)) (lf 2089183) (lf 3228003)) (node (node (lf 918820095354028164) (lf 963869282075574312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 175926223028280) (lf 7969822198936891752496) (lf 175926223028280) (lf 175926223028280)) (lf 108807456308923179341512744) (lf 774708756574732316)) (node (node (lf 1286173) (lf 8855301942174068244526) (lf 1286173) (lf 1286173)) (lf 12175328511995280900106) (lf 1135041812513980596) (lf 1135007172595253302)) (node (node (lf 57728186064937) (lf 139650862661696) (lf 57728186064937) (lf 57728186064937)) (lf 103367511432038939215151174) (lf 3424537) (lf 864785690750451728))) (node (node (node (lf 1006706695) (lf 8855401011470265925660) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 8707601870102859120652) (lf 134702322458773) (lf 134702322458773)) (lf 827459) (lf 3228023)) (node (node (lf 9346855575561) (lf 16912449576) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 1153051259327840312) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 878297595452440606)) (node (node (lf 15101075615) (lf 138550143057966) (lf 15101075615) (lf 15101075615)) (lf 8707854107422429315212) (lf 1711436586065756268) (lf 963882476215304259)) (node (node (lf 11879686309) (lf 9298239989218691383372) (lf 11879686309) (lf 11879686309)) (lf 1777753) (lf 3162407) (lf 12080021520))) (node (node (node (lf 11208417415) (lf 94568603549726) (lf 11208417415) (lf 11208417415)) (node (lf 3825639465) (lf 8707908115977032499214) (lf 3825639465) (lf 3825639465)) (lf 7047258181) (lf 3506559)) (node (node (lf 810733704834072708) (lf 9371756731943835041836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1646665) (lf 9076861061328427384936) (lf 1646665) (lf 1646665)) (lf 140203907735783) (lf 1597480)) (node (node (lf 88255274414891845003001860) (lf 9371909858729212428340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1974477) (lf 141304224686305) (lf 1135030262339436640)) (node (node (lf 130853629116558) (lf 140749299908635) (lf 130853629116558) (lf 130853629116558)) (lf 1810635) (lf 3440961) (lf 14362001424)))) (node (node (node (node (lf 1597575) (lf 9297933718055750565916) (lf 1597575) (lf 1597575)) (node (lf 62126769446929) (lf 8560036922513145774088) (lf 62126769446929) (lf 62126769446929)) (lf 8523620447) (lf 3162451)) (node (node (lf 24740152582155) (lf 131951999451166) (lf 24740152582155) (lf 24740152582155)) (node (lf 4362592303) (lf 1153018272636338212) (lf 4362592303) (lf 4362592303)) (lf 7449927719) (lf 131952334995472)) (node (node (lf 5972877321) (lf 9298167914032467279916) (lf 5972877321) (lf 5972877321)) (lf 119310502125705) (lf 17248952553) (lf 963869287243235380)) (node (node (lf 26940786663433) (lf 112163071557696) (lf 26940786663433) (lf 26940786663433)) (lf 16443449493) (lf 3227913) (lf 10603446288))) (node (node (node (lf 4630683653) (lf 9371756723147742019612) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 8707908112678497615880) (lf 31339638579237) (lf 31339638579237)) (lf 1585320401457348696) (lf 3309929)) (node (node (lf 1171471) (lf 12885426216) (lf 1171471) (lf 1171471)) (node (lf 1581241) (lf 7305793455477668479024) (lf 1581241) (lf 1581241)) (lf 1080992019110461640) (lf 878307490923020316)) (node (node (lf 1279072873654468620) (lf 109962840309806) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1663115) (lf 69826975031351) (lf 963875879145463872)) (node (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 119311441649815) (lf 3473693) (lf 1135001672419213328))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855638) (lf 6789194529629104635916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 1224988445433233416) (lf 7895990184446622285868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97926681079912863791333380) (lf 1153049061109858372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298240007368016167084) (lf 963857187447791646)) (node (node (lf 123158188507292) (lf 8265006135112823734324) (lf 123158188507292) (lf 123158188507292)) (lf 1827015) (lf 2089087) (lf 13691805772)) (node (node (lf 1062946280693858444) (lf 131955757547606) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510288969) (lf 3391789) (lf 1008911876090232848))) (node (node (node (lf 4899086345) (lf 9297942726354516951070) (lf 4899086345) (lf 4899086345)) (node (lf 12886417588) (lf 1153018271562596372) (lf 12886417588) (lf 12886417588)) (lf 7852564549) (lf 107212852920336)) (node (node (lf 3691241495) (lf 8265006130714777223212) (lf 3691241495) (lf 3691241495)) (lf 57730333745223) (lf 17114718443) (lf 864785697394393132)) (node (node (lf 1026915284114751620) (lf 9371954894725486215220) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16175079629) (lf 1157564758318907584) (lf 1135039060579942512)) (node (node (lf 26941189365777) (lf 7969624018563054534664) (lf 26941189365777) (lf 26941189365777)) (lf 122060556353738) (lf 3547567) (lf 1144046255204073488)))) (node (node (node (node (lf 1335443) (lf 7527055294175667142684) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 7305703361494888349704) (lf 132503030849709) (lf 132503030849709)) (lf 8523603999) (lf 3318163)) (node (node (lf 42334217707533) (lf 783720896249823272) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 9076861023945032040484) (lf 8523341879) (lf 8523341879)) (lf 15638257831) (lf 1597456)) (node (node (lf 5973155861) (lf 139649520484396) (lf 5973155861) (lf 5973155861)) (lf 13490495625) (lf 7986913395) (lf 12080930868)) (node (node (lf 57727112241161) (lf 117660629778496) (lf 57727112241161) (lf 57727112241161)) (lf 1098999269854691524) (lf 3162383) (lf 95660598951952))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 1153051256106614792) (lf 64325255864357) (lf 64325255864357)) (lf 193520556802136) (lf 3244399)) (node (node (lf 9961448981879765196810) (lf 14362001448) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 141300197695665) (lf 1153030368069730352) (lf 141300197695665) (lf 141300197695665)) (lf 7449976939) (lf 1080949679992627228)) (node (node (lf 10551816850382935736334) (lf 8855401021365870575662) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12249052438445024641036) (lf 140204310323415) (lf 12885450816)) (node (node (lf 59926672416805) (lf 138551887888456) (lf 59926672416805) (lf 59926672416805)) (lf 135804653068487) (lf 3440927) (lf 918829986595848208))) (node (node (node (lf 4765048839) (lf 9372026939125384740892) (lf 4765048839) (lf 4765048839)) (node (lf 135252279746726) (lf 1153022669072302092) (lf 135252279746726) (lf 135252279746726)) (lf 1876131) (lf 3416479)) (node (node (lf 1543675923) (lf 9371729710346070769708) (lf 1543675923) (lf 1543675923)) (node (lf 13758931077) (lf 9076861042636729712710) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 13087522846)) (node (node (lf 303139) (lf 9371810779537410097204) (lf 303139) (lf 303139)) (lf 1826959) (lf 140754603065566) (lf 1080981565829988387)) (node (node (lf 61026184060943) (lf 131956428636256) (lf 61026184060943) (lf 61026184060943)) (lf 15101272265) (lf 3244337) (lf 1144019866924613648))) (node (node (node (lf 9195012228) (lf 8855301933377975222302) (lf 9195012228) (lf 9195012228)) (node (lf 11585104751532353863706) (lf 9076861015148939018260) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 15638241477) (lf 94568939094032)) (node (node (lf 100615985488019) (lf 9371810775139363586092) (lf 100615985488019) (lf 100615985488019)) (lf 48933166948361) (lf 17114718383) (lf 1008913530458210348)) (node (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1761491) (lf 3219847) (lf 17046986878)) (node (node (lf 62125695688745) (lf 6051198663690790535176) (lf 62125695688745) (lf 62125695688745)) (lf 6510321693) (lf 3342661) (lf 7526983236581629083676))))))
set_option maxRecDepth 524288 in
private def p17854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb216bc49d05d903f606880fc810f151c043401980860062066c2c505ad01a603480cc8c5705a45944629859a2e9a30fc06100fd180617b86008b0b014c2c2461d854e2d9230dc15f167506062a38b4a826b04ac09a413f825a04fa0a1c12d028505c60af817082df057c0b74137825604da098c12b026104ce0958132828304b40a0416182c20602174c2c705d105fe0b0817e8ab315242ac46178a8e2c322a8c5470aa1154e2a385528ab715242ad45f785fa2e822ddc5f70b7516ae2fb85aa8c2718ac31446118c56184a303c61f0c0d183e32386108c17191c30545a98c8e16a22c0c65f0b0109fe32f827e8c1b197c30743eb8cd20faa2f3c6410ca508ce32c823286fb195c1be432f8cae0cba22bc63108ad1786317845687d7186c1f545818c3a0faa1bec61706f90cbe306832e84ff179c13f42338bc208ca003c581000d016e02d864c82f7059c0bd405f80be2d7259ec1a916a12ce60378b388b9b01c42e64b27893e2cf20c3c169030d06160b4818482f3059c0bc417582ce05d20bbc16702ed060e0b4818285db0b3c176417382ce05ca171c2cd05c512960378b26877f10bc1df43c1894a0f025c2c06f17092e360358b8c82130b340844ba786920b8a05ac2fd01692e96032816903c6061a5d1c2fd05b12e8601b82d8803304e4077801901592e7e09e8158973b018c03f4b9b85de02125ccc03d16e7019403f45e9808201fa2eac5e90ba90b5e019809f05ad02d601b8b7301692c9e0b4825b164d2e5e5bb84ae972b0fd41e64b9383b202f216cc2c508de0b62327cb1105550e6e163864e871b0e6c1c64b8782c207840bf4b738c6a0b142378b729633033c03e418b80de05a412d818a8ca3123c173463982d218e2327c3ad05d10b0616082768c73096458c460188da18e22cdc59b0c0212ba1dfc4ff0ac10eee1df83ba862b01c418a438987120fda1b2c36507ed0f06167807107820bb231fc4bf09ce18fc328864f0a712d0620b8b40970304bc5b8c2a702a5181605e859f8cae167a2f2c6510c7d168e2178b0e8b4319a42f2827e8b0b05840cb8b808b072e1c326457d82d22c621d4c5d101790e961d283ed075102ee30286510b4602ea07ec49900be0584163808b03b62dc42c285830afa17a430f86590c12174c2d082e9030203f405d4b91807a01fa5c3c0bd16de18122fdc5fb0cb2017c5c34b8f807601fa5b6c2bd048a09da1a6c139015d0c5624e82cf062a2db2186c2cf08fe011c18682e3069a008c1c183f6971b078c59b43bb87760fda5c5c42907ed2e2616282d88c9b125417346498a72192432b864c970f180c5ae4b85893e2ce20c4c16903112e0e0148b589703076c0bf4b7f83ca2cda13ac25304e92df622383e096f72c6c3014b738cb22dca5bcc4a70bf12dde1738b550c6511de162847705b10f2e2cd85e90c120b9a1e4c3c907e20f2a5bac37f078d2dce2fd82d88b33187c2cc4b7180ae022c0034b5182be2d422e8c5d116df19442d14b6d876e0bb25b5c12d0a92105c152855915fa05025b4c42905d60f0a58cc07316312d9e18e847f09652d961358b6096c7059c022817296c309c44ad44dd81c203ba26cc4dd08b613625afc5470802027c5a584cf039219b633085d98c8e17622eec5f70bb918e624784b082f712240bd438d871a0fda300c5e90c71129e32b860105cd062e253818a8cab095c33685e38caa178a5acc05516b12d7624c82e7858e0b9a2e4c5c90c9719043254b5b8b9e164a2efc6510bbd2d6616382e700fa180432b85928c87151c321465d893612d22bdc0e5000e171432b857a8b1319742c4862308712d5e16282d696ab195c300416d82be05b25a9c063010115362a3854c8a9f151c2a74b51847a11c401a816e816b11bc17e84b0816710cc2af400b8166002c05a4b47968e10e25a7c42b0a8615725a6c12d053a03dc0a04529852e0ac2292c5290a4a11a25a5c4cf0aa52d2621d8b4785622d16314862b0be52d0e10e81ea810f10042638642810b021c00480848aff001c2bf857c968310ec2ad8b3f8cce18822d7c6550b5d2cf624084b6967711c40b64b3982d22ce22e6c2cf0b992ce612c818887330e2c1cc83f6966f05a424f8186966b2be44258b33813e2052598c2c308920562597c40907ed2c9659284b08c7b195c31e4b258b8e18d2084c489009a0b8a066c1450212006406645c78cb2171a2e6c3b7061e0bb22c3c5870b9907a625084a903d116f659285bc965b137c0f545918b7a1644595c62108752ca60c584a3094e1582593c4a703112c9633486209647032c0f54b2188120e8258fc5fd08752c7621784ff0abd2c6e32c85fa963312a40c446198cd2186258bc5b30c45175e32f85d68bfb2c0c31144bd8bfa187c2e544bb8976116425e46458b1a198a2c5c58b0c892c56333865a960f151c5834b1396120aba588c5ed0b67197c2d942ad96120ab2587c2d105a60fda586c4050992154a585c12b080a04d2584cb030bd92c1e20285508beb17142e7c6570b9d163e2c785f4960b0dfc1d146438a12154c3218b038cbe1972580c5eb15ff19a42de4afd8cde170e31585c28ccf19a433345b98562199c33485ea8b1b16342dc4afb8b66197c2d34af995f2242c04e87b495f3026c05087e895ef04ac1ff8134887f04b420c8299028110f621f83e308790ace13482950565) (ReplayFast.packedGroup 6 0x120428d84b4967b2bc424a805d147a02fc533802703062d6259bc31d0bd11f8631c8ade8cb3017451e8053009e2ab45c68a70817f146c05f8acd057a074c11740bf80ba28f4090811b15ca29fc2228043027202fc0aa843107110c6602e8a3d06320bd40238ad8875b046c53f432788fe2b620bfc1e100fa2d6c0bf42438cb22bd20c1caf100ba28f4121818315de1f841938a67008a0eb23f0c7e10bee2b0a3f0c2ef00ba28f40cb81a3155a2a7c24f848109710c9e0c18aef00ba28f41938ac3032e06b40d18aad159a2a7c5c280490f2b0c5c544432783062bbc004805d147a0c9c5568191153e012453f865f80ba28f428d865f0f270474572465f864a12ea320c60705cd18e61ad8a708b07017451e810f023a2a2418a8ae4864f017451e8b8d166e29c40ec804f0116033c2c1832715bd18163028592864f017451e8639151204540878327159918e602e8a3d170a0c5456681e382422b920c1c00900ba28f40cf81b3036206ac5568acd15862a7c0268049008a2b6453f8a67060218e456f80550c822a2412c818303b2078c538808b019e160a320c05d021e28f231cc05d147a06cc566819f155a18e40878a888bef0bbc2f4c51b0975090e02e8a3d04862bbc07e83ad953e06440d181a7155a2b0c5668b85075a2a2225ec05d147a04540878acd049229fa121c05d147a06cc0d881ab159a2b0c0e7ca9f039e090c0b943c9848605e21d6c10f064f2db453f431980ba28f417782f501e50c5e0878a7e80cb090c032405d8c3e0172018c031037a05b201bc037047a05ba0d2c39714fd06861ca8a7e82c311640bb40bb8b8e18d425740b586fe2e2a041c5ff0b0e05ba02ecae501062b0c02e816115be06840d28a9f016a0094020803b15b2299c17881bd01750c4e1ce8af283ab299c0de81d4834b00fc05a41a181062b0c0d08a9f007e2e720d0c1a5031a06845778aad03b72e14566416181062b0c05a8025008200fc01d8ad9153e299c0de8161010907560d282fd017505860418ac305de0c6405d81a515dd02d65ce805c80cb07540b9405d80ca2b7c033805d1761019605a8ae500ca0212079cad908fe18a2032ca89075a29c402b808315860bbc1948aef091e0ba430485d500ca2ab40cc8b0c80cb0bbc54483ad14e2015c1948aef091e0ba43018b1b00ca0c7c56c85f7172229fa05ac05d176a299a02eca8915ca02d4538805d00c2058205dc47b02da12f45c4405d95ca2a2405a8a7100c20bbc18985e906522b7c56c8aef00ba0eb4019848f0cbe2e8a05aca8915ca020c561808b01a20c5c17780f3027a02d45c8805701062b0c033806515be2ab41d6849903b602ec17440b5816a2a2207ec48102f20a240bb40f3862e0bbc0418ac301a22a24572831315be0f241d681190f2a2b3408980f314fe0c9c07e8b9915590c9e01e803100662a7c56c8249064712240bc431781062b0c06880b715122b94594831715120c8c1ea87ee86471f8407c8792862f0f240338161810200f405ac11314fd020e5cd80830c3e2b92041c0b5155a01942f48ad902c229fc0418a67005e0c8c538863115e20c5c56f805b0c062c6c5d18b8915de11ac24f83290a3612da041c32314e202d4556863115e20c5c56f805b0c062c6c032816114fe00ec0418329064e0c7c5778ae50bee2b62190c48902ed0c5e1898084816b02d45778329010902d618b8ae502c229fc05a8193153e00fc5ce8113151102d61918a7102c229fc5cd831706422a7c01f849115ca02d456c8489039e05da190c49100b200d42388513167a186c56681b7064218cc2e7817f03b20af41124321895e140c190822e8a271244592432b959a0c8615f8af4862f2e6c0b08a7f010a0c8418b832b15b22b7c577803708de2e921cdc1b703a22a7c0c9861a84eb00fc0b94161810a05841938ae482c300f40b08b9d1511058601e816115be019c189808082c300f45b98aad064629c402b84990c820af404282ef073618242ea8275064629c40b081d903c208b4578851315e9190608c8acc8647018419185e915b10c8e030807f0c822ab404282ef0646009401f8a9f08f6064c5dd8aee974b17ec5c446418c822b3404281e3057a0dcc116464186462e9454f80610c812e960d4818f15de2e3455643238646187e1938084864701845dc8a7f174a2bbc5c68aad06462b6401b861f007e2a7c23d808505de2eee18c8b890bf62b7a191c0410646020a5d2cba515ca2ee453f80b515b201842f44bb980c22e425d2c48b09222e945564bb786920de25dac061171d2ece54f847109612dbe5b78acc97632e3c533403980722e22320c03f00fd0e4e248819f02fd07760ee864087130e4c1c4439b80ba0e6a5d7c2b704ed112e21c85810c4503062258bae817f0cc419b834c8003030400080be975f077c2734bad8f4e09ac3e74bab886a05625d4c3d313ad2e9e288865c97430b0c1174b7b886a05525b7c2bf0a2608b25b2c2bf045d2d762d98af696a304bc0ad4b4b96aa017a59dc14f13252ca62188148961b076c0bf4007800e02f2334c47f05c517460ed85d0800f2dbc003465f96f60ba2318c0650c61196628c84ba866710cc0a440918666024232bcb1b1711194e02c81db092205fa326c46f095d191e25082ec8c83190402f45d1817a17440bf46418c1217540bf463183ca128c0c3462f8952)) (q (ReplayFast.packedGroup 6 0x114578800115de12341ad82e715bd00de02e8a3d00a20114578800115de123401b8adf079600045778af103060114238848d00ba28f400c8a6700a200dc56f8097095e2bd42838ac30a06009c03e8117019e2b94538844505862cc42bb81470ac1025e163815f00a2009c31a86330c6e171c5aa85990c360ba403e80f5012e15fa047c59b00f900de02e8a3d0032299c01b800115de11c402e8a3d00a2011400c8a67004e2bc4246818300fa16542c985990b8e167c31b861b006212bc0db8ac30a062bd41ad8a71011602f40ec82c304550116022808f1511014e1ab83f6808b0064533800115de017451e82fb15be0c0c572804515e21734254835b155a29c402981e101160ea40de408f80022bbc02e8a3d06062b941808ad9021e0682036c00115de2bc402e8a3d00e601b455681bd14e1011602e8a3d006f033c31c401980022bbc02e8a3d00320bec181830115be2b9456c808f08b20e542e68794803300045778019153e11c4578848d0306011401b80838b3218dc258404580ba28f402781dc806f02fc01b8adf0306017451e807d008a2b0c0698638808b00045778019153e11c405f803715be060c02e8a3d01822a24022808f15b2020c53f811d15ca0c3c1db8b7d15e9020e021813909ba08d40418b888183017451e810f022e045453f8ae5159a04e422282bd02b5011622c805d147a1734572811d024229fc56680430272038412280ee803302fc01b8adf0306017451e8045003229fc0ed8a71009e030408e807d021e2b940698a89158617340e881608183076c5388af100022bbc24681830b2616640bb863d0c6e2b0c28380c1095d077e2368312803300640eeca7103b700dc1ad8ade8033011405f81db00322b0a0edc05d147a013c578800115de12340c1850703be034c03e85970b32177c31b82190c9a12bc0db8ad908da05ec1278af280330744126801882ef01142cc863702ed06f60f08392817f00dc56f805d147a00ac0168a9f15b21224047c3090379011e09c80e1049203ba01bc05d147a0154578800115de12340c1808f004a011c022804315b22a7c53f846f172e2bc40008aef00ba28f402a848d0c8200045778af115ea141c561850308de060c2e580370c362b340db8b64811f017451e8af100022bbc2468183011e29c402d86070c6e02fc5ac80d315862ecc0bbcaf100022bbc246818303a205dc23584b0817f0004577818300ba28f4015802d00522a7c56c8a7f091206f418d839d15ca1804579408f811e017451e80bf005a00a456c8a7f06920d3205fc08f00ba28f405f8ad90692076c1a68ae5023a29fa0edc38f070a0d541af83f6817f017451e805515e20004577848d16f2023c0008aef08de2d5c19c834d14fe0004577846f00ba28f402a8af1091a060c0878a8916ee05142578507158602365988af48003017451e80bf1586023406a8a6701462b64016800106b62b7c18c818303ba011454f847b1712011454f83190bf217fc5a5858703b62ab20eec05d147a02fc561808d01aa299c000835b15be0c64578849500aa060c10d81dd1559086e02e8a3d01462b641ad8adf0632015407e8a9f03b6129c2e241db88f6017451e802d02de05b411a81b7003229fc087803703b62a22051c47f063a06f2046c00100ba28f40468adf01460be417a8ae515b20e5453f805d147a043c5448145088a078e0aa828502b1028e0518ad915e2023456f849500ba28f40c181e3153e00ac5ac41e3809a03f20dec0470c51028e578808d15be125402e8a3d030600b45ac408d86b60002044c36306c9000605f8ac315e2017451e8a71009e077c06980010b9e2d542cf8089155a127c05e808b14ce023456f807303d6061a000c001159a033402e8a3d017e2b0c069804f03062bc42c9859d0b8a01f40798a670116028c53f8583021e2b7c5448495170a174455640a381e6299c177805d147a028c56c82f505fe2b7c572844507c20ed41a883888147033423f804b00060b8c54f8339037a028a079c2ef019a0c6456f858314fe010c0018a9f01e60c6456f858314fe11ec0b7816d046a072e0db8018819b017451e8025005600a454f8a7f0007120412481788003017451e8001005a00a456c8a7f072a078a000c31514ce017451e80bf1586034c57881df009e060c12185950b26171c2e78b550c7a0224556849f011a2b7c1888001064a140c5938a9f00060014579408d8632016a044c4970b09001611f80cc800711f42594001817e2b0c57889f313e2060c0ef805d147a034c18a804f048616542c9863d0b2e177c2cf8001017a0014001808d0396140c18880890b9e171c533841f054a13842ac8b0d0cd62ab40b48073164e2a7c1ab8351061a2b6423d816f046e09fa0e5c5c70432086c19282a9083e1564335866f0bae09fc2e181cb046e05040b78255089a08ca192c4e908a213aa18ac05d147a02fc56180d315e2077c0278183004e022c302824380ba28f403e8121022a046c5728a8914fe0c541ca8adf05ea2b620bfc497004e033c0bf40cd88f205ba05fc24305de0c9454f805d147a02fc53380270cb2060c578831d06222b6456f847b092a2cf425385c50bf203340b6432580ba28f405f8a67004e196424085f7166e2b645ad848b093a2b7c2f4832515ca129c2fc811d08ee048453f8af3159a0124125817896b7) (ReplayFast.packedGroup 6 0x2b0c09c844500570ae40ad4029804e2b64000805d147a0bd402840278032012c0018027072a2b92001c019000a2ab402e8a3d0322066c0cf8a9f159a000c5774027804e299c01480a315dd00a60138a6700320014556805d147a29c418180370052034c56181390692002c0db81d1153e00ac289861a805300a40138a670032012c02e8a3d14e2013c03e8117024200ac5448acd008e2a7a01bc1df003100a602e8a3d0b3218dc01b8aef060600a201bc0270146299a013c019000a2ab4538805d147a009c577819f09220e74579846d006e2b94181806c806f0e5400c4029800a2ab4248805d147a067c00c81df0961009e538805d147a033c013801900960014556839515ca020c56f849905f22d640c880fd153d006602e8a3d14fe014c53f805d147a1e4c00c8aef006e2b0c02e8a3d005200145568a71009e000401c80cf14ce0af4222851500862b64180846f008a0c3c56f805f0c0618242e385d507360e4c0ec822a808b00041bc835906722b7c2fd8b5680870c6c5db403980ba28f40878a7100322bbc02e8a3d0052013c0028aad033e016c03e849117062b7c000859516362a2403883b70c8e0c2c02a4037800a2ab402e8a3d033e00a4538804f0002034c32985d30b3201f4087811d05f62a245728adf0942173200cc05d147a00a40028aad14e2013c000849b00322a7c0c8858315be126432f8ac301a62c342e9859900fa0bd456c850f16cd00c602f8ade803300042408019174e2b0a00cc4810002126c02e8a3d005200145568a71009e065c069858315be12642c284b90ba60bbc2cc807c800b017451e803915de00145668b8515120c5c01c8aef000a2b345c280191586017451e8043153e068c018803715b1010e0248002806f2a2402e8a3d072a045c572403180722bbc0028acd019a00dc02e8a3d14e2006456180d3009e00c42e5859900fa0bbc25d4031800200dc01c8aef000a2b340218af308f2033402e8a3d14e2006456180d3009e00c453380f30089001602e8a3d00322b0c0d68065153e00ac01c8aef14e2013c06982430b2a171c0028af30242046c0d28ae480cb017451e803915de03f402483ac808711f432e403980ba28f400084a3007229fc0218b3900a5010e02e8a3d0f2a00e602d805d147a006456181b114e2034c00084a3009e010c037818904b22b340328a9f005611c403e85951636171c01c800506262b62032c049049a05cc14784dc8087016c02e8a3d14e2006456180d3009e2a24021808d00ca0094015802d153e0c8c56c406580ba28f4538804f00322b0c069805b1512010c04681b100fa16542e3808f153e019430d81cb14cd023e02d805d147a29c40278019158606c4069807d0b2a2c6c5448043011a2bcc236804902f212245c48ad8811b2bcc236805d147a06c411a80970b2a171c047816f0119023e02e808f1479025e02e8a3d00fa023e015808d897a2a7a02dc05d147a0bec0418ade80872a2402e8a3d0086092c04b404394e20064561808f153e010c04680ba8087017451e81b10086012c5338ad900ca0c042e5859900b502ee02e8a3d005603bc1ce839702722b640ea8ae4811f0124243824f02f1023600084a300260624130824b175d020e1ac800080cb11c4018404580fa195c2ca403794e200645618001006e2bbc2868af4806f00042518045006e13d40c3403780ba28f40378036808b2b3402e8a3d0362140c069800109ea0004251805d147a013c0c3800900e62b7c17d848f008a2a7c0158471011d0116022806514cd0116247805d147a0bec0138b5880330004251805d147a079400c818700120114288808315dd011600081e50946017451e804508b61404217855d011a2bbc2408a9f034e2dba046c00103ca128c0c3800900ba28f4041c1b30356073c56640458002079425181870012017451e804515de06cc0d58acd07922a7a022c65d0001006600081e5094629c400c8aef16fe14440398adf010601142ca85c7011a197204bc11515990236000851100ba28f4235845b090211f42808a9f15e610bc015816d02de08fc2ae81b7159a0afc113408380ba28f417782f5064e12da00cc00114e2017451e8019008a0bec028c35915bd011600081e500ba28f402d8a670a2a074c15c822a806f0454544401980ba28f4538804f00ba28f42c98b5500020794251818700e62b7c17d8650800300040418a70800300045778af1030601140288a9f15ea0064533808d006e2b0a046c471091a141c05d8030806f00dc54481451661020e0008aef00a22a7c23880450032299c578848d0306017451e806d8106016e013804f1631015616c8ad880a7046c566405180a2164c5aa804515e20154036805314e2016c56f406d812e014202ac05100ba28f402a805315bd014602e8a3d00a2013c02a87e080a300dc544804500ba28f400c8a67004e060c03e80cf01aa29c45618145011900de022805d147a006453380270306014401b8a9f00da01f408a84bd01aa2b3456182bd04ed014e05e8ad90612014a05ec5951636011402e8a3d0032299c013800105b22bba029c00115de2bc42cc8637008a12340c18109068a0d0c258800115de11b4579838b00a501b62c9859f16aa173c02e8a3d00a2011400c8a6703062bc404b8a7100b6022c067817f15be2ab403684a91726061a04bc59316aa))) (q (q (ReplayFast.packedGroup 6 0x23640b581cc895f208c257858581ce28ac53c8013972200f400980ee8b07204c0b58a9a891f198c2c680508363123c0d888aa873f0b4c166839e8aff23dc04d883a8a830da417583788a7b159c58e4513883e0a940a041e1854a078227ec409069e0fd41d34485855e2c0424244918866032c18884ff077e0f06248836b07810296052809080a7148402941ed819613d40f644f985b62c82237c46f15690cd610488b283cf0cd405a40118022286a0c4c4f909fa11a207fc37f07b6102416d839e8047040c07f802280df032c188818900de079a288c91504122312251c4a3114a083c46144a384120854489418983d6079c25181888a1f245404d88568a1b01d44034011971e00ec00880ac8a0f01d445244b9851612e2280c531079913ae03a88c689d30b0c52d44e18796072226ec2a702b512f614d82b089730a040ad44b7858629d20e2c09b036a0712091c075024512ce58482b089632c2458344af80ea22aa254c917013621620d4ca15141206a450b44518ad602ea0e6c94910462364228809b0b6e17640e644a7894e07dc0fe88a4894f22ac10488d882c318342d4834101b20cb40b044a196220aba24dcafb01b90d961b288b3042a268a02ec49b152a0174511449b8936067c0d58a8a893f0a4c0ad446f88de26921cbc397116607f44964061973a018403f449d944a2a940c88a968937282c0c98a128267027409941b183fa08544a241ad835a06c40cb8aa688b70a9420f845b01810e4e06581ee80c7018c1c94249880a092224cc113140911ae2358a24892b0314594449186620da2247c20503fa230a1d4c2a1075100a60148b0a819f296451080cf14d50ea627183a915fa0302245c41b00e1122610f846c890f11b40ac4261820e098212bc0f704ad01860308b2888ef10a42a18476890b107c5a64483852a09a415744818b92148a23ec5430ac111de278856088df09c4462446d89ea2c8a235ca5d019e29b2035c18b046d0196219806500d60e1a05dc4f10175116e57e814087db0fb41fa834e817b030405e81e0878f13fc1e343a9883e0ea2228c8d9067a208a062c0c9018911361508142818f101422681348187031c061444d8c8a2c1a1e5c5d90b6d069616d81a487931034587413f960204fa0c5cb1105610316062802280d7062c315806b0665030e061802287171bf437f8468868f0e2c4e4834712250c6e18d834e878f0e1c0658311094a07ba1afc54106bd0ede108820b11490ed658882b4875b082c1a343a98172050a1cec947017222521cdc075118907760ee8b4c872f084410088aa872b02dc0788b2887270184199438f8516056a1c5c2170416244a1c3c4330ac10df6291864b08ad0d96108821711850d8e100852886bf14f42344357849e0562193c4cf064d0d362d98236869302e41264347811a2d7c33282790b1e0ac205fc4c7017d0cfe108832a867b1014090432f8c2e10143228120865709c415a4327813e0722192c09f03410c8e2a48b4080e30a8c038421b88f2086a0eac20103a90c86165837c863b0b241974313883e0c4a021c29f00850ab6156854e862310c4188404d809a0c82039c0730c5d05ee026817a86330a9457f8667083e0c4c0a0853101e20f1a18bc3fb0875072e20181ca862b100c32781ca86270a942ac40438836010a11bc403046d0c460658148861f105c21c430d8ad6157a185c57916390c2620a83ff08710ba60838b288007050c00180da85cf107407c814085b30f4c21e42bf88720aa659f855884b310cc2ae4255968a10ea127c4f1016504de2028136849b03dc09f4249826e16ec3328552848716440a14237813a04da119c409066202d2113c8ad040222da10dc24102dd0866073813083a30c240e841e5963e154a0f0c41f0285077e202855283bb2c0415741db95f21e320e9c1d303aa1ebc0fc87d883ab07d410187b283a71ea43e1820d0f790746241834705c505de20c8176839f0a6415741cb814204da082c3ff00a104060808105004506f620b854902560ffc2c041a586fe0f6c1d041a1841201d406e418787fe04820c2c3ff02422c5c21c418387fe04840c0cb17087505fe2de843c82f316ac3164177828605d62de843882db199c57f82a50182050c26f8161816e0da20afc429172a0da20a3c37f08520bac1ed8b69078a14c40788b6a8243026c09b411b94222a740cf8a90822b13fc0f640f587f616240c040f38ad20386279855e819b06d40fb8b5e81830a9420f855a817f10042a940bd816e2cb205dc42f0abd028e54b8ac5012f12140ba40838992185c04d8082811f06d40fc81c8811b10040c040838cda073203ec29b0ab101c6271855a80db2c242a94037806e0cf2032c4a3030901760c88aa280b71014261855280ab0dfc1e2405381c60942028c0e70269013e1f38340808f133c42e4045870e0fda021c5370ab100e601c833e805300a409140398c1e16da01bc6110cc500c62438174805b19843078340805316cc2d64027809205ca00cc143000b0364001c5a90b810006000836100ba28f40028aad0032009c0c8800300922a7a013c02900ba28f4538804f004e2b64016803700fa164c5aa8005155a00041ac8030806f00dc2248af4806f00dc572805d147a29c40698ac3019e299c00c813900ba28f4090832b02b500de538805d147a033c533801901a6) (ReplayFast.packedGroup 6 0x77a0abc12f02ad00ce019833b16ad164e22485708b1b131c0f245878b0e1fd426787e68b0f132c26487ea8b0b01cc1a880b48b072d142cc457f89c60c8a121c0b9048515ee14c84191691153e26481e4848710641fe82428a8310640f2453786622cba024c049074914462d98b0a8a1f105c182807c8a1b108402a42a9882e0aa2156c20d09920ab2283c0f7053a05d2118c40707b22c1201fc231007d13ae10682b089bb0834264806d80da0ac225bc5090b16189a259c3ff0f190bd617a830105f62ada099c4030265086e01a821a82db107c0b641e587fa079214fc29f125112be15186ce82ef02e40bb44a9882e10643cd44a78c8a0232252c29905cd113605c844c87e308dc40c43c588520f1211dc3f10475128e311843a88f70f5c4e040cf819e11ec4fd80d51481128625283c285eb2ae417a8abc890b105c5a442f3944628741798a1e88f7034406989f687df0fd41f783a2860b0c1433742a9855210ea237c41705362d22236c43d07972d1415a439185360c8a1b2c435073a0a341408572857f0f5c3f1419588da06541e541b386ca1f520d7c7b90f9207d43ef41ad8dc6082c3734199882e0afa0cac1ad032a06640d78a14832b06b450b8195145106a622f846309b5069e1fe83ff07f621320cfc3fd07f61faa0cec3d307ae26da022c3910089066e4cb88fb039620fa0bac41902ea05020c7c18f033a066c0c981ab035106760c781b3033a06a20cdca0d033e2a320c7c19b08de063c0d381a888df2a9c0c88a2883372a64547819b141d11b61eb88b887970f2c5508aa30366284a1e5c3cb1446067450d43cb833e066c558439d851615ac1cdc43502b50d963df81f50f610d861fe83fb11190d261fe855083170dfc05a8351078905ee0c5817a868f0ff41fd8998860b184c21d41f396120ad20bdc30502f607cc450430591aa22a410487bc831706ec0c5427f896615420bbc2a102ed07ce0f981f70f4508ee1fa8368847309c413487a083af184c21e418b83161ea4103879e8377082c1008211113d06e61eb8077060906c61e9899e831707d40fd879c82f707f40f987ae8273062c0e540618142132c03040138b662c0c09b81df0126075a008c071162a02fa001c4b900262c74001842f0aba14c40088138800700440098b1d169e0e740d888950736251c4ea82a1083a000a09cc973112a251c4c582a104720d22041c29d047100460088083029612e41b2827708dd028e20683a081070044041828f045d020e0a5801182b60a0c0ad828709ba00444d389a3107623dc25c88c50106255a008c8c5056e0042041c21502d6020a009c9e500260a3c0ad82830025009605c8002802712e44b98013004a0a4c26e402589460a6c15885ed054e08bc2a484b909ba05ec48a89ef0272231c0b58a9701460094018802703762b1c53b823b04fd04e658189ef0992028c2a78241043229dc0dc813914b905ee153822f094612e4461891313c205ac1a38097952e00ee018809716c605ec01384fc8027164c00982851349004e25184b9118a00ec48a8287118a05ac25184b90026143c15e8024807708bc47b857f00750c662148318864f0a9c0ac4275820e0c4212bc40d016908e62df85e30462099c12b42298852150210cc5d704fe08e40e341ef84da0ed402841d78986075a0e6c2a50909071610b8086817b2bfc33380bc82fb081406c4171840201aa07dc26d09420142064c361165100fe07d803e80c72bfc33381e1018202dc031408f84da2692031c4df03dd018604783cb039500fe14f85370caa010a01ec56b049d004e462801189720a0c008897510b2245c25480e7026216dc2d481a08023004c008822105860a0c25c858704de00f440988550992160c04b8ace807b12e42c2850680230a0c25c8011007a1434409826f041205ac13a403d802605541418011007a11b4251826f156900f614180110972167c28884b6802312e441788e70412167c008403b82d6009652e8b63152d004e10c8013058605540128859097225d4073826f09d628ac53c803d00c1009642b84b9004a167c4b9839b01ce28ac031803e804b071425c85ab004a01d4073803b01e22ca4064803f94562e4453c403b80ea00a60738028804b08a40db871b0e3a25c44bb807509c628ac5688631155201840be8025007600fc01e804114be2a6c53c8ac9012a11ec2bd8170838b12e4492826f095d004e10c81b1097207144ba885909d609bc00941c5843206c425c8283039a161c0e2885504de165a0e2c59d0b6e17640e28914839b23640e684c91289086625c84a703e2088c19389751292216448b84a9038a176c2c68218864f129c11182c310ae07c425c83270b3a16dc2ec85ad038a09bc28345ad89722364137858582d6026c2c2432783e212e449288e7067a06d42db85d9064e0dbc4b244a78506129c25c85ad105e204c0b5850d04de09d650d8275152516b614184a7097216b42d584b70023239c04d8075002116b614184a70b562ad2008c01114ad07160b581c4896f12e41cd84b68b5712e42cfc26f12e5004e50d80e7002629d22cec40500a1166e25281ec8b330a5415740bd854a02f22cbc81302d6132454980971565165611b8645017d164e25c8972896f039c50d8013096d161652f8b631535141e28385848b0f12e441788e7065e25c20e6c4b9124a)) (q (ReplayFast.packedGroup 6 0x16b42f58667008515c6134872a80871d8c021872a884b15a412740f3884a03ca0e1c53116d107060e18269038112c625882ae89af28d4542810f14f5134e1fe8438891f038c118445d87720f8215dc2bb0b0619fc106869685771a1c39d820f0ded06fe2b881be83871bdc13486f4837f1c3c136872483530a1c38182bb050a06a422e81be83831cbc2648728837f059c0e081bf14ba07060b381c303822a5a22ec00d003602b211fc16902ce294c4fa8191149906a60d4823e856f286c0c88aa0847f0a1414086730d421a0c202848f03bd06a61428281001a007c0b3801b015a06a422e80ef09ae134c35686e50de21b8c09b840501ce16ec33282b7047d135e00f800d01de05a40b382090a7e01d44ff818d140106a6231845f0b0e135c1b781a88b0f0aec562410d82d2005400f825f0219160e10582170e0115fe14c829b0dc115de006801b052202b20c7c16902ce063c356457184ce09a4388454182d2097229fc6f301ce1aba29dc543077d134e371809b0d591306361809b0e050fce269855f07e61302279c4f30ac1149604f809d1031146e2c387b10f66131c3db451187a610e21fcc53f0a760fe2184c3d3061113ee20c844c878b0bac1e244f78536153225bc5150b5912be0718510892b2bfc21f446d853611a620280fa88cb13ec27b83f888bb003400a807e876b000c34a402384160ed4090400f801e008a0c4c00f0311104e0078494818b003c06240c3801e030a1afc00f06bd04060078100881f003c29243f9801e11a21cfc57100050b361fe841705990c36186839f11c6131c474439f899e13244b3430d92d623b4265897a839b09a40e642f584da15ea178c2171691028e458826d116d004e10582b0801f004c25786c7001e0f3c1cf800f079e0bc407680a285e3003c21a845d08ca16ac2978413085a10ac17842e7842e11b2007c2f50e820b9c25784350d8e1a7c3c1800f061a1b7c1fc877485cf1a7c20782e70ef9103e14d841707fa2d1c10886ee85cf12bc363829b05ce103c15781d783ae17ca187c3ff061e2d142d644af886a0bd45a844a796ba188a173c0ed0b3d095615783fb04a907ae0f881ea801f1db4007830d05ce02ca207c2f50e8209b439142e785ea15e42bb8433082505fe15282e707a605fa1e4c41700e10d76151857e85e31db417885ab0f061b7c0a38748860b105c21d42f5850e0a142e542d389921502168c2a505cd0b362c48552832f0af40c74021951a2a4c0cb8a0c801f003c009c2f50ed9003e26f82d1001e0b342de839109be0b44007801305a60b342de87350d6e105c010843a859b0b4416682930b8d0b3600982cc85a71a441ae868a8027003c20b82d109be0b4c00982930296171c182401385a6003c20b82d109be16f42e283230876103c15186210cce105c1e4870d0296004c359440f8862178a166c00f082e0b3421d4305860a0f2606084af0ab5003e007830d0f050b3600784df0c42199c16641bf837e29421aec3fb07210cee253810485e7082452342d389ea003a168c36f001d0b362ad829b054613d4384400f85a21754007844505a2137c007833b09fe0b4c21782cd0b910b4e3b6842f079e0b4c3598677040a056c14386c905e6131c29b86bc86770b4421786c100261ddc166800e85e712dc21e42d1801e11141ae82d105de0de4169853685a30d7416883790b820bcc2078b0e85a30d74007833b07910b3616882cd05a60e24022858286770dac3b683cf087a188c58185e3050a0cec36086bd017e1b221e4c3c902b50cee00985bd06761d6420b843b0d4a00861a68622801f177c1e48021001e146c14680ee8bc7102c58745df8792172a19dc33b0f090f261ae83c88b8b16f420b832308760a94311867b0d560d3436a439f881a0e7a2d1c3ff0b8915ee2528b01039d0fe610b857b07f2168a2edc3d301f205d2186c30d0bab10bc1e445d3968a0aba2e8c39d0175173e2b180ba861b0c342e6c2a70735172e36385c980261df2186c42f09e20c343a045c787fa0fec3ac45c5886e2c5c08245c188222c3a2dec3ff07f61af2012c2a10049153613682ae847f29245238a45047e06fc2a640a3859a0b4c051459f859a0b4c295858388160e9a28dc2cd05a6102c1d0441388262c3a28acb110269129e58b843c88831454059433b80261b2a179c74b00261ae2178c3d70ed90b3e0eb866281fb10ac1fb40af8b0610f2009c2f500261db2040c59f1615007625381ca80270b34009801d0c4616cc5818b0b026e2c1c0ef80e301261484220401d887a0f3c2e04013801e04bc00e80af0b7a0bbc1bc801301021d5c11b869e810316f416785b30b76188c332843d03be0bf417887570676298428b8a6280271014009862308760f9c3ab869f002f00e411b40138b7a0bbc2d98017002604142e24017802e003c04040139606077c2d981370b7a0b3c00782cd06ca2b4c51782fb15ae146c17981c101aa1a0407e80128b8b1a1411b871485e70b3c1668abb0a2e0bca121c2a10485170e202803703bd170616682d31642031c2e045bd8b7a1d241b987750b2a1a7a01cc09d00711706204839e8b7b1d241b5875685eb110c17a45ad85360aba2d5c3d30ecd167e32281de818f148407180c68883130c27e42f588822c3a179c2f505e511d626483fd0aa500ce23a80328b2714742c945979626) (ReplayFast.packedGroup 6 0x1cfc12283fd048d008e0118536848f0a4c3bd4245882a10e4316858f05960b24123844b04f60912123c27d048b0684157423f84da0b2c16481a304f609f422540238706008a118c0170ed508b60a58678840f159458e41ab817205f200bc017040e1cfa00bc151045a06ac118840306ea005a0d5c22d0d8a00e419c81aa84630dd435f40178d321afc16282c9002d06ae103868f0cea06ac0c886a282172c0c2d98b0b02162c1a103c207045b0db43aa420786ea081c3b940fb81f62b22103c0370ef60a4c1034037858a0b2401b4207840e04f45b84207840e00e434e4191858a0b240c8421f842e01aa01bc401098e00dc05f42078dba053436241ab850e1a2201cc2c5059208dc2018038835314ac1f741a184e21bb20cbc2170055064e26381de8323131c2e14189885a0152094c07504de04a2010c021029105a60a684b882cf10f40bc81a081471874051415d88020c12086c26704d2256a080c3fb0609031625c8960818717cc309810c8057131c01540b1848212040b7400d801a08c2056c00d08c901fe00683f8801f0034007407d801a062202ec00d0825008e00680c480430034061401f801a0d7a00dc00d02010056207800d80fa1bac0b380ad02d2007c006801500fe01740cb815d0ade057401080b104ee0a2c010800d002a01fc05882770512008c00d415d804202c41c78276815b02c40ae4021803e1bac0068015015a01fc01040ad8dd6007c138826f0e7a1c7c14481a88037003400d80ad0dd6007c37b86870d6a082411f407d816201f40aec6eb02ba081c104868680fb1bac00f8169001a00540b3807c82370e7412740b1803e0a0c0d440638236018c5558191146d018e0d581931431014e5a68b01056500ae200806c803f014c1b7802b00a6088410f80630dee1b9c343822d003e118c22f8169001a059c00d84db01621ccc267809f149e29a452a851903262992031c2450056014c123822d043e07c412584f504ba15fc15885ed160617ac0b4825100c61c141d6875a84bb05a41c942518da60234366424b86de014a123c05300560914116821f03e21a9c33f84bd0bda2c0c046836f0d190916029802b0a3a2c72116c01f0ef1014e15c822f00a6088e21a80ba831f105c2a7413f87fa1324321405380a60b0c09f801f0af104fe0298ba10586007c0c74053803e0ed4029813f031f0a3c011873c827f08bc029c02b003e118422f800d002a0af410e815100fe12d4029818f0cfa1bc4371832f0dd100ae15c802a81ef0acc07b813e81770a3c0ad402b845a00ac111873d00560a3c01581f105121a6c361871f06de1bac13580bb0569043620b83fd087500ae15c802b175608ac00f837506de0912015c10d049600ac15c822b0d0e1bdc3838739019a0ddc399402b821a092c01582470d62052c383424b803e0ae43a14247821a00ac1238687029619ca123c2b9021a08ac37b80cd06de1cca015c435025e00aa122c46308c2117c23386950ede1c2c1c580cd0ea1063607885008117131c200829b00d901361fe806c804305a40b38021031a0ada024c04d009101e62be84a080af12b403c8306800f015c0458006847b0e0429b40ef868a0d0c07741f3841a07cc2a9404380860412118c00f0621044e2f585ed15fe16cc21f81130269070621a8326831b07c40c6403f84ce00fa0dfc56307e504ee09d834b001506b61bf83db0789068e2e9843882bb068c0ae82830e79068e0ae8291034604bc153802302b5068e14786c2803f007c34d415d83e206a40ae867e832f118422f84b4831b05a40b38021031a068c50a4181882e060200fc287003d05760d6821104121bda00fc01f093d04361538224803f0a4c00f40fb849609ca00fc01f050e1cf200fc375003d01f603f849c803f0a9c0a980fb003e099415a85ed0b660db403e86c281df0e141fb401f889215dc07d82a708c2003400f846705220a34077815d14f22ad452f853f0456026c04f86bb0466124418885450219057600f800d01de059c2608a51149608f438f40fb850e0a4415d40bb8bda16cc03ec2370ea5014e0b48167032d010e2d986230611008e01186c301f61de402180bb02d2059c0ae8053037e097c2a1807c837f059c0df86f5003a0df439383770e5106fe14a859904c612c20aec2710dd5010e011845f001a007c23382890085042e290848e81f7008c22f800d003e119c0218245048e08c205dc02308be003400f8467008714bc077823080471b0c0218779017603ec21284050ee2008c38182890e3e07bc10b869a80471014011869a81f709b438f82890e0610943b8832f0d3502ee07d8569017603ee00f801502160a9c0ae80fb04ca15040df40fb880a1b6c14c857b01f61c5a0aec1c11616038c1288521160e19942c7815d003e0054085816904ca0974241872a8383007c00a810b054e05a42dd866503be0574132825d051207020aec28902b909460b38251051209940aec15d05321b64366837d841a07cc30b415d880a0abc2f68b0302ba15ec36c84dd0d9908fe04d823e84c714842f684af04a1057637d86170ec101f62b8870480a70a6c20284b100a612da021c6c308c20574233854500861dfc14d86710ef21d8c20d826308da16b42cb84b10bd611cc333855b00fa12fc29a853306f9098e0b48265021a098a2b8c40500461a9a021c77f0ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc036827f0ebe276444784c5099a030418981cd0926147c29c85e7037105ce07987ef051e06fc42881730532070a0e3c2991121022e00b84890092005c061808b0fdd0646144896c811705341e381bf0116064414d81c380d627120dfc217042222f2045c845109e022c429419d87c601c200bc19d06da0122003c017000d06f600b85e08373005c22b419d80920dd40ce41b5908a0eb4408419d8186067402441a193860eb4486419d8fde06740da89d70342085c15885ed160606de05f89c483430a6414b8872833b1fbc0d0819d0fdd06d60da814d109d06d60da8217056217b458180bf029a21120dac297029a20820d0c9c3025a24fa061c0c300920db40d041a580ee036a0d0c1a106ea01220d0c851138a1fbc2ca89d6833b16544e2419193b216544e34173911e1654444417194b60b0c534416f840a021a09fcafb01ad03ee03b80dc818701240a8899e800b00140f0404f817203642d285a715fe1834027844c809301244ea4099852e0aac2f6854709ba13240da82ad07ca0862024c9db01f605c402487ef01320eb40614099851e243a024c9db02e2078c02487ef07fa082c237809913b20eb44e1849102e5026610583fd09ba02bc09f8475099209e4138826d0cc2198c2ec858b0c2607240e3850b087a0264238816f091a0f5c59241738fde0eb40b9893f13860d8c2f98613087a0f5c1b589b482e70ff40b984dc80af09c413688ae809305c43f789db01f6015c0f18191019606741e38049121a244410b803680930ff40d08048833b032c1fe830b033a012602489d8833b085c05f80370cca163c15a8271118106460c8819c8343085c144803712de271c13682e707ae0dac4dc419d833a0a3c486419d83421fbc147890711ca09b417383d7033906860d0828911ad06863f783630be6184c21e83d70512241c0cec36b120106463f789d707fa085c263806d02e70a5c4a0417180ae267a0abc20b08dd03ee0ad805793aa078c02b83c701f504be1978595120d03ee4ed81e30fde04bc0a5828301f6243a097c05713b6078c0a5836f0912016c4284095867a08dc483405b921e00744e2405793b6078c04a814b08a221443f789d70b2a2714097843d0c46015c581805a825f0dac0ce40578b2a271420483310c46189c2d9860b026e024c1b5834f033a26dc16a8057117d039616d83e107dd02564ed81e30fde02544ee83fd13ae0d744a04095829627740978941036e0ff420b843b0c462c0c2d986210cce140c2a382a3064615642728851025608dc09b8b0b160e077c04a80e508e6147c268863b063a0c841f5412f87fa105c21d86230b6621440c1823706de241a07dc0fb082e214c19789d881ff09a40ee40fb8a9e060c42740c79596187c51540c386de2712041c083169901c614d82030b7201c2024c39108de137c0f5403d8ada2c72018c1730062012201bc0c30979005e01b8017025e094201cc54301d9005e0b88231006e0a1c3bd8017079e00f41e983d70ed21d341bf80390eba03fc06384f8807300f40b880390d5100f607d86dd006e0a1c3bd854704620ffc095803d0386005c118841507ae09940d2874e802f08c401b83ff05960b24143877b0a8e04ac2258171002e055c354803904661d7200bc2870ef6064401b812f002e05520c8c231006e0ffc16582c90a8e04ac2258415058a0b1c01e819103421d3c21e86270c1606e40d2c36b0e89068601e8264832308c401b83ff05960b242a3812b089600f420a824b0d2500f601b8039007a064434c4039807200da07dc0fb0342151c3bd41a1806e08c41ff84190256070a07dc13d006e0a1c07d41718462105c01b83ff05960b240de84a282af08c420a84170ed1005620580150aa905261bf8318815b13b40df405d870e0dfc21982610665008e16e82df015a008c02e83c1070d04b614b817081f7005c0ab4037806e08c2001c579000503b62178262803710b400d8148806f1b1401b8246815f13240f94037825a1b740768781029602bc1e983d70e8e1d9439f840d034200dc1b98772806f152c00b82c50a0600dc2bc8755169e0b6c0d280fb01fd04b620c854707fa04b40e1c2c905960fac59540ed81da02bc1e9876481db02bc1e783d7082e0ff42a382cb059210ec31086230c5a0fac581858f04f604b42a88521081a0dfc1d180ed045a105c1fe843b0c42199c16482cb0a8e0fac13d81c30ab108b636887130296153439840af848a1b14057823104d60acc1fe84170a920b2c164825d047e112c13d81990a620ff421c86270c160b14163822d029606e4368837f04f908fe2a483fd0566105c16582c9089609ec0cc8531047e0ff434484390c4e182c1bf82c5058e06e413e8730847f0ff416582c90a92105c22584390c462c0c2a8862d0b1e09ec0cc845508a6113c11f84830c92148a159c3fd082e1524145871905661b5c0a5823f0e6d0ace1fe825c84fb0f6c5b440af848a1b14057826b8ef60a4c362426584661d52130c3670799092e119868e815f1d943c0823104961a74057873f02961b72057c2310dba0984390826d05ce1dcc23b80af0e590986135826504d21cb42a1826084d70b9c2e8877284c715742b084f10af1097e279857884bb0b2c164812d0832112a125c4190495094600b815a849704b416482cb0a8e0ff42c0862309a509163628231050a) (ReplayFast.packedGroup 6 0x5841fd84170876188c581816d929e023446e412181aa05841fd803308a205b40c68121036606dc1b9847a836f0fec08086230b660dcc0a581b707ae24120d9c429057e1fec175837f054607741e14121831a00cc2288161024106360b6803308a20fec0d981eb01160dfc0c6889d16d20a8c0ee41b382da00cc22880d502c20fec21e86270b5206cc045837310de03340fb809f01f6221a0d9c43d0c462c0c31080d502c212a40d787b501ea05243cc416d806611440b083cf02da04860a5843d0c4616cc06a83fb036606ec1f88121019a21920ddc43d0c4616cc1fd80e1036f04840668860836b16cc11b881481c32054070891c836703540d0416d879e0fec06a843d02da022c31385a907b622140dd886e82db2dec1e7843d0c462c0c019845101aa05840b681af8ffa02343dc416d879e10f431082570f2e0d440b641a18f6a1fe400e878c833f2264046886c832b0bac0b6418d87ae22120c5c08d1195062626384cb10e105b63338aff085205b4289831307ea06320bdc5250f1e02843dc4161850e00ca096c3fd13a1044e1eb89b28223044425340fd841e04b206fc3ff022503460ca81f281470a9c05140c98852062a043c3fd034501961ff81a280bf084c195404d81aa0132003c0df000d013604387d480672eac07e83ab00be035402681c3129e019401982530192034414d84170722143c21d85fd0341034649e83ad11bd03263d487bf036a1f22019c033037e1f2420b81f480cb017402680330f89013606a805f01a2013403289d3006e08040d9406580be034414b804d01920ba421a815b020e0ff407e8189052e035403287b9035e0582064c04d01a20ff406a805f006603242f685f31606184c2a9843b082e1ee426787ec8193032410c404d81fa10d401c80d100be0a5c06a80fd02f600cc12781d50a360132068c05f01aa03f40db80d100cb080403240d18ffa067c06887b6836f03f421a803901fa00cc3fc419990c6247c00e89d280bf03f41a3805f125624cc06a87bd11aa0734016c095011a133c1f3802c80bf03f41a3843501aa017c0db810705d2056c0cc82a303130dfc0c4840d011106660cc87de80bf035407e8435007205ec01980b3049e1f543ee87af09be017c3ec41f580661eec3df826904a9072613488f2837707dc04f80fa836f00cc3ed41b5882e02520b0c4cf009904ee0fd832a81930a5c06440d183ea11ba064c1f50561021e3ee80950f5d017e0fc80868067035402f88fb019200cc06880fd886a127a068c417012a26b2019c0d502f600cc02f843506ae127c0cc40c980be265a034c62302c2189a02fc0d500be10d40dd849f00cb06d4032846f13a60eb44f64065923a00dc48f405f806605ec21a8356806710d424f80d5006605ec21a834702b6056402f8199036e0c8c49884e31351017e0e480b280670354115817b086a0654019849f09b206d4562822313a600dc4e84033886a127c06a8195045605ec21a84d9158a05641bc80c904b202cc03282ef05d601a41de8353154a2afc07e805f0276180c0688a5d16360c7c0198aba8447088c09783ad08de27aa111c3fb08de246c263892083e707cc497820f11a907ce10281f711f1073646a809f125506664d8893511fe03344cd4195842e075410588da82f705ec21a8373093e15e20bdc43502b205ec21a81cd02b505ee21a817b066606520bdc19906ca066421a81f302f6065624f857282f709cc086842901aa13c403285610772145c0bd8085032a2aba10cc4830f5907ce06a822480bb041c2a1805c83d70afc3fd81470f2d077629882a883b31fcc2c687f8839b0d5412b41c986a6095a0e3c42b08f90356141822281a710f421d83d7082e2702068c46b01a227f406a8a4281a311ac06980d113f1070e1fe83fb127506fe14a82970f7506e628e844081930324059410d837204344c341bd842e08044a541b9821a09b44a941b785460a7a0dac3fd07f627420ccc43506f105e621e817901b906261bf842d03120f341e785310331068624983490aa60bc428f863e832303dc0b9c287002d03de0b9837502e60db407b415d812603ea07bc9d7138a1fbc00b8173133e03dc149815d0536087c428415d82ba2c744ee415d842e15944298237043e16dc2d982790bb217b409682b5122209b40c840f78fde267c0ae80f682e7056c0aec293002d04be1fd809f0996057418b83e7068218542c785dd025d0576311862d0bae163c097c12d04f213aa096c09f09960722093c07504de049a07bc941138a04b442840e1846e2c5c0ae4023886614dc1c1823d0045030e2b580e0812b0ff421d85fd0119022e20c859109f501b614c80f6802f005c4ed4057869a169a00bc04906da1fbc061808b002e082c10888a2802f1fbc061808b0092005c02b8095025e07640b9850300da0eb44e2406d85360ac42f58667120e1be4435840101820c4c036827f097e124c28f84cd09ce17940de417385361fbc15885ed16060a9c26c81a1017e241c264822f08922b12097c7ef029a016c0da4095938e0eb448840578fde03cc09781a1042e015c0b985ed0b662c0c05f828b012a21120b9c1c7056104be07987ef0342053409781b480af06dc332858f00ae0ad2045c04906da030c0458049002e05cc3f78375037e27140dc829b0532224a0dcc2b10bda2c0c2f586670802)) (q (ReplayFast.packedGroup 6 0x13640058b030b660fec07a8047012a06d2051c02d02e501a6088843502b20a1c05183fb005a005c1e98415086e188c581860d0c421864141804d085e04540cf8189019a030427f83bf0a620484438809f041e01a2090c415012a21ba066c189085e0fec1e98415086e189c2c586230c1a188430c82050a12137c2b08531019a21c404f8069868201a41f482e5075d0336066886e822b0fec1e98415086e188c2eb85db04f2045407e858d1239045631385a90c462c0c48c83250315044608887da81d3038c07580e9024a03c40104111809a00b43f78287082a11440ec40f583ba014418681de81471144026c04d01ea00b415380f705b218b42c7833f01462342080c26d05cd03d63fd80a381460a2c2e6804c814701341fd802d054e03dc1e9829b082e028c0d140d991f603d44d6404d81b20a2c06c82930099031e0fe8930809b013408084350ae600b407b83d3116e07cc03a8277018d040602687da81b30e6c026c04d005a064406c87fb07a60fec20a84370c4e16a44688325123d036614780d881bf052c44e40d9805a1fec06a817b01be0364429881907a6059c40540d981b20a3409040df90c60fec0df80d98b66188c18489dc809b0a1402640c190ce025443b407985021e42026c287050600b40268078808f011c40b40798506218420b80951029016e15285da809b0fec02683090c4616cc0e682810335013602d89da80670a842ed402d81b20a4c06f80d5006600b403c802d009a037a016c02d0182035408087e913a2262448589d304160ff414a848481ff0a6407f40c1818200b44cb41018302037e21a80c102b10366060839a81a70ffc20c829901be10e40d1811102e9030601980d90202030406a807901a50406016888b01aa03640168419139a242c2a781b681c31ffc028887881b300cc0dd80c101a700b44e940c1882e034c0a580c081a70a145bd40c3909601444b440c181aa00b43f4890b0306212a046c4cb041a030a016c0c1006600b406a807901820136026803280f310b4188853b077e2c7406583b9077a01e45d08114809b10b427983110372166a016c02d011a013406987fb041604bc4f440d381aa247a046c02d07f601340ca899104d216642f9861306e6034a026c19507f600b40268157020218b42c780d5039216b2026c02d07f606543fd8417087618b42c782390b5900b60168293011a013407080d910c6027c1fd818303960f9c2db860f0682132c4f440d9813e0fec21a84170202060c31186270c1a16a42c580d910b5038602680d5123e035408081b50c4501360c683fb0ff6105c21d86230b66072c3c64047813e011c42e8a69041e13a2016c0c101c2052c09c804d013e00b44d6404d8fbe105c026413981aa23ea070c0d50332105c09c408d811a03040a589af07f60354060808d029623ec20b843b0c4e16a43ed8325029622da046c08d01aa0fec143815e811b03541fd8199082e05ec1b980d30c4616cc58180e102420234432419987f610ec31185b301c202540e5886081c303841f887fa81c303840d041958182060613a803282bf26bc0c0819a827306644f640c38272022e13c808a818310d40ac80c301820a1c0af809f005a226a0afc0d5018221ba061c797018310d40ac841907f6057c21d86270b1616a4311860d018210ac0198435018606540d7803301aa030420c83fb0876188457f8b4d0a7623ca0cac42b01860fec20c843b0a7607520afc43502b210640c68095050e1fe2060c0c1038607da060c15f0c4e162c2d486230c1a073c1fd8435032a06bc06a80c110dd06560e780c1112d057e3cb80c18182073c06a815f0c46189c2c585a90c1a0fec21a8195123e06be04f80d98996083c1a080d90a120cb405b84df0451065631385a912360c94466415f886a18840ca83788183073c5bd82930c462c0c310866715fe035421a81af0a260784060831301e202dc26f853104520d440af41cf87f6073c21a81590c4607ac581828701aa07d20f5c43502b20a1c0fc80d50402188c58186270b5207ac490832511a508060198621044202f20fcc287006608843118b030c42035405e81ae839f0c5c20c81ce83ef0fec0e7c43b082e227208fc08d131d04664bf808d11d5037e08f80df039e16c408c8494823f2bdc06f811f039d07d644d808d10dd07ce1378b6083d7023448f41dd80a2072c47641d58c422bfc5a6898c839b01440e588ea8387106418b41bf80a2072c47741bb8856030a023c4cb008d048609b81cb1241022e0e580a109c100ce09089390116048401982870259044e1ff884a8117048401981130fd2052c045888a83670b3c23a41138226035409080330fd2242c0d981b7850e27420d9c9cd028f0cbc42541138066114409089d3036604840198113006604840d9814702ee06da0a3c1210fd1044e0898147036f052c44541b38066048406a84510fd2274c485884b082e060a0b0c92300a2207a090c161024206dc0d9809f129e00b61fd802c836706dc09080d502c200cc0d987c6836f048406a88dc82430fec0198161024206dc04581bb019a06fc0a5889a837f00cc0b08121036e06ec06689e700c221820ddc1b701aa24740dd814b07f6022c43741bb902a165448c41b781aa06343fc81b3812a10643cb814b0341063606a87b482430484019818d08a225420c6c12101aa) (ReplayFast.packedGroup 6 0x6160198baa81070e6c019c283030a00cc29e811b010606240c688eb05a621ea0c6c08308a2046c4bc4189823625fa041c083030b00cc0aec4910029020e019853d0506020c07080168107020c0ae841507a610f431285af030a153c43780f9024e229a0c2c15d07a610f431285af11360f4c07c8127119d0576041879708321fe42a787b4810700cc22887f302ba005c44b8419077e14ec2988083131905761e9843d08a2225c07c83d30c4a16bc09388c880670a1c00a8177006601240c2818907fa00540a584510086028c3118627160616a42a984c310b6209c10284090662008c1b5834f02ba21020c4c01502ee00cc0a58049008621820c2c033009200540bb804302961e320bbc233002d00ce06a801508a206140bb80330312055c0d9403387fa00543e28797006604e20bbc3fd002a1fcc4a5889702ee08cc5d44185802a11444f387f9113624744a78419041e009403b836b0309062e12b8190831321bc12188dc825316d42d78128830f20ac01f881a814f0dac421409984da0a5c0434091814e024201ac2030131007e01a801e824310540904185910a26f416989be83031f442a787cc82fb21fc2a7888282f7046c47488ed07fa0bc20bac23301ed05b617083a082cf2cd40ed416588120e8c1d2838305be0082090c3d10241058e4d0847513390586219825f04b1055e1e9813984660642096c52d0a4e01f2092c0e1032104861fe858908e90466493828100922eaa07ac82b104a20340c78828809303d409c8049019a08cc09080d502321f12090c3d3128104660a5843d0c4616cc086c827030e2372024c015086a0a1c1198049029604341fe80a30c4616cc5818121104d0436143894e81eb03540ab811b021a10d409281190f5612cc3e58015050e1f4422887cd08ea198c309823301e9046609280150236055c21a839b050e05841198049082a0f4c08c812c82c3055c09284510735057e0af8834823310541fe80a30c4616cc58185510a42057c585813703be038c049811882bf203c2a7883082af046c0978125130225e41ae83ff106504ee0a5895e8273046c086895a825f0dbc066412d906a06144764125823604340a5895a81cb0fd40724121826e2c2c58381df0126038c29081198986046208dc2810235039620480e5074d046e145839a82270f2442d410d821a044c4934119804613f2089c10d0f8a0a3408682a7086a253c1fe8113023615e44a581bd0166137c32184c905122372089c10d129e0ff44a8841705360bc44a5811186de0052086c10d02260a5c00a836f052225e447584eb0be6184c0884113821a1f3c06a810d06c617cc30985ed160604644b4811181a60dac4b1410d8516173207ac0a300910386119801481a70f5c21e40c380960b8a007c2df001d02c607c845a811f023c4b9406582c605942d0405587b2015202bc407074501461a883ba808f137c0b7402d80ae05f200cc3e30031005600a828d00a100560288015019a011c016843500920f4c058898900ca030c3f5899904d20b9c08d89ce8187011c00a8435005a0124058898907fa028c316858f0906265a058c06502960492028c0b105260142058c047016200b40c88015021a265c1e9841513120a5409681a2816301440a58065805a064400a804707a6222c4c4812d0a0d014600a8047005a0144143812080a304344e283d3082a26244cb829500ca212a00fc4790161005600a828b005a007c06180f707a601440238111003e044a061c01f002a011c01680f7132e0f4c20a828f13a225a43f4890b09a609b4056c20b0795007e00f814b0029007e00f828b0029007e00f8baa80a3173c066401f850e00b40238015003e005c09680a30c462c0c4e889cd08ea0a3c485401f808e00b40ab89c5003e0ff41b0834705ea25aa00fc0a30c422bfc09c401582760a3409d80cd00a2011c016828701862114416883907a609b400a80f5109100562b180ad0166096400f84ef09aa0052061c3ff01862712028c13b051a04ec023802d00a221143ff882d05ea0a1c41c4051808e00b41ff80e101a6028c310862315fe16cc028812e81a72654069888881c30ffc09d80cd008e00b42b389c50146188c2d980e100662c740b0415788a2033209dc125073504e64cb84a5111504be4aa84a501c104961408121834e00b402380c3002d04464e687e9020225a207ac2e70f11033602389d3019a0444023802d032203d4145896909ee047e2f981158c260b62089c047132d0446066802d008e06441e9828b111603e416885bf12d222ec3f485af024d03d6023814b132d03360168047019a212c4e289d307a60c3c13888ba819b011c0898047019a030c14089968187028c31185b30185033601680471389028e20a8510808f028c1498046809b080c3f9404787f600b402382a7009a03dc1e98415087218b42c78623160610d408880cd0af22c7406c852902d903360888047054e013407a843501da0fec01680f707a6105421c862d0b1e188c581811b09060464136854d056a0a5c0f8816d03da0c4412d811f0199044614780a281eb070402340d981a2074a066c48311e5030609d83630f4d028e2e6804680d30a5c2a64047805a0354023839b01ee06c4149841501b1011e034814b050e0fec026811101aa028c1e98415086e188c2288281008d025610788fa808f))) (q (q (ReplayFast.packedGroup 6 0x3b403f833300361174075816c807f00340a584b906fe1034024800306e600a41aa82e904e601940218077010a28aa014c42d07ed003602484b90152152c01482e9020e02dc055805d035a003401f80b1012a01dc11b809d027d00fe2ce85b70b52010c03b80a7013a035a006c36f001900a60558233014e0124054802f0146099c0148595003a01140ad8373050600fa014c09d0b3a16dc2d4807701ae0e5401440ad813a2cca055c0c502b502a6055828702b5016e05780a9015a07ec02d40118a2a0d8a003c011083e15240034011883e0042003c12b098e001a066c0e702522c2a065c08702d6024a062c14b00650096102802480cb0264136802f8972024a003c1930102092432d802f15fe01940a0800702850036006839e8163003406240af801a0e5a056c00d0f8102ae00689e2815300343eb40a7801a272a052c00d0fc9028e006898a813300344d24097801a239a04ac00d12c9024e00689728123003448b408f801a2422043c00d1229020e00688a480fb00344234069801a1e2a02dc00d0f49012600687f0808b00344ef4043801a26ea01fc00d120500e60658152806f07fc0fd87d88067003442b400f801e02544d44023801a0eda010c00d11ee0cd43eb4017801a023a009c00d1189000e0068002801f085c1058918801b046c010812f001e005c20b800d00460354009818311d1004e06a800d0026008c007832f11d5008e00b84170026152c00780d503021eaa006c017082e004c2a5800f001a03540af40178026003c00680210fa620dc4be832f01aa23ba009c00f002e008c20b80130fa2060c06a88ec8047003c0114017801e0034419400f802e003a009c2870065003e01b84170b4600e4009800d001e10f431285af062203c40938808807300343c64037867600840068862806700341cd401396f6003601080cd06de00840668157006e00e401980d505260a6c20b800d02f6075c0094037801a046c01b80d50f5500de006811b0f9a00cc01c820d006e0a4c3e840398072052c01f8417001a046c4ac828f11c2153c149895c807f00e4006811b004204ea01cc0330042033409c811b001a05fc43d4033801a046c011c0211301003601080cd06de00840668233001a09b40c8841507a6008c14d80870526279c1e9800d04da0b9c3fc402387a61054006826d00420a4c01187f713d60a3c26980ad1235008e1e9800d04da008417387fd07fa0a3c05787b8802f0f4c092400d850a003200ac2931135003608880170a960084066800d07a605da006c021002e152c00a83fd082e033421c862316060a3c00682330045003600a8417002e152c0078021019a0b3426183fd08720a3c3108619007e016c019833106d6032c2188311014a14dc11e80f106f60ec4172836900fa0b741f680a9001a260c4c2812111e100ce0be88688047058c47a4017852626b200ac023002a049401080df07a610f431285af004203e409388d0802b00844d7400f8222005c0108033082e033402280390466003c06a88210306235a007c015086200cc20b8021019a011401c80170092010c1e98187104a10f431385a900d203d441481e509860dac40e8537001e0854401400f81f6069404980b707da2ca4048800e80d30f4c01c8017008a10f431185b30522043201cc015008a00840668017009200e43c340458042033419880150862012411a8435029601a407080f707a60a4c2ba828f01a208ac5608389008a29dc5638241012d01a600a814b0066005c02487bd09ee17cc30980e105b21fba019c015002e00844a68083006601a40664083809200843e480cd029624d413682e707a601a61198942802f0084066836f00d200840668233002e0f4c0b94017887a0054034814b002e012431086230cce16cc082811280d30084066806904660b6407b40698042033400a80170092188431686670b1e13dc1b783c91351005e041854b004203340bb8021019a005400b80690092020c1fe854b00860f4c05186230c4e2c0c2d485530986029c04c836f10bd026603b8021019a0dac20483310862081407d81a5012602dc1a78b2905be03bc5a980cf0b2628d200bc0150296005402480830a9600840668233002e10541e98099135d020e00a808302960084066804904662774010804310c5020e088843502b60084066817500d20054024802107a60a4c4d8810113d501a60348021019a0054024878f0073010c01c406980d2052c00a4069804203343ef8039002a012408f8068806704640108043105500560888033002a225a019c125002a020c019887481070054010889c80670f2408a866e802b04940bf80150042254200ac03309f62bfc310801505b204e2019c7c5002a00cc01cc2330fdd00ce01187f309c602c2011c7fb004300840c2815d00910086019843502b60a4c0708185086600e41fe8083002a00cc21a80f7082a0f4c05186210c4618943168619160616bc2c785530aa2130c290802304da026415a80ab02c214c420880e901ca0fdc1bd8383076603c4010816501520c6c1f040ab8f8a082c14788dc8047005424880330fb603dc1e9801508220cc4011836b069e264c1b78093015601dc06c81788073005401c889b01fe00cc4d6826d052e0abc2f98613002a034c1b589be81ff12444a74039806626b421a841905ea03fc4ed8039131d) (ReplayFast.packedGroup 6 0x212c0168863007a021c2af8047104d00b6003884b0752209c10e80bd0cb602fa002c861008a001c4e88005042a233a002c007013a00144f6803d129e02e40164005800e02741d48005129e02dc10e8b43017a137c2d285b108b6037408781328087001c0a982870092011400d8595123a083c26580428093001c4308815041e1324022804380f2059c00584d902e10106022888a807f001c141801a8023001c0ce801080670a344ad400780661f6c0228031007e155c1438006807f1fec03c803f00621e3401e87c5008a1fa43f9806105061ed201fc7db006701e4019828d008a1fa43f9829105261ed43c6820d09962eb4029403380f21fcc02287e90ff202fc332858f00be1e9a014c099169d009e02e81488027009c02e805a801b01d401f400181e2028c0004009813e083427585f10b5200ec0174001810a01240198013001201bc02580010126045c0c880a1014e01045ba4001802601e451a8ae3012201dc56e87f303a20004282804c8013011401d806300122a1c04a808b01062a04541800d140d00260048329013601240144009809200ec5038a850086023c5408a83001201ec064406380922a12014c085150a281c021808315022a1c014806e807f085404e849b026500ce03c84ba803f026c1fb40078ff61e3400387f88003000400f804900fa2b840478ae6805300cc03f40018002007e03e8a3e800301f4000804300922b9a000c0450002019c014801f02120d6c1ac80730012018c057803e80530d44014406780fa2b6a01fca9d14de2bac5558aed14fa00fc2fa821a8003022451680011476007e04d83510731000604b8a33003e00040208066803f147c02284ab0212284403d858500c6007c50180af81360d441c6409780d628fa044c049010601f4573406980ee01a43d34051935e0b44440402780f60dfc04440138026009c571809715a9010603d8050801b0104006405780ae0032014c029001902ae103800c807b00f400640a982160032053c421001902961ef800c81470f74006409b8846003204cc5650019021e2b6800c8103053c006407d8892003203dc443001901e61ba800c80df135c0378499140d01be08e811714e501ae223800c80bb0f64006405b8a1a0032024c445001901161b6800c80770dc4006403182a20032004c2d7001219a2017c07701b9003600681e2804f020c0218ad68027028c51a4007800e1fcc03e80130f2d001e00387e9098e01240a7808101ce01e2003c7e9054a001a00bc29d0499004e1ba813d02aa0a141ba8b9e801b003414184b9002e003415c804900d601740098209010d005e00682b9029601245b18027006200ec14383cf008a01ec01782f3002500360ad800382d200340a680490296005c0c8805b00ea09dc001808501260f845134003829a0dcc024814b0526000a02dc14d002500360a6800c80670d0c1c6402f805e00ca026c35915d100de01b87db009a1f1202ac9a911f6132c4cb402f81ce00ba010c0210422026405280a70136109c010805b03e20dc4054806f020e0152037c0a5051203dc0498489042a084403780cd12f102a60f4831104ea040c17640a78042082410888fa813700841048211014e026c47e40a78042085410880a5052212244d54021916e082c453802109120292010c2170042003c14888ca804322dc05380bb0041029e10580a5014e02a4453814d101211b414488b0815303cc468406f829a01ba02dc0a906e2016a037c805042a20f202dc05b03e201ba054c0a906ea029a054c0a903e2016c2438378815307c41b6805b00df01bc0ac40a7814e232410889a8814f085c10a88b6814b089c10880c6814728e404a8a2e814328d451c808b1461026e14888fa806f06f401b40678126064202ec09b00b9010602082e308b2019a04dc449152d017654b84b900ba0b04549407d829e012201bc09b00fa1e8c01b87bc80fb01f410288a8813722d403e87f280870bfc02140978602010a04ac2fd0085024e1ea804281230bec021408f85f2010a045c2f70085020e181804280b309c4091403783fa00da01fc059007d01fe23f80c280ef01dc021407d842208540fe892e80cf019c1a8802905d901ee40a8083012e0334048406b8196004a034c07b0085014e045831480871f8c04a80431082014c4e0807f13260a6c4d9806900d5010e021807f1326023c442836d00f9023e0a6804280ff010c03f8375137901fe03f8287137d01fe14180430fc62414197807e80a7010c0478b3b011e010c04985690aca26f44df87e3012a26cc2ca8052812702543f180431366024c4df829105262414420820b046e16dc2d985d90bda0ac413c829701fa24dc07989bc812726cc3f1808f0166137c04981c51379024e127808f8136210404a88850086023c4c9856d012611444de409b812a22140218151011e264a049c095136622143f1809d046e16dc2d481ab012502561b6804281272c7449b408f80fa1f8a03fc151108101f603e89bd13660a640cb89bf043e0a4c420407d86ea010a034c2111171019625283310315014e0a688408047107c029402180460082022c0ad008a023a02ec09304de004a022c045014a02840344045813e026c03e403f892e2e1a014c4070169006e485814713a100360068293001a052c1bf840d0092000c1b98029066e079c1aa803f0ae6)) (q (ReplayFast.packedGroup 5 0x2c4e9400f808a005400680050002020400b8939018217ac2f686670016274c008848b01ce03dc4b480a9051a2742005c005001a24e414b800f00160a444e88469051225a2005c0170002000c040800b02ce007400d809914b900560068001008a00541e389d2802b00040408045002a0c44078800d001e001425e85eb0bde18642d7802112d2007c1bd837f047603dc01d82e50836024c1d8402180020c44078800501ce013445d401f80f6011400f85f10b5217b42d9800d001e008409b8131005e274407180a503510086000804500060a240b34015801a003c00280010102137c27f89d3053612f42f585ed0cce16cc2ad83e3083604d40f780f701c625a41bf805d025a015a007c00101020082006c0010102008402185b70b5200c4003c035005900160008081004e000c41f8045132e01044d6800501ce00ca002c0010102009c0228997000620fc00388b680030114002800f0032000400a800d131201b4011803713a600f449c400d800a0a9c0a98005002a0a64006800f00920a4c147891c802b0014007800110fa222c0148801052a012400a4029801e00140468041005221ba000c00500020a9c1458152800300141538153051e000201ac03b00d100a6148889a8003003c0028001111621bc046803f002a2002000c047121625a40028299001e13ac2f58aff054e1294136800101ee274c014853b13a200d449c4047800a0a6400780470092003440a82931239003600780090009001e006800680130024003401b8036001a017c02f000d00860108006809b0164003404b815a001a024c197000d011e10f8006808708dc00340418b2a001a01fc3ad000d00de05c800680630274003402d81ba001a013c0791351009603c885a803b01e41154019842e001a00bc0791399003e03c8005112e005c42d828f000e01e4153829313ce0a64007891905620eb42f589cd15fe0192000c2a715fe0064252851300d6000407b4017970200160228025050e01e40028025139a005c42d89e7003a0a0c48c402582a6005e03c8005006226a2002c0050062005c440401995fe052416880f6802f01e40038005006201144cb8027002e003c47d8055013e00f40038931005a02e41508018802f0a4403c8007000a00c40228997004e26b401d8077007a00dc49880b9004a05bc06d841d09be169407b81c715fe005c4c3403d80fa2c72016c079000e00dc0278930804f00140188027008a265a013c005051e00ec03c8007000a00c447d809f001e26bc01785a515fe014401380f6800b054c1438007000a200444d859500810016003804302a60014022802d0b2a00fa016c09b000e) (q (ReplayFast.packedGroup 2 0x6402584bd0be216a4003400d853600ac14888608013002c0008003008a212c002802500320024430802b052e0f1c41340098002002c00180451096009400280ab0522209c40a82970011002e002800100060204006800f028a00e402280171272002c038841b002603da005c0010102000c0078039001a) (ReplayFast.packedGroup 0 0x160004001800910c6009400280451096001c00c800c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17854 : (runProg 6 (evenMask 217) (s17854,get4 s17854 0) p17854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h94 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17854 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5070 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1209,Z6751,Z1209,Z1209⟩,(R u45 Z2337 45),Z3642⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5265 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7361 u64 64),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2552 113),(R Z3992 u72 72)⟩,⟨⟨Z551,Z5467,Z551,Z551⟩,Z1834,Z2835,Z4354⟩,⟨⟨Z962,(R (R Z5651 u60 60) u124 124),Z962,Z962⟩,(R u109 (R u106 Z2115 106) 109),Z3321,(R (R Z4727 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5109,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z6822,Z1236,Z1236⟩,(R u109 Z2409 109),Z3758⟩,⟨⟨Z267,(R Z5316 u84 84),Z267,Z267⟩,⟨(R u29 Z1567 29),Z7567,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2613 113),(R Z4042 u72 72)⟩,⟨⟨(R u12 Z585 12),Z5508,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1859,Z2946,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨Z1000,Z5741,Z1000,Z1000⟩,(R u106 Z2184 106),Z3384,(R (R Z4787 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5154 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,Z6894,Z1327,Z1327⟩,(R u104 (R u80 Z2470 80) 104),Z3823⟩,⟨⟨(R Z325 u39 39),(R Z5407 u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u80 Z1651 80),(R Z7672 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R Z2731 u85 85) u125 125),Z4176⟩,⟨⟨(R Z747 u16 16),(R (R Z5574 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1948 u40 40),Z3043,(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z1111,(R (R Z5787 u60 60) u124 124),Z1111,Z1111⟩,Z2235,Z3464,(R Z4821 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5190 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1409 u89 89) u95 95),Z7003,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u113 Z2514 113),Z3877⟩,⟨⟨(R u65 Z434 65),Z5432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 Z1758 106),(R Z7790 u64 64),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2792,Z4250⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u104 (R u103 Z2013 103) 104),(R (R Z3263 u95 95) u125 125),Z4678⟩,⟨⟨Z1167,Z5864,Z1167,Z1167⟩,(R (R Z2293 u76 76) u124 124),Z3555,(R Z4862 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1213,Z6793,Z1213,Z1213⟩,(R u109 (R u106 Z2360 106) 109),Z3651⟩,⟨⟨Z194,Z5279,Z194,Z194⟩,⟨(R u94 (R u93 Z1531 93) 94),Z7390,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2558 113),(R Z4007 u72 72)⟩,⟨⟨(R Z559 u76 76),Z5476,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u104 Z1845 104),(R (R Z2864 u40 40) u64 64),Z4380⟩,⟨⟨(R Z986 u84 84),(R (R Z5677 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u106 Z2166 106),Z3331,(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5113,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6833,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u109 (R u103 Z2419 103) 109),Z3762⟩,⟨⟨Z291,(R Z5329 u84 84),Z291,Z291⟩,⟨Z1611,(R Z7587 u64 64),Z1611,Z1611⟩,(R u113 Z2617 113),(R Z4047 u72 72)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5521,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u104 Z1863 104),(R u106 Z2989 106),Z4498⟩,⟨⟨Z1004,(R (R Z5747 u60 60) u124 124),Z1004,Z1004⟩,(R u106 Z2188 106),Z3395,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5161,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1347,Z6906,Z1347,Z1347⟩,(R u104 (R u80 Z2481 80) 104),Z3842⟩,⟨⟨(R u103 Z344 103),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7696 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2749,Z4184⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5579,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R u104 Z1963 104),(R u45 (R u29 Z3121 29) 45),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R Z1119 u30 30),Z5807,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2239,Z3493,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u12 Z1419 12),(R Z7030 u64 64),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2521 113),Z3881⟩,⟨⟨(R u106 Z492 106),Z5439,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1789,(R Z7829 u64 64),Z1789,Z1789⟩,(R Z2811 u39 39),(R Z4298 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5622 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z2029 103),Z3298,Z4691⟩,⟨⟨(R (R Z1196 u85 85) u95 95),(R (R Z5870 u60 60) u124 124),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,(R u45 Z2306 45),Z3613,(R (R (R Z4873 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1218,Z6801,Z1218,Z1218⟩,(R u109 Z2364 109),Z3675⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z5300 u60 60) u124 124),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7496,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2579 49),(R Z4016 u72 72)⟩,⟨⟨(R u12 Z568 12),Z5498,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u104 Z1850 104),Z2873,Z4426⟩,⟨⟨Z992,(R (R Z5706 u60 60) u124 124),Z992,Z992⟩,(R u106 Z2174 106),Z3341,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5123,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),(R Z6855 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3771⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5349 u60 60) u84 84) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7637,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R Z2652 u60 60),Z4134⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5539 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 (R u103 Z1899 103) 109),Z2999,Z4515⟩,⟨⟨Z1008,Z5752,Z1008,Z1008⟩,Z2211,Z3451,(R Z4804 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5180 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1357 u89 89),(R Z6958 u64 64),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u49 Z2495 49),Z3854⟩,⟨⟨Z356,(R (R (R Z5416 u60 60) u84 84) u124 124),Z356,Z356⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7729 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2757,Z4215⟩,⟨⟨(R u80 Z819 80),(R (R Z5585 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u104 (R u103 Z2004 103) 104),(R (R Z3181 u30 30) u64 64),Z4602⟩,⟨⟨Z1133,(R (R Z5814 u60 60) u124 124),Z1133,Z1133⟩,Z2247,Z3501,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5220,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u12 Z1430 12),Z7165,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u49 Z2526 49),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨Z512,Z5443,Z512,Z512⟩,⟨Z1820,Z7844,Z1820,Z1820⟩,(R u103 Z2821 103),(R Z4306 u84 84)⟩,⟨⟨Z908,Z5643,Z908,Z908⟩,(R u104 (R u103 Z2061 103) 104),(R Z3311 u124 124),(R (R Z4710 u60 60) u124 124)⟩,⟨⟨Z1201,Z6681,Z1201,Z1201⟩,(R u109 Z2318 109),Z3617,(R (R (R Z4895 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5101,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1224,Z6813,Z1224,Z1224⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨Z259,Z5308,Z259,Z259⟩,⟨(R u29 Z1556 29),Z7516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2591 49),(R Z4035 u72 72)⟩,⟨⟨(R u12 Z575 12),(R (R Z5503 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,Z1854,Z2884,Z4447⟩,⟨⟨Z996,Z5723,Z996,Z996⟩,(R u106 Z2179 106),Z3357,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5139,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,(R Z6873 u64 64),Z1316,Z1316⟩,(R (R Z2458 u16 16) u64 64),Z3800⟩,⟨⟨Z308,(R (R (R Z5379 u60 60) u84 84) u124 124),Z308,Z308⟩,⟨(R u94 (R u80 Z1646 80) 94),Z7646,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,(R (R Z2678 u84 84) u124 124),Z4152⟩,⟨⟨(R u80 Z708 80),(R (R Z5556 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1924,(R Z3023 u60 60),Z4534⟩,⟨⟨Z1101,Z5778,Z1101,Z1101⟩,Z2225,Z3456,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5185,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z6975,Z1394,Z1394⟩,(R u113 Z2506 113),Z3868⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5426,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1736 u42 42),Z7761,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2784,Z4238⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5604,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R u104 (R u103 Z2009 103) 104),(R Z3234 u64 64),Z4616⟩,⟨⟨Z1148,Z5859,Z1148,Z1148⟩,(R u106 Z2269 106),Z3531,(R Z4855 u72 72)⟩⟩,⟨⟨⟨Z160,Z5238,Z160,Z160⟩,⟨(R u29 Z1474 29),(R Z7247 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2531 49),(R Z3983 u72 72)⟩,⟨⟨(R u12 Z519 12),Z5460,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1827,(R u103 Z2829 103),Z4345⟩,⟨⟨(R Z933 u84 84),(R (R Z5647 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u104 (R Z2082 u72 72) 104),(R Z3316 u124 124),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z1205,(R Z6730 u64 64),Z1205,Z1205⟩,Z2329,Z3632,(R (R (R Z4901 u60 60) u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5074 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1210,Z6759,Z1210,Z1210⟩,(R u45 Z2338 45),Z3644⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z5266,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z7369 u64 64),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2554 113),(R Z3998 u72 72)⟩,⟨⟨Z555,Z5468,Z555,Z555⟩,Z1838,Z2840,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z983 u84 84),Z5653,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 (R u106 Z2116 106) 109),Z3325,(R (R Z4728 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5110,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1242,Z6823,Z1242,Z1242⟩,(R u109 (R u103 Z2410 103) 109),Z3759⟩,⟨⟨Z270,(R Z5321 u84 84),Z270,Z270⟩,⟨(R u29 Z1568 29),Z7572,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2614 113),(R Z4043 u72 72)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5512,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1860,(R (R Z2970 u42 42) u60 60),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨Z1001,Z5743,Z1001,Z1001⟩,(R u106 Z2185 106),Z3385,(R (R Z4788 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5156,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1344 94),(R Z6900 u64 64),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u104 (R u80 Z2476 80) 104),Z3827⟩,⟨⟨Z340,(R Z5408 u84 84),Z340,Z340⟩,⟨(R u80 Z1652 80),Z7680,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2734,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R Z748 u16 16),Z5576,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u104 Z1951 104),Z3044,Z4546⟩,⟨⟨Z1114,Z5803,Z1114,Z1114⟩,Z2236,Z3465,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5191 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1410 u89 89),(R Z7008 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2517 113),Z3878⟩,⟨⟨Z459,Z5434,Z459,Z459⟩,⟨Z1761,(R Z7822 u64 64),Z1761,Z1761⟩,Z2796,(R Z4254 u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u103 Z2016 103),Z3292,(R (R Z4682 u60 60) u124 124)⟩,⟨⟨Z1180,(R (R Z5866 u60 60) u124 124),Z1180,Z1180⟩,(R u45 Z2297 45),Z3575,(R (R (R Z4865 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5087 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1215,Z6794,Z1215,Z1215⟩,(R u109 (R u106 Z2361 106) 109),Z3656⟩,⟨⟨(R u1 Z195 1),(R (R Z5282 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z7489,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,Z2575,(R Z4008 u72 72)⟩,⟨⟨(R Z560 u76 76),(R (R Z5478 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1846,(R (R Z2866 u40 40) u64 64),Z4402⟩,⟨⟨Z988,(R (R Z5699 u60 60) u124 124),Z988,Z988⟩,(R u106 Z2170 106),Z3335,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1251 u72 72),(R Z6838 u64 64),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u109 Z2420 109),Z3763⟩,⟨⟨Z293,(R Z5335 u84 84),Z293,Z293⟩,⟨(R (R Z1627 u16 16) u30 30),Z7618,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2628,Z4124⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5533,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1864,(R u106 Z2991 106),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z1005,Z5748,Z1005,Z1005⟩,Z2189,Z3399,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5162 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,(R Z6916 u64 64),Z1349,Z1349⟩,(R u49 Z2491 49),Z3847⟩,⟨⟨(R u103 Z346 103),(R Z5413 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7717 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2750,Z4188⟩,⟨⟨(R u80 Z806 80),(R (R Z5581 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,(R u104 Z1965 104),Z3158,Z4584⟩,⟨⟨(R Z1120 u30 30),(R (R Z5808 u60 60) u124 124),(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z2240,Z3495,(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1424,Z7111,Z1424,Z1424⟩,Z2522,Z3882⟩,⟨⟨(R u106 Z503 106),(R (R Z5440 u60 60) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u103 Z1796 103),Z7833,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2812 u39 39),(R (R (R Z4302 u60 60) u84 84) u124 124)⟩,⟨⟨Z894,Z5623,Z894,Z894⟩,(R u104 (R u103 Z2057 103) 104),Z3299,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R (R Z1198 u85 85) u95 95),Z5871,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,(R u45 Z2312 45),Z3614,(R Z4874 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1219,Z6806,Z1219,Z1219⟩,(R u109 Z2365 109),Z3677⟩,⟨⟨Z247,Z5302,Z247,Z247⟩,⟨(R u94 (R u93 Z1536 93) 94),Z7501,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u49 Z2586 49),(R Z4027 u72 72)⟩,⟨⟨(R u12 Z569 12),Z5499,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u104 Z1851 104),Z2875,Z4431⟩,⟨⟨Z993,(R (R Z5714 u60 60) u124 124),Z993,Z993⟩,(R u106 Z2175 106),Z3351,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5124 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1278,Z6864,Z1278,Z1278⟩,(R u109 Z2424 109),Z3793⟩,⟨⟨(R Z297 u72 72),(R Z5368 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1631 u16 16) u64 64),Z7638,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2675 u124 124),Z4136⟩,⟨⟨(R Z693 u16 16),Z5540,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 Z1906 109),Z3011,Z4518⟩,⟨⟨Z1009,(R (R Z5758 u60 60) u124 124),Z1009,Z1009⟩,Z2212,Z3452,(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,Z6959,Z1360,Z1360⟩,(R u49 Z2497 49),Z3855⟩,⟨⟨Z359,(R Z5417 u84 84),Z359,Z359⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7740 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2762,Z4218⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5595 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R u104 (R u103 Z2006 103) 104),(R (R Z3182 u30 30) u64 64),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨(R u94 Z1135 94),(R (R Z5815 u60 60) u124 124),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u12 Z2249 12),Z3505,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5229,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z7187 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2527 49),(R Z3978 u72 72)⟩,⟨⟨(R u12 Z513 12),(R (R Z5451 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1821,Z7846,Z1821,Z1821⟩,Z2822,Z4318⟩,⟨⟨(R Z930 u84 84),(R (R Z5644 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u104 (R u103 Z2062 103) 104),(R Z3313 u124 124),(R (R Z4711 u60 60) u124 124)⟩,⟨⟨Z1202,Z6683,Z1202,Z1202⟩,(R u109 Z2319 109),Z3618,(R (R (R Z4898 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5103,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1226,Z6818,Z1226,Z1226⟩,(R u45 Z2394 45),Z3733⟩,⟨⟨Z261,(R (R Z5310 u60 60) u124 124),Z261,Z261⟩,⟨(R u29 Z1557 29),(R Z7521 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2602 113),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R u12 Z579 12),Z5505,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u104 Z1855 104),(R u104 Z2885 104),Z4449⟩,⟨⟨Z997,Z5724,Z997,Z997⟩,(R u106 Z2180 106),Z3359,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5143,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1317,Z6875,Z1317,Z1317⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3810⟩,⟨⟨Z321,(R (R (R Z5387 u60 60) u84 84) u124 124),Z321,Z321⟩,⟨(R u94 (R u80 Z1648 80) 94),(R Z7651 u64 64),(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R (R Z2679 u84 84) u124 124),Z4154⟩,⟨⟨(R u80 Z712 80),Z5557,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1943,Z3037,Z4538⟩,⟨⟨Z1105,(R (R Z5780 u60 60) u124 124),Z1105,Z1105⟩,Z2229,Z3458,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5187 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1406,Z6977,Z1406,Z1406⟩,(R u113 Z2507 113),Z3873⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5427,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u106 Z1749 106),(R Z7762 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2785,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5605 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R u104 (R u103 Z2010 103) 104),(R Z3235 u64 64),Z4618⟩,⟨⟨Z1154,(R (R Z5860 u60 60) u124 124),Z1154,Z1154⟩,(R u106 Z2270 106),Z3533,(R (R (R Z4856 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5244 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1475 29),(R Z7277 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2532 49),(R Z3984 u72 72)⟩,⟨⟨(R u12 Z522 12),(R (R Z5461 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1828,(R u103 Z2830 103),Z4346⟩,⟨⟨Z934,Z5648,Z934,Z934⟩,Z2083,Z3317,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z1206,Z6741,Z1206,Z1206⟩,(R u45 Z2331 45),Z3633,(R (R (R Z4902 u60 60) u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5077 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1211,(R Z6763 u64 64),Z1211,Z1211⟩,(R u45 Z2339 45),Z3645⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5274 u60 60) u124 124),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R Z7382 u64 64),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2555 113),(R Z4000 u72 72)⟩,⟨⟨Z556,(R (R Z5470 u60 60) u124 124),Z556,Z556⟩,(R Z1840 u40 40),Z2841,Z4366⟩,⟨⟨(R Z984 u84 84),Z5659,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u106 Z2164 106),Z3327,Z4732⟩⟩,⟨⟨⟨Z35,Z5111,Z35,Z35⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z6828 u64 64),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2411 109),Z3760⟩,⟨⟨Z282,(R Z5322 u84 84),Z282,Z282⟩,⟨(R u29 Z1569 29),(R Z7577 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2615 113),(R Z4044 u72 72)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5516,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u104 Z1861 104),(R u106 Z2978 106),Z4470⟩,⟨⟨Z1002,(R (R Z5744 u60 60) u124 124),Z1002,Z1002⟩,(R u106 Z2186 106),Z3392,(R (R Z4794 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5159,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1345 94),Z6903,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u104 (R u80 Z2479 80) 104),Z3829⟩,⟨⟨(R u103 Z341 103),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7681 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2742,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u80 Z755 80),Z5577,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u104 Z1961 104),(R Z3046 u124 124),Z4567⟩,⟨⟨(R Z1116 u30 30),(R (R Z5804 u60 60) u124 124),(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z2237,Z3488,(R (R (R Z4823 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,Z7022,Z1413,Z1413⟩,(R u113 Z2518 113),Z3879⟩,⟨⟨(R u12 Z460 12),Z5437,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1765,Z7825,Z1765,Z1765⟩,Z2802,(R Z4262 u84 84)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5620,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u103 Z2021 103),Z3293,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z1181,(R (R Z5867 u60 60) u124 124),Z1181,Z1181⟩,(R u45 Z2301 45),Z3589,(R Z4871 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1216,Z6795,Z1216,Z1216⟩,(R u109 (R u106 Z2362 106) 109),Z3661⟩,⟨⟨(R u1 Z206 1),Z5283,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7490,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u49 Z2576 49),(R Z4014 u72 72)⟩,⟨⟨(R Z562 u76 76),Z5495,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1847,Z2871,Z4416⟩,⟨⟨Z990,(R (R Z5702 u60 60) u124 124),Z990,Z990⟩,(R u106 Z2171 106),Z3337,(R (R (R Z4765 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5118,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6843,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u109 Z2421 109),Z3764⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5337 u60 60) u84 84) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1628 u30 30) u64 64),Z7625,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,Z2647,(R Z4126 u84 84)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5537,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1871,(R u106 Z2992 106),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨Z1006,(R (R Z5750 u60 60) u124 124),Z1006,Z1006⟩,Z2198,Z3433,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5163,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1350 94),Z6947,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u49 Z2492 49),Z3850⟩,⟨⟨(R Z347 u72 72),(R Z5414 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7725,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2751,Z4194⟩,⟨⟨(R u80 Z807 80),Z5583,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1968,(R Z3179 u64 64),Z4587⟩,⟨⟨(R Z1121 u30 30),(R (R Z5811 u60 60) u124 124),(R Z1121 u30 30),(R Z1121 u30 30)⟩,Z2241,Z3496,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u12 Z1425 12),(R Z7117 u64 64),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u49 Z2524 49),Z3883⟩,⟨⟨(R u106 Z504 106),Z5441,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1815,Z7834,Z1815,Z1815⟩,Z2815,(R (R (R Z4303 u60 60) u84 84) u124 124)⟩,⟨⟨Z906,(R (R Z5640 u60 60) u124 124),Z906,Z906⟩,(R u104 (R u103 Z2058 103) 104),Z3300,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R Z1199 u95 95),(R (R Z5872 u60 60) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u109 Z2314 109),Z3615,(R Z4875 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5099 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1220,Z6807,Z1220,Z1220⟩,(R u45 Z2383 45),Z3679⟩,⟨⟨Z249,(R (R Z5304 u60 60) u124 124),Z249,Z249⟩,⟨(R u29 Z1554 29),Z7506,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2587 49),(R Z4030 u72 72)⟩,⟨⟨(R u12 Z573 12),(R (R Z5500 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1852,(R u104 Z2876 104),Z4436⟩,⟨⟨Z994,Z5719,Z994,Z994⟩,(R u106 Z2177 106),Z3352,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5125,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,(R Z6868 u64 64),Z1307,Z1307⟩,Z2435,Z3794⟩,⟨⟨(R Z299 u72 72),(R Z5369 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z7642 u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,(R (R Z2676 u84 84) u124 124),Z4146⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5541,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 (R u103 Z1911 103) 109),Z3016,Z4520⟩,⟨⟨(R u29 Z1044 29),Z5775,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2220,Z3454,(R (R (R Z4810 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1363,Z6966,Z1363,Z1363⟩,(R u49 Z2502 49),Z3861⟩,⟨⟨Z365,Z5420,Z365,Z365⟩,⟨Z1712,(R Z7753 u64 64),Z1712,Z1712⟩,Z2771,Z4220⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5599,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R u104 (R u103 Z2007 103) 104),(R Z3205 u125 125),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨(R u94 Z1138 94),(R (R Z5854 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u12 Z2251 12),Z3506,(R Z4850 u72 72)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5232 u60 60) u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z7227,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u49 Z2528 49),(R Z3979 u72 72)⟩,⟨⟨(R u12 Z516 12),Z5458,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1822,(R Z7848 u64 64),Z1822,Z1822⟩,(R u103 Z2823 103),Z4322⟩,⟨⟨(R Z931 u84 84),Z5645,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u104 (R u103 Z2064 103) 104),Z3314,(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z1203,Z6719,Z1203,Z1203⟩,(R u109 Z2322 109),Z3619,(R Z4899 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5105,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1229,Z6819,Z1229,Z1229⟩,(R u45 Z2395 45),Z3735⟩,⟨⟨Z262,(R (R Z5311 u60 60) u124 124),Z262,Z262⟩,⟨(R u29 Z1565 29),Z7552,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2604 113),(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨(R u12 Z580 12),(R (R Z5506 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,(R u104 Z1856 104),(R u104 Z2886 104),Z4451⟩,⟨⟨Z998,Z5739,Z998,Z998⟩,(R u106 Z2182 106),Z3372,(R (R Z4784 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5144,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1321,Z6876,Z1321,Z1321⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3818⟩,⟨⟨(R Z323 u39 39),(R Z5404 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u80 Z1649 80),Z7654,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R Z2680 u84 84) u124 124),Z4156⟩,⟨⟨Z724,Z5558,Z724,Z724⟩,(R Z1945 u40 40),Z3038,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z1107,(R (R Z5783 u60 60) u124 124),Z1107,Z1107⟩,Z2231,Z3460,(R Z4815 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5188,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z6981 u64 64),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u113 Z2509 113),Z3874⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5428 u60 60) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u106 Z1755 106),(R Z7781 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2786,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z830,Z5606,Z830,Z830⟩,(R u104 (R u103 Z2011 103) 104),(R (R Z3260 u95 95) u125 125),Z4619⟩,⟨⟨Z1155,(R (R Z5861 u60 60) u124 124),Z1155,Z1155⟩,Z2273,Z3534,(R Z4857 u72 72)⟩⟩,⟨⟨⟨Z164,(R (R Z5255 u60 60) u124 124),Z164,Z164⟩,⟨(R u29 Z1476 29),Z7278,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2550 113),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z531,Z5462,Z531,Z531⟩,Z1832,(R u103 Z2832 103),Z4350⟩,⟨⟨Z942,Z5649,Z942,Z942⟩,(R Z2107 u42 42),Z3319,(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z1207,(R Z6747 u64 64),Z1207,Z1207⟩,(R u45 Z2332 45),Z3639,(R Z4903 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5083 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1212,(R Z6778 u64 64),Z1212,Z1212⟩,(R u109 (R u106 Z2356 106) 109),Z3649⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5275,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7387 u64 64),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2557 113),(R Z4006 u72 72)⟩,⟨⟨Z557,Z5475,Z557,Z557⟩,(R Z1844 u40 40),Z2847,Z4378⟩,⟨⟨(R Z985 u84 84),(R (R Z5660 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u106 Z2165 106),Z3328,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5112 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1249 u84 84),Z6832,(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u109 Z2412 109),Z3761⟩,⟨⟨Z283,(R (R (R Z5324 u60 60) u84 84) u124 124),Z283,Z283⟩,⟨Z1606,Z7582,Z1606,Z1606⟩,(R u113 Z2616 113),(R Z4046 u72 72)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5518 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u104 Z1862 104),(R u106 Z2982 106),Z4478⟩,⟨⟨Z1003,Z5745,Z1003,Z1003⟩,(R u106 Z2187 106),Z3393,(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1346 94),Z6905,(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u80 Z2480 80),Z3830⟩,⟨⟨Z343,(R Z5410 u84 84),Z343,Z343⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7686 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2748,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u80 Z759 80),(R (R Z5578 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u104 Z1962 104),(R u45 (R u29 Z3115 29) 45),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R Z1117 u30 30),Z5806,(R Z1117 u30 30),(R Z1117 u30 30)⟩,Z2238,Z3489,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5208,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1416 12),Z7029,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2519 113),Z3880⟩,⟨⟨(R u12 Z471 12),Z5438,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1788 u39 39),(R Z7826 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2810 u39 39),(R Z4270 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5621,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u103 Z2022 103),Z3294,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R (R Z1195 u85 85) u95 95),(R (R Z5869 u60 60) u124 124),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,(R u45 Z2303 45),Z3591,(R Z4872 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5089,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1217,Z6800,Z1217,Z1217⟩,(R u109 Z2363 109),Z3672⟩,⟨⟨(R u65 Z221 65),Z5299,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z7495,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2578 49),(R Z4015 u72 72)⟩,⟨⟨(R u12 Z567 12),(R (R Z5496 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u104 Z1849 104),(R u104 Z2872 104),Z4422⟩,⟨⟨Z991,(R (R Z5705 u60 60) u124 124),Z991,Z991⟩,(R u106 Z2173 106),Z3339,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z6847 u64 64),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u109 (R u103 Z2422 103) 109),Z3769⟩,⟨⟨(R Z295 u72 72),(R Z5346 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7636,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,Z2651,Z4130⟩,⟨⟨Z671,Z5538,Z671,Z671⟩,(R Z1894 u39 39),(R Z2994 u124 124),Z4506⟩,⟨⟨Z1007,(R (R Z5751 u60 60) u124 124),Z1007,Z1007⟩,Z2210,Z3434,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5179,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,Z6954,Z1353,Z1353⟩,(R u49 Z2493 49),Z3853⟩,⟨⟨Z354,(R (R (R Z5415 u60 60) u84 84) u124 124),Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7726 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2754,Z4200⟩,⟨⟨(R u80 Z813 80),(R (R Z5584 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1975,(R (R Z3180 u30 30) u64 64),Z4599⟩,⟨⟨(R u94 Z1132 94),Z5812,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2242,Z3498,(R (R (R Z4835 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5219 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u12 Z1427 12),Z7158,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u49 Z2525 49),Z3885⟩,⟨⟨(R Z506 u76 76),Z5442,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1818,Z7835,Z1818,Z1818⟩,Z2818,(R (R (R Z4304 u60 60) u84 84) u124 124)⟩,⟨⟨Z907,Z5642,Z907,Z907⟩,(R u104 (R u103 Z2059 103) 104),Z3304,Z4702⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R Z6489 u64 64),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u109 Z2315 109),Z3616,(R (R (R Z4891 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5100,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1221,Z6812,Z1221,Z1221⟩,(R u45 Z2385 45),Z3697⟩,⟨⟨Z250,(R (R Z5307 u60 60) u124 124),Z250,Z250⟩,⟨(R u29 Z1555 29),(R Z7511 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2588 49),(R Z4034 u72 72)⟩,⟨⟨(R u12 Z574 12),Z5501,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1853,(R u104 Z2883 104),Z4446⟩,⟨⟨Z995,(R (R Z5722 u60 60) u124 124),Z995,Z995⟩,(R u106 Z2178 106),Z3353,(R (R (R Z4781 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5126,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,Z6869,Z1309,Z1309⟩,(R (R Z2457 u16 16) u40 40),Z3799⟩,⟨⟨Z300,(R (R (R Z5370 u60 60) u84 84) u124 124),Z300,Z300⟩,⟨(R u94 (R u80 Z1644 80) 94),Z7643,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R Z2677 u84 84),Z4148⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5548 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u109 (R u103 Z1912 103) 109),Z3018,Z4531⟩,⟨⟨Z1095,(R (R Z5776 u60 60) u124 124),Z1095,Z1095⟩,Z2224,Z3455,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5184 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1383,Z6971,Z1383,Z1383⟩,(R u49 Z2505 49),Z3866⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5425,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1735,(R Z7758 u64 64),Z1735,Z1735⟩,Z2782,Z4231⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5603,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u104 (R u103 Z2008 103) 104),Z3211,(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R Z1144 u85 85),(R (R Z5857 u60 60) u124 124),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u12 Z2260 12),Z3528,(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5233,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z7237 u64 64),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u49 Z2530 49),(R Z3980 u72 72)⟩,⟨⟨(R u12 Z518 12),Z5459,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1826,(R u103 Z2827 103),Z4326⟩,⟨⟨(R Z932 u84 84),Z5646,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u104 Z2070 104),(R Z3315 u124 124),Z4716⟩,⟨⟨Z1204,Z6724,Z1204,Z1204⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3620,(R Z4900 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5106,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1231,Z6820,Z1231,Z1231⟩,(R u45 Z2398 45),Z3756⟩,⟨⟨Z263,(R Z5313 u84 84),Z263,Z263⟩,⟨(R u29 Z1566 29),Z7559,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2605 113),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨(R u12 Z581 12),(R (R Z5507 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,(R u104 Z1857 104),(R u49 Z2895 49),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z999,(R (R Z5740 u60 60) u124 124),Z999,Z999⟩,(R u106 Z2183 106),Z3382,(R (R Z4785 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5145 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,(R Z6877 u64 64),Z1322,Z1322⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3821⟩,⟨⟨(R Z324 u39 39),(R (R (R Z5405 u60 60) u84 84) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1650,(R Z7659 u64 64),Z1650,Z1650⟩,(R u49 Z2682 49),Z4175⟩,⟨⟨(R Z745 u16 16),Z5573,(R Z745 u16 16),(R Z745 u16 16)⟩,(R Z1946 u40 40),Z3042,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z1108,(R (R Z5786 u60 60) u124 124),Z1108,Z1108⟩,Z2232,Z3463,(R Z4817 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5189,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z6991 u64 64),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u113 Z2510 113),Z3875⟩,⟨⟨(R u1 Z408 1),Z5430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u106 Z1756 106),Z7789,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2787,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5607,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u104 (R u103 Z2012 103) 104),(R (R Z3261 u95 95) u125 125),Z4677⟩,⟨⟨Z1158,(R (R Z5863 u60 60) u124 124),Z1158,Z1158⟩,(R u106 Z2279 106),Z3547,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5264,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R u29 Z1483 29) u30 30),Z7285,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2551 113),(R Z3990 u72 72)⟩,⟨⟨Z550,Z5463,Z550,Z550⟩,Z1833,(R u103 Z2833 103),Z4352⟩,⟨⟨Z959,(R (R Z5650 u60 60) u124 124),Z959,Z959⟩,(R u109 (R u106 Z2110 106) 109),Z3320,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z1208,Z6750,Z1208,Z1208⟩,(R u45 Z2333 45),Z3641,Z5064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17854 ok17854)
