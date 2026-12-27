import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s22360 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449603) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 136347495694414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151127) (lf 7674584199774221926408) (lf 5839151127) (lf 5839151127)) (lf 3162371)) (node (node (lf 5033287691) (lf 139646432690204) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 1130504670935449612) (lf 12416639157) (lf 12416639157)) (node (lf 17047478486) (lf 9076536752677232869390) (lf 17047478486) (lf 17047478486)) (lf 3293509)) (node (node (lf 14295408773) (lf 1117009263874179102) (lf 14295408773) (lf 14295408773)) (node (lf 614467) (lf 1130534358420930582) (lf 614467) (lf 614467)) (node (lf 130307900154029) (lf 8560118002699601379364) (lf 130307900154029) (lf 130307900154029)) (lf 100060054863888)) (node (node (lf 7046897703) (lf 7527172400960118521908) (lf 7046897703) (lf 7046897703)) (node (lf 44535388872717) (lf 1130537659237564472) (lf 44535388872717) (lf 44535388872717)) (lf 140204310421687) (lf 918829992434565166))) (node (node (node (lf 1597587) (lf 11543085072) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 7305793433487435923464) (lf 8120967255) (lf 8120967255)) (lf 3326217)) (node (node (lf 918828891447050372) (lf 112156629106716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564861) (lf 738668412469018638) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 9076689875064563744782) (lf 1925283) (lf 1925283)) (lf 3178841)) (node (node (lf 12416376981) (lf 98967589650476) (lf 12416376981) (lf 12416376981)) (node (lf 954875284410613892) (lf 138000520839206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139654017630382) (lf 828759092217905190) (lf 139654017630382) (lf 139654017630382)) (lf 10938990620)) (node (node (lf 11745468587) (lf 109963377180726) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 1130517868967493702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528440295481) (lf 107214464090164))) (node (node (node (lf 11074117765) (lf 100060793061392) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025317) (lf 85221278269448) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 7305649320498383061004) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 95667109314694) (lf 94564442800158) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074925) (lf 738675560972320788) (lf 4094074925) (lf 4094074925)) (node (lf 7986798663) (lf 6789194534027151147028) (lf 7986798663) (lf 7986798663)) (lf 3309929)) (node (node (lf 10478164998020038606860) (lf 138550008840236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7047028807) (lf 138005084799014) (lf 7047028807) (lf 7047028807)) (node (lf 112434676557187076642734132) (lf 7231952435987167510576) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 117660831105054)) (node (node (lf 90673421184014633310388236) (lf 963880277192065096) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53331750412361) (lf 1062977065811017832) (lf 53331750412361) (lf 53331750412361)) (lf 1121531563521933496) (lf 918844280247222307))) (node (node (node (lf 9597689991) (lf 136347495546896) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855654) (lf 1071941932593037320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 9002947933666353479692) (lf 8389369933) (lf 8389369933)) (lf 3457327)) (node (node (lf 12013707411) (lf 100062001020958) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 1130534358286712852) (lf 4228243487) (lf 4228243487)) (node (lf 15638249672) (lf 9076861016248450646038) (lf 15638249672) (lf 15638249672)) (lf 3449251)) (node (node (lf 98967590576290) (lf 11677581358) (lf 98967590576290) (lf 98967590576290)) (node (lf 128107132035269) (lf 1098975076504469552) (lf 128107132035269) (lf 128107132035269)) (node (lf 69827109511283) (lf 9076861048134287851600) (lf 69827109511283) (lf 69827109511283)) (lf 94568939372588)) (node (node (lf 8707709974640019669132) (lf 1117004865827618892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 5239505895649074839560) (lf 1744981) (lf 1744981)) (lf 1139548160517701820) (lf 963886881576763476)))) (node (node (node (node (lf 1138821) (lf 17047249022) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 117661971955796) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 882780298319020040) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 1155085) (lf 1116987273641295900) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 1130512367516958732) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 936826793187655694) (lf 843877) (lf 843877)) (lf 3227975)) (node (node (lf 30238650327047) (lf 786462) (lf 30238650327047) (lf 30238650327047)) (node (lf 1663171) (lf 792723704772952100) (lf 1663171) (lf 1663171)) (node (lf 130307833036972) (lf 8560172045895129923620) (lf 130307833036972) (lf 130307833036972)) (lf 116559171977232)) (node (node (lf 7046832165) (lf 1116991671688085556) (lf 7046832165) (lf 7046832165)) (node (lf 100344237589254090412032012) (lf 1130512371275055172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9372063017957968363734) (lf 954858789453594670))) (node (node (node (lf 1409359877) (lf 900815587817930768) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864341) (lf 17046683744) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248285167688) (lf 6051171644292049518604) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3457297)) (node (node (lf 1171471) (lf 639004) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 1130500273023090702) (lf 2056381) (lf 2056381)) (node (lf 7315726437) (lf 9076861011850404134926) (lf 7315726437) (lf 7315726437)) (lf 3342681)) (node (node (lf 1220745) (lf 109962706092076) (lf 1220745) (lf 1220745)) (node (lf 98531217821732469624815622) (lf 138001863180326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880275) (lf 1062946276330831910) (lf 16577880275) (lf 16577880275)) (lf 100066497314844)) (node (node (lf 15772016811) (lf 12214452278) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806791) (lf 1130533262130511942) (lf 61028331806791) (lf 61028331806791)) (lf 8121131113) (lf 1144013272338382900))) (node (node (node (lf 13221798021) (lf 1116992771199516688) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 828747552714588168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 936825693676027916) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 26939175854089) (lf 1144008871808172062) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107757) (lf 1130500273425743892) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 9076861015148939018260) (lf 16577798375) (lf 16577798375)) (lf 3309933)) (node (node (lf 10551960982613777399822) (lf 819750794927980590) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120437257) (lf 882802294390292528) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104664576213) (lf 9002839867066505691184) (lf 139104664576213) (lf 139104664576213)) (lf 548894)) (node (node (lf 97318390292621) (lf 116561655005256) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 1130537662458789992) (lf 53331750363153) (lf 53331750363153)) (lf 1040507) (lf 963880284506996808))) (node (node (node (lf 13355835527) (lf 1117009263874179088) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669463) (lf 1107970729612066824) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353237) (lf 6789068429939049660430) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 1220629) (lf 112155421147166) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 137998775926806) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 891802890870767652) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 3154436103) (lf 9371900848231422787630) (lf 3154436103) (lf 3154436103)) (node (lf 1044949476249747652) (lf 882806692436803640) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 69826975031351) (lf 94568939520044)) (node (node (lf 61026184060943) (lf 9298113888429124780108) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704818709) (lf 7674476113383164837896) (lf 5704818709) (lf 5704818709)) (lf 115457101795695841518534718) (lf 117660831187030)))) (node (node (node (node (lf 1138823) (lf 112155286552592) (lf 1138823) (lf 1138823)) (node (lf 11879694508) (lf 14227865684) (lf 11879694508) (lf 11879694508)) (node (lf 135804116066455) (lf 7231916385199915925512) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 24740957921293) (lf 98962489376796) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 1130531059214909452) (lf 16711622837) (lf 16711622837)) (node (lf 942147) (lf 7674638246268285353998) (lf 942147) (lf 942147)) (lf 3375437)) (node (node (lf 10256777044238822162438) (lf 16912449566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 828752499644497956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438094895) (lf 9002902910864219226148) (lf 69826438094895) (lf 69826438094895)) (lf 1335312)) (node (node (lf 3825606665) (lf 1135006070466150452) (lf 3825606665) (lf 3825606665)) (node (lf 130305886871749) (lf 1130531062973005892) (lf 130305886871749) (lf 130305886871749)) (lf 9372063017957162926262) (lf 13087653934))) (node (node (node (lf 4630618117) (lf 11677319184) (lf 4630618117) (lf 4630618117)) (node (lf 93091568025198314593337364) (lf 698134917183275016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761931) (lf 9076437672385918910476) (lf 761931) (lf 761931)) (lf 3277079)) (node (node (lf 25840603750411) (lf 14362001436) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 936833944174329870) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 7231862348601457147924) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 101165137297544) (lf 112161729380396) (lf 101165137297544) (lf 101165137297544)) (node (lf 963880284776317062) (lf 138002668584998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68727597867123) (lf 936849882931986470) (lf 68727597867123) (lf 68727597867123)) (lf 548892)) (node (node (lf 59926403964965) (lf 1135007169977778230) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1044949473161969744) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 991289) (lf 963877534855512118))) (node (node (node (lf 2617319431) (lf 112155421147152) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 891797947497889800) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 7231952416195958210572) (lf 1663131) (lf 1663131)) (lf 3260711)) (node (node (lf 44531361882121) (lf 95663954444318) (lf 44531361882121) (lf 44531361882121)) (node (lf 2072765) (lf 891797948303196180) (lf 2072765) (lf 2072765)) (node (lf 16577781959) (lf 7305649325995941199894) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 417827) (lf 900815588220796974) (lf 417827) (lf 417827)) (node (lf 5436416009) (lf 936845489918836784) (lf 5436416009) (lf 5436416009)) (node (lf 136905641074869) (lf 8560226100085774745656) (lf 136905641074869) (lf 136905641074869)) (lf 139646432993310)) (node (node (lf 130304007577765) (lf 13422559304) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712328) (lf 1099008061853302892) (lf 1712328) (lf 1712328)) (lf 2056427) (lf 13691543628))) (node (node (node (lf 1140924423) (lf 136347495694352) (lf 1140924423) (lf 1140924423)) (node (lf 1107986675685277846) (lf 1130484879725854732) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510338135) (lf 738668406764765198) (lf 6510338135) (lf 6510338135)) (lf 3473723)) (node (node (lf 46732801187861) (lf 6443089950) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 1130504671606538262) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023324234301610) (lf 1107975676205776932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211649)) (node (node (lf 3288653861) (lf 1116988373153349678) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476249747592) (lf 936849887965347896) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 136905775538359) (lf 13087637548)) (node (node (lf 91277957943850287122169870) (lf 136353133035596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364932) (lf 6789041405042750504968) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1148555360443547838) (lf 786467)))) (node (node (node (node (lf 1204363) (lf 139646432690192) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 9298276022413756923988) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 7231952413996934955016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178761)) (node (node (lf 112711552835723) (lf 918844280247222300) (lf 112711552835723) (lf 112711552835723)) (node (lf 516147) (lf 1130538755796418572) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 8560117990604973473806) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 14429905047) (lf 783720899605282860) (lf 14429905047) (lf 14429905047)) (node (lf 112713432342661) (lf 1044925283906158628) (lf 112713432342661) (lf 112713432342661)) (node (lf 139654017663206) (lf 9002947946860493013028) (lf 139654017663206) (lf 139654017663206)) (lf 138549404860432)) (node (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1130534361507938372) (lf 130306155323533) (lf 130306155323533)) (lf 8121147509) (lf 1135014320159031342))) (node (node (node (lf 10000343173) (lf 954862082686615568) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573477) (lf 698139315229851656) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 6789077436038792790028) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 9597698182) (lf 16643981340) (lf 9597698182) (lf 9597698182)) (node (lf 1400987) (lf 1062934733740933134) (lf 1400987) (lf 1400987)) (node (lf 7449944167) (lf 9076536755975767752724) (lf 7449944167) (lf 7449944167)) (lf 3309923)) (node (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 138004547862566) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727329300533) (lf 1107986671322202150) (lf 68727329300533) (lf 68727329300533)) (lf 95668450738206)) (node (node (lf 59926672416781) (lf 918844280381472840) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 1071971070926241872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641238713) (lf 12214362166))) (node (node (node (lf 4764852231) (lf 1135019264605519888) (lf 4764852231) (lf 4764852231)) (node (lf 65424767508503) (lf 1044920334828765192) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 8781478918390379118604) (lf 8389402717) (lf 8389402717)) (lf 3440941)) (node (node (lf 10035389090457605750796) (lf 98962489376798) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564735) (lf 1130531059751780372) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004680) (lf 792716001010827286) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3252619)) (node (node (lf 1351717) (lf 112161863598126) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1062946279485440048) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117027414004367540) (lf 7674737355146901635140) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 810742501865848876)) (node (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 1130537662861443182) (lf 16309199059) (lf 16309199059)) (lf 139104664527069) (lf 1335374))) (node (node (node (lf 13490004101) (lf 112155286552604) (lf 13490004101) (lf 13490004101)) (node (lf 3825655861) (lf 792718755963994124) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 7305649321597894688782) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 10182981059645553156100) (lf 139646433083422) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515697) (lf 1044920335768289302) (lf 1515697) (lf 1515697)) (node (lf 13429788191944845590572) (lf 8707655926492527198244) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 95668450738192)) (node (node (lf 3825606695) (lf 139649654702126) (lf 3825606695) (lf 3825606695)) (node (lf 13758980235) (lf 1062950677531951160) (lf 13758980235) (lf 13758980235)) (lf 136905775440087) (lf 1144008874291871788)) (node (node (lf 131404458762415) (lf 14227767374) (lf 131404458762415) (lf 131404458762415)) (node (lf 9003002017000365523092) (lf 6493920521460625080328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849825) (lf 138551552344160))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (node (lf 1071961176664260750) (lf 16643981390) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 8560027915313891016712) (lf 7986667591) (lf 7986667591)) (lf 3187075)) (node (node (lf 9597722763) (lf 918828887084204060) (lf 9597722763) (lf 9597722763)) (node (lf 12416639157) (lf 882790748511567884) (lf 12416639157) (lf 12416639157)) (node (lf 6510338129) (lf 792711602964316174) (lf 6510338129) (lf 6510338129)) (lf 3342661)) (node (node (lf 14295670933) (lf 1144030862041055262) (lf 14295670933) (lf 14295670933)) (node (lf 680003) (lf 1130537656955863062) (lf 680003) (lf 680003)) (node (lf 139104127393965) (lf 9076626836764408348708) (lf 139104127393965) (lf 139104127393965)) (lf 112161125400592)) (node (node (lf 7046750217) (lf 963869282075787316) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162573) (lf 1107986673805738040) (lf 59928820162573) (lf 59928820162573)) (lf 140204310323415) (lf 918841538044854318))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641295888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 9372062999808240975958) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256201) (lf 7674728314962298044424) (lf 6510256201) (lf 6510256201)) (lf 3244303)) (node (node (lf 112161729912970) (lf 13690830876) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548467) (lf 85221680922638) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 8560226076996030562318) (lf 1990851) (lf 1990851)) (lf 3211609)) (node (node (lf 1237129) (lf 819749696624312364) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 101165472088102) (lf 1630279) (lf 1630279)) (node (lf 7986913395) (lf 882802288551657510) (lf 7986913395) (lf 7986913395)) (lf 94568939094044)) (node (node (lf 11611234443) (lf 9150485880549023481910) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 1044943975603830854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147449) (lf 12080144436))) (node (node (node (lf 13221601413) (lf 954863182198259728) (lf 13221601413) (lf 13221601413)) (node (lf 134702322458773) (lf 137997836402696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 792710503452688396) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 9346855575561) (lf 11543085086) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 85222083575828) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 8560117993903508357140) (lf 7986798631) (lf 7986798631)) (lf 3195245)) (node (node (lf 10551816850382935736334) (lf 139649520484396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4899528713) (lf 138005219033126) (lf 4899528713) (lf 4899528713)) (node (lf 139104933028083) (lf 7674674293757002055728) (lf 139104933028083) (lf 139104933028083)) (lf 10939531294)) (node (node (lf 90673421238059478307651596) (lf 109957605867592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523123217) (lf 1130533264412213352) (lf 44535523123217) (lf 44535523123217)) (lf 136905708339384) (lf 918844288233209928))) (node (node (node (lf 10134560903) (lf 139646433083408) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 1130534357481406472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 9076734909961325903884) (lf 6241755165) (lf 6241755165)) (lf 3506479)) (node (node (lf 12013723795) (lf 12214255646) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 1130537656821645332) (lf 8523341871) (lf 8523341871)) (node (lf 136355080093896) (lf 792723697592221732) (lf 136355080093896) (lf 136355080093896)) (lf 3187075)) (node (node (lf 94569074278532) (lf 7896161322331974303790) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 1130537658700693552) (lf 114912455598217) (lf 114912455598217)) (node (lf 69827109511255) (lf 9076861061328427384936) (lf 69827109511255) (lf 69827109511255)) (lf 107213927071788)) (node (node (lf 1433647) (lf 1144026463994495052) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 630578717172793352) (lf 5704933445) (lf 5704933445)) (lf 9335178535360133824700) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 1144052852273938499) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 9150548947436481200212) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038389123694614) (lf 936823494652772360) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3285391)) (node (node (lf 15944059559947) (lf 95663954444316) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622839) (lf 936833944040112140) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 1044913185855160334) (lf 876645) (lf 876645)) (lf 3260743)) (node (node (lf 47832447049751) (lf 138546787385374) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 1130500274499485732) (lf 1728707) (lf 1728707)) (node (lf 1135037413930401964) (lf 7674737337554715590692) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 10939531280)) (node (node (lf 3825508361) (lf 116560312827956) (lf 3825508361) (lf 3825508361)) (node (lf 100344827885064449117683724) (lf 936856485035114564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9372063017957968363702) (lf 95668451147822))) (node (node (node (lf 4630585349) (lf 918829986595848208) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 138555109113976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272712) (lf 6493893502061884063756) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3195157)) (node (node (lf 25840603766799) (lf 116554675683356) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564851) (lf 828747553117241358) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 6051207677487115059220) (lf 7852597349) (lf 7852597349)) (lf 3359067)) (node (node (lf 1515669) (lf 9371846803936382615596) (lf 1515669) (lf 1515669)) (node (lf 98531217821735768159698950) (lf 108862053597222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880243) (lf 1098975073886666790) (lf 16577880243) (lf 16577880243)) (lf 112163272884252)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1130534361642156102) (lf 44535523106831) (lf 44535523106831)) (lf 8121131065) (lf 100060793167926))) (node (node (node (lf 7231862348606289805445) (lf 1144014369366392848) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002839869819446395028) (lf 1130504670667014152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 1098955282677284876) (lf 2056403) (lf 2056403)) (lf 3490079)) (node (node (lf 44531361898505) (lf 900815587817930782) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107741) (lf 828747553519894548) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 738672804811276310) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 303139) (lf 7896026214343152943150) (lf 303139) (lf 303139)) (node (lf 7047028805) (lf 1130511270421233712) (lf 7047028805) (lf 7047028805)) (node (lf 139104664576181) (lf 9076626843361478115376) (lf 139104664576181) (lf 139104664576181)) (lf 1597470)) (node (node (lf 130304007577771) (lf 9298113886230101524552) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 1130538761970434152) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2072827) (lf 13423370312))) (node (node (node (lf 13355901063) (lf 14362001424) (lf 13355901063) (lf 13355901063)) (node (lf 855785096552530070) (lf 1130538755527983112) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 16980353229) (lf 7674512145478718750734) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 29139004465171) (lf 13690830878) (lf 29139004465171) (lf 29139004465171)) (node (lf 2089151) (lf 792718756635082774) (lf 2089151) (lf 2089151)) (node (lf 16040960235) (lf 936838887815561252) (lf 16040960235) (lf 16040960235)) (lf 3539325)) (node (node (lf 30239724199943) (lf 963865984212058158) (lf 30239724199943) (lf 30239724199943)) (node (lf 936859236700815496) (lf 1130511270958104632) (lf 936859236700815496) (lf 936859236700815496)) (lf 113038991888536552793096246) (lf 107213927219244)) (node (node (lf 61026049777679) (lf 117661435084876) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 6051171642093026263048) (lf 7852433429) (lf 7852433429)) (lf 140204310257855) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 117653515780112) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 136353669906516) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 7674638242969750470664) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3449251)) (node (node (lf 42333143965709) (lf 12080021532) (lf 42333143965709) (lf 42333143965709)) (node (lf 2039993) (lf 1062934733606715404) (lf 2039993) (lf 2039993)) (node (lf 106994141370981130044981282) (lf 8560081961807954444302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 10256777044239291965446) (lf 17046683678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97926681079912863791333380) (lf 882795697320525860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503516619794991923246) (lf 9076689887159191650340) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 548880)) (node (node (lf 7046897713) (lf 1144013269855109172) (lf 7046897713) (lf 7046897713)) (node (lf 112713566560397) (lf 1062957274601717828) (lf 112713566560397) (lf 112713566560397)) (lf 9372058511608756486326) (lf 1116988376039227438))) (node (node (node (lf 4630683653) (lf 1116988373152940048) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025196665124454420) (lf 1130480481410842632) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1007711) (lf 6051198665889813790732) (lf 1007711) (lf 1007711)) (lf 3293463)) (node (node (lf 43433863667727) (lf 786460) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 1130517865209397262) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 7305649324896429572116) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 237595) (lf 9150503889449974857772) (lf 237595) (lf 237595)) (node (lf 1035937878814244998) (lf 127553751547942) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727329415221) (lf 1044936275599491110) (lf 68727329415221) (lf 68727329415221)) (lf 1597468)) (node (node (lf 59926403964941) (lf 136351656640566) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1130531063778312272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121032761) (lf 100066497658934))) (node (node (node (lf 4764803079) (lf 954875276826345488) (lf 4764803079) (lf 4764803079)) (node (lf 34638441930775) (lf 1130512367248523272) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956932425629850) (lf 7674674273965792755724) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309863)) (node (node (lf 44533509398541) (lf 11677319198) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685058221) (lf 1130512368053829652) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 7674584207470803320854) (lf 1908841) (lf 1908841)) (lf 3195253)) (node (node (lf 1351843) (lf 109962840309806) (lf 1351843) (lf 1351843)) (node (lf 7047028745) (lf 1130517867491098672) (lf 7047028745) (lf 7047028745)) (node (lf 139104664330421) (lf 9076734934150581715000) (lf 139104664330421) (lf 139104664330421)) (lf 139651063988254)) (node (node (lf 103915728511117) (lf 1117002666804510792) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027423944) (lf 1130537662727225452) (lf 14027423944) (lf 14027423944)) (lf 2072701) (lf 13690830915))) (node (node (node (lf 4899086345) (lf 16643981328) (lf 4899086345) (lf 4899086345)) (node (lf 1107989974287310998) (lf 738675560435449868) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510338127) (lf 6493992582353198022670) (lf 6510338127) (lf 6510338127)) (lf 3506491)) (node (node (lf 10182981046450943836164) (lf 639006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564849) (lf 1130511268676403222) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 6789194542823244169252) (lf 1941613) (lf 1941613)) (lf 10938974224)) (node (node (lf 3825524773) (lf 1135002771931267118) (lf 3825524773) (lf 3825524773)) (node (lf 1044949476249731208) (lf 1130517868027969592) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 140204444672231) (lf 1116987276527599660)) (node (node (lf 91277957943850287122137102) (lf 138552156323916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990909030104334484) (lf 7674485120582419595272) (lf 990909030104334484) (lf 990909030104334484)) (lf 1148555359906676926) (lf 1335392)))) (node (node (node (node (lf 1335435) (lf 783720896249823248) (lf 1335435) (lf 1335435)) (node (lf 16308936883) (lf 14362083414) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553853078) (lf 7674674271766769500168) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211529)) (node (node (lf 112711552835717) (lf 963880277192015900) (lf 112711552835717) (lf 112711552835717)) (node (lf 516139) (lf 698139315632504846) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 8781478919489890746382) (lf 1892515) (lf 1892515)) (lf 3178833)) (node (node (lf 963870385950048390) (lf 95669054717996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 954875284611965122) (lf 1062939682415673380) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1144045712696983726) (lf 9076734923155465437220) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 138546787147792)) (node (node (lf 3154485291) (lf 900819986267308086) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1130537660042870852) (lf 130305886822541) (lf 130305886822541)) (lf 8121147497) (lf 1144009973803499566))) (node (node (node (lf 11074084997) (lf 98962489376784) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573461) (lf 1130484879457419272) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 738667307253137420) (lf 1810635) (lf 1810635)) (lf 3440925)) (node (node (lf 95667109314694) (lf 16912449564) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056363) (lf 1071941932995690510) (lf 2056363) (lf 2056363)) (node (lf 7047274567) (lf 792714901499199508) (lf 7047274567) (lf 7047274567)) (lf 3178857)) (node (node (lf 10478020865789331144716) (lf 11543511084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4899528773) (lf 130852286480422) (lf 4899528773) (lf 4899528773)) (node (lf 112434676557187077582389332) (lf 1044942872669356070) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 98966985670686)) (node (node (lf 59927477723173) (lf 7822338331533634011208) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 1130534362313244752) (lf 1712209) (lf 1712209)) (lf 136905708437736) (lf 1116992774085738550))) (node (node (node (lf 2617434119) (lf 117653516173328) (lf 2617434119) (lf 2617434119)) (node (lf 30239992635415) (lf 1130531058946473992) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 9002839847275296391180) (lf 6510321693) (lf 6510321693)) (lf 3457325)) (node (node (lf 10035389090457605750792) (lf 12080021534) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228309039) (lf 1062934734143586324) (lf 4228309039) (lf 4228309039)) (node (lf 136904835915977) (lf 6789194535126662774806) (lf 136904835915977) (lf 136904835915977)) (lf 3277175)) (node (node (lf 3557138469) (lf 954858784151945262) (lf 3557138469) (lf 3557138469)) (node (lf 128107132035271) (lf 1130533260654116912) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135041812513849524) (lf 9002947964452679057476) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 819749701120606252)) (node (node (lf 6936768500368374268044) (lf 9298276015816687157320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1108016360619688046) (lf 14295916691) (lf 14295916691)) (lf 139104664527037) (lf 639043))) (node (node (node (lf 109960357789828) (lf 6442696732) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524279136309) (lf 1130500272888872972) (lf 66524279136309) (lf 66524279136309)) (node (lf 6375989279) (lf 7674584203072756809742) (lf 6375989279) (lf 6375989279)) (lf 3195205)) (node (node (lf 12147925139) (lf 963886874261880862) (lf 12147925139) (lf 12147925139)) (node (lf 104466222612656) (lf 1130531059885998102) (lf 104466222612656) (lf 104466222612656)) (node (lf 13429720636300764741676) (lf 7231952429390097743908) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 107214061027344)) (node (node (lf 3288653833) (lf 7822239241346715402292) (lf 3288653833) (lf 3288653833)) (node (lf 15772246155) (lf 1130533261190987832) (lf 15772246155) (lf 15772246155)) (lf 136905775440055) (lf 1144008871808360492)) (node (node (lf 131403519221903) (lf 117654187327566) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269653250196) (lf 738665108229881864) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8523817057) (lf 16643981379))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17046986878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 16912449614) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 792708304429432840) (lf 5839052823) (lf 5839052823)) (lf 3195139)) (node (node (lf 11476770955) (lf 94564442800156) (lf 11476770955) (lf 11476770955)) (node (lf 136901614297269) (lf 1130511268005314572) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321745) (lf 828740400520151054) (lf 6510321745) (lf 6510321745)) (lf 3162439)) (node (node (lf 954862087049461892) (lf 14362001438) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 1130538756467507222) (lf 1614019) (lf 1614019)) (node (lf 138554371817676) (lf 7305793448880598712356) (lf 138554371817676) (lf 138554371817676)) (lf 112163272884240)) (node (node (lf 3825606693) (lf 98962489589812) (lf 3825606693) (lf 3825606693)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (lf 140204310323383) (lf 95668451000366))) (node (node (node (lf 1089541) (lf 1135001672419213328) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 16643981408) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967253) (lf 7674737322161552801800) (lf 8120967253) (lf 8120967253)) (lf 3375377)) (node (node (lf 918828891447050372) (lf 1117004865827602460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 137998239055886) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 8707800029585975410702) (lf 1990819) (lf 1990819)) (lf 3277145)) (node (node (lf 1515671) (lf 100067101294636) (lf 1515671) (lf 1515671)) (node (lf 98530627489893313900199942) (lf 138001057775654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577896691) (lf 936845484885409830) (lf 16577896691) (lf 16577896691)) (lf 95668450738204)) (node (node (lf 15772000427) (lf 112162400469046) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 1130531063107223622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131113) (lf 13087703092))) (node (node (node (lf 11074183301) (lf 963870381587218448) (lf 11074183301) (lf 11074183301)) (node (lf 6936804533563976614036) (lf 792718755695558664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 828739301008523276) (lf 2056415) (lf 2056415)) (lf 3408159)) (node (node (lf 26939175854093) (lf 1116987273641295902) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107765) (lf 137998641709076) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 7674728321559367811092) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 10551960965571011592206) (lf 810743596881182766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5436416069) (lf 828759098861748272) (lf 5436416069) (lf 5436416069)) (node (lf 136905641320661) (lf 8560118009296671146032) (lf 136905641320661) (lf 136905641320661)) (lf 13087014942)) (node (node (lf 90673421238059478307602444) (lf 13422411848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412305) (lf 1130534363923857512) (lf 53331750412305) (lf 53331750412305)) (lf 136905574121656) (lf 954873077803057187))) (node (node (node (lf 13355786375) (lf 963886874261880848) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730988573316399126) (lf 1098963530357309448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 9076861010750892507148) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 14161436819) (lf 13422362654) (lf 14161436819) (lf 14161436819)) (node (lf 8523341855) (lf 738675561106538518) (lf 8523341855) (lf 8523341855)) (node (lf 16644907208) (lf 828752495148056612) (lf 16644907208) (lf 16644907208)) (lf 3219847)) (node (node (lf 98967120789636) (lf 116559910174766) (lf 98967120789636) (lf 98967120789636)) (node (lf 128106595131529) (lf 1107982275759226928) (lf 128106595131529) (lf 128106595131529)) (node (lf 69827109511223) (lf 9076870070726705397868) (lf 69827109511223) (lf 69827109511223)) (lf 954857689941966892)) (node (node (lf 26941189316623) (lf 954875277631717452) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933397) (lf 6493884492663606050824) (lf 5704933397) (lf 5704933397)) (lf 2089087) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 229392) (lf 1335429) (lf 1335429)) (node (lf 3288702993) (lf 9298122900026426048596) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 1044909887320277000) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 24740957888523) (lf 11677319196) (lf 24740957888523) (lf 24740957888523)) (node (lf 1515701) (lf 1130517865075179532) (lf 1515701) (lf 1515701)) (node (lf 942181) (lf 1098956382188912654) (lf 942181) (lf 942181)) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 139646433230878) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 828752495148040219) (lf 1613893) (lf 1613893)) (node (lf 138554371571884) (lf 8560181053094384680996) (lf 138554371571884) (lf 138554371571884)) (lf 6442999824)) (node (node (lf 7046897701) (lf 117659824472116) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114947084) (lf 1130517868833275972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9372063017957968232630) (lf 107214061436974))) (node (node (node (lf 1409392645) (lf 95662746484752) (lf 1409392645) (lf 1409392645)) (node (lf 93089501971846011145191444) (lf 139654620758136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549304248956256328) (lf 7674485122781442850828) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 3277077)) (node (node (lf 43432789811215) (lf 14227767324) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564843) (lf 882790748645785614) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 738671705299648532) (lf 7047258181) (lf 7047258181)) (lf 3391835)) (node (node (lf 12416360585) (lf 7822338316140471222316) (lf 12416360585) (lf 12416360585)) (node (lf 127008023060679) (lf 138001997414438) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224480056519836713138) (lf 1107982273275625510) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939383836)) (node (node (lf 26941055131685) (lf 117659958689846) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 1130537660177088582) (lf 61028331806735) (lf 61028331806735)) (lf 991337) (lf 963870386754863158))) (node (node (node (lf 1105927) (lf 109956397858832) (lf 1105927) (lf 1105927)) (node (lf 9002857884217955877012) (lf 882790748243132424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 6789194529629104635916) (lf 1728667) (lf 1728667)) (lf 3522847)) (node (node (lf 44533509398543) (lf 95662746484766) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548469) (lf 1130504671472320532) (lf 1548469) (lf 1548469)) (node (lf 16577847527) (lf 6789140491931134230550) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 319523) (lf 819750796135940142) (lf 319523) (lf 319523)) (node (lf 4899512329) (lf 891809493645049904) (lf 4899512329) (lf 4899512329)) (node (lf 139104933028053) (lf 9076861030542101807152) (lf 139104933028053) (lf 139104933028053)) (lf 138546787147806)) (node (node (lf 103915728511141) (lf 117661166649416) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027423944) (lf 1071986464089030764) (lf 14027423944) (lf 14027423944)) (lf 2089211) (lf 112161125417036))) (node (node (node (lf 891795199122014343) (lf 1117010363385823248) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1107989974287311026) (lf 698136016963354636) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 138553297895628) (lf 6051207674188580175886) (lf 138553297895628) (lf 138553297895628)) (lf 3359035)) (node (node (lf 46731190509587) (lf 1117004865827602462) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292335) (lf 1130500273559961622) (lf 12819292335) (lf 12819292335)) (node (lf 15906726059) (lf 1044925280483065892) (lf 15906726059) (lf 15906726059)) (lf 3359103)) (node (node (lf 56628540203047) (lf 117659421818926) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 891813891691561016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140204444672243) (lf 11544059948)) (node (node (lf 91276186993368266130636814) (lf 13690994764) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 639585916427550728) (lf 64327135043605) (lf 64327135043605)) (lf 1148555360443678942) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 245776) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 8560081958509419560968) (lf 999917328870719638) (lf 999917328870719638)) (lf 3482023)) (node (node (lf 42334217707533) (lf 100062001020956) (lf 42334217707533) (lf 42334217707533)) (node (lf 499755) (lf 1130533258238197772) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 7231952417295469838350) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 14429642899) (lf 7527055302971760164908) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 891802896575283236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203773485231) (lf 8560226089090658467876) (lf 140203773485231) (lf 140203773485231)) (lf 1597456)) (node (node (lf 7046832137) (lf 136351522422836) (lf 7046832137) (lf 7046832137)) (node (lf 130306155323589) (lf 1130533261996294212) (lf 130306155323589) (lf 130306155323589)) (lf 2039929) (lf 1135002774548742190))) (node (node (node (lf 4630814725) (lf 1144009971319816208) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 698136016694919176) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608356753915930) (lf 6493920523659648335884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326231)) (node (node (lf 81605370723237347941498886) (lf 136347495694364) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466523) (lf 1044920335231418382) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 7674584206371291693076) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 253979) (lf 11543363628) (lf 253979) (lf 253979)) (node (lf 8486466154191170060422) (lf 138004279394342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867061) (lf 1062950674377408550) (lf 68727597867061) (lf 68727597867061)) (lf 94568939094046)) (node (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1062963871671484496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905775554793) (lf 107214598307894))) (node (node (node (lf 1543626759) (lf 13690830864) (lf 1543626759) (lf 1543626759)) (node (lf 31339772698647) (lf 936833943771676680) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 44533509398537) (lf 1116988373152940062) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091061) (lf 1130517865612050452) (lf 16980091061) (lf 16980091061)) (node (lf 7047258185) (lf 8560027923010472411158) (lf 7047258185) (lf 7047258185)) (lf 3277173)) (node (node (lf 1400995) (lf 7822338317239982850094) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 1044931880975925296) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135043461982863572) (lf 8781695115361749106744) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783720904101576748)) (node (node (lf 130304812916909) (lf 136352864600136) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 1108015261108060268) (lf 5839167571) (lf 5839167571)) (lf 8389566573) (lf 13691805772))) (node (node (node (lf 9740205138888510980100) (lf 16912449552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161174) (lf 85221546704908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 6789140487533087719438) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 10182981059645553156114) (lf 136347495546910) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548473) (lf 936831194120192022) (lf 1548473) (lf 1548473)) (node (lf 68726792233005) (lf 7674638258362913259556) (lf 68726792233005) (lf 68726792233005)) (lf 10938990608)) (node (node (lf 2617548809) (lf 136351119769646) (lf 2617548809) (lf 2617548809)) (node (lf 5302231115) (lf 1044936279022436408) (lf 5302231115) (lf 5302231115)) (lf 140204444672215) (lf 1135001675037114412)) (node (node (lf 97318524510351) (lf 139651667968076) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269653364884) (lf 8559928836122088685576) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9408965512754617893054) (lf 786499)))) (node (node (node (node (lf 1597579) (lf 918828887084204048) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 136353804124246) (lf 16308953267) (lf 16308953267)) (node (lf 6510272597) (lf 8560117987306438590472) (lf 6510272597) (lf 6510272597)) (lf 3260681)) (node (node (lf 94567463469188) (lf 13422362652) (lf 94567463469188) (lf 94567463469188)) (node (lf 417835) (lf 738668406630473742) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 9002839848374808018958) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 1237141) (lf 7527082324569524437036) (lf 1237141) (lf 1237141)) (node (lf 918844288368394372) (lf 1071946881670430756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407344877742) (lf 9076843009546522525732) (lf 131407344877742) (lf 131407344877742)) (lf 139648916504592)) (node (node (lf 3154468875) (lf 7822320307239519846454) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132676) (lf 1130538759554515012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 991351) (lf 1144009971319988270))) (node (node (node (lf 13221568645) (lf 12080021520) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447589) (lf 698140414741495816) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (lf 3473693)) (node (node (lf 11678113930) (lf 17046683676) (lf 11678113930) (lf 11678113930)) (node (lf 2056347) (lf 1130534357884059662) (lf 2056347) (lf 2056347)) (node (lf 7047274535) (lf 828743699055034388) (lf 7047274535) (lf 7047274535)) (lf 3211625)) (node (node (lf 10478164980977407000588) (lf 1135001672419639340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436416071) (lf 138004682096678) (lf 5436416071) (lf 5436416071)) (node (lf 112434676557187077582258228) (lf 1044949469739221030) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 100066497314846)) (node (node (lf 59926403915789) (lf 7896125307828606435400) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1130537660848177232) (lf 53331750412365) (lf 53331750412365)) (lf 1121531563521933496) (lf 1135007172595253302))) (node (node (node (lf 4764917767) (lf 6443089936) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 1062934733338279944) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 9076626823570268815372) (lf 6241820749) (lf 6241820749)) (lf 3506477)) (node (node (lf 10035389090457605734408) (lf 900819985864507422) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228309023) (lf 1130533258775068692) (lf 4228309023) (lf 4228309023)) (node (lf 136355080093896) (lf 9076590800270807924758) (lf 136355080093896) (lf 136355080093896)) (lf 3309943)) (node (node (lf 99517413499013) (lf 963865983540903982) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 1071953478740197424) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135043461982617780) (lf 9076861041537218084932) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 918828892922937388)) (node (node (lf 8707709976289488486564) (lf 9372062992111659581512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 1130538762373087342) (lf 16309215443) (lf 16309215443)) (lf 1139548161054703804) (lf 1597518))) (node (node (node (lf 1006739467) (lf 245788) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 828739301008433164) (lf 8120639543) (lf 8120639543)) (node (lf 8523603999) (lf 8560027918612425900046) (lf 8523603999) (lf 8523603999)) (lf 3227973)) (node (node (lf 14295408787) (lf 116554675683358) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 1062934734277804054) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 7305739405685070168100) (lf 139104127639757) (lf 139104127639757)) (lf 98966985670672)) (node (node (lf 7046832167) (lf 819754094670823476) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 1071957876786708536) (lf 1679437) (lf 1679437)) (lf 136905775308983) (lf 810743601377476654)) (node (node (lf 855780697969082510) (lf 14362001486) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (lf 8389599329) (lf 16644595832))))) (node (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (node (lf 3288719405) (lf 17046683726) (lf 3288719405) (lf 3288719405)) (node (lf 7986667543) (lf 828737101985267720) (lf 7986667543) (lf 7986667543)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 11543085084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515703) (lf 891797947766325260) (lf 1515703) (lf 1515703)) (node (lf 794705) (lf 882783596853903374) (lf 794705) (lf 794705)) (lf 3211591)) (node (node (lf 1237015) (lf 1117010363385823262) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 90170355662884) (lf 1630403) (lf 1630403)) (node (lf 138554371817644) (lf 7674728330355460833316) (lf 138554371817644) (lf 138554371817644)) (lf 10939383824)) (node (node (lf 3288637449) (lf 12080234548) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939109294114947140) (lf 891820488761327684) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140204310192311) (lf 107214061289518))) (node (node (node (lf 872488965) (lf 819750793317302288) (lf 872488965) (lf 872488965)) (node (lf 31339638464533) (lf 16912449632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054145634376) (lf 9076861008551869251592) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3408145)) (node (node (lf 112161729912964) (lf 6443089948) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548443) (lf 792718756098211854) (lf 1548443) (lf 1548443)) (node (lf 1089999768120737954) (lf 8781587005880947834894) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3293529)) (node (node (lf 12416376969) (lf 7527172396562072010796) (lf 12416376969) (lf 12416376969)) (node (lf 98531217785703672605851654) (lf 107762541953062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662515) (lf 1044931877552914470) (lf 16443662515) (lf 16443662515)) (lf 98966985670684)) (node (node (lf 11745452171) (lf 100062001217590) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1062958374113345606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991349) (lf 1135006073083625524))) (node (node (node (lf 13221666949) (lf 12214255632) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 1130500272620437512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 882782497342275596) (lf 1826971) (lf 1826971)) (lf 3440927)) (node (node (lf 44531361898509) (lf 1135001672419213342) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094009373) (lf 792718756500865044) (lf 4094009373) (lf 4094009373)) (node (lf 16040927463) (lf 9002947938064399990804) (lf 16040927463) (lf 16040927463)) (lf 3260781)) (node (node (lf 10551960982613777399830) (lf 98967723868206) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874309) (lf 1130504673351368752) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905641320629) (lf 8707691961886615994416) (lf 136905641320629) (lf 136905641320629)) (lf 1335326)) (node (node (lf 97318390292645) (lf 7896161336625625464904) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 1099005862830047336) (lf 53331750395921) (lf 53331750395921)) (lf 1024123) (lf 963880277192015907))) (node (node (node (lf 10134610055) (lf 14227767312) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669491) (lf 1130537656016338952) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804045) (lf 6051198666989325418510) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 1117002666804314142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 85222217793558) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 882795691481808932) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 3691372583) (lf 9298113871936450363438) (lf 3691372583) (lf 3691372583)) (node (lf 128107132035209) (lf 1130538758212337712) (lf 128107132035209) (lf 128107132035209)) (lf 66528440148023) (lf 963877534184423468)) (node (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433477) (lf 6789032397843495747592) (lf 7852433477) (lf 7852433477)) (lf 8523800687) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 136347495137296) (lf 1597573) (lf 1597573)) (node (lf 11879702701) (lf 9371909876321398472788) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 6789194527430081380360) (lf 135804653068487) (lf 135804653068487)) (lf 3318163)) (node (node (lf 15944059559941) (lf 954862082686615580) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622837) (lf 1044920335097200652) (lf 16711622837) (lf 16711622837)) (node (lf 843811) (lf 6789194530728616263694) (lf 843811) (lf 843811)) (lf 3342663)) (node (node (lf 10256777031044682629126) (lf 16643981342) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681115943860034904130) (lf 828752501791981604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1957999) (lf 8781541981979301953572) (lf 1957999) (lf 1957999)) (lf 13087014928)) (node (node (lf 7046733833) (lf 12080382004) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939109294114897932) (lf 1044942876092203076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9150697582724241866934) (lf 11677491246))) (node (node (node (lf 2483134469) (lf 954858784151683088) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337380) (lf 139654889193596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778333) (lf 8559928838321111941132) (lf 778333) (lf 778333)) (lf 3162391)) (node (node (lf 43433863553039) (lf 117654187327516) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564827) (lf 1130512367651176462) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 6789140490831622602772) (lf 7852630117) (lf 7852630117)) (lf 3539291)) (node (node (lf 1515657) (lf 918828888426643500) (lf 1515657) (lf 1515657)) (node (lf 118210990497927) (lf 114359611818022) (lf 118210990497927) (lf 118210990497927)) (node (lf 2007157) (lf 882806686598234150) (lf 2007157) (lf 2007157)) (lf 13087014940)) (node (node (lf 26941055131661) (lf 12214599734) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197523471) (lf 1130538759688732742) (lf 61028197523471) (lf 61028197523471)) (lf 8121032761) (lf 963870381587324982))) (node (node (node (lf 1543577607) (lf 13422362640) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 1130511267736879112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 26939175837705) (lf 963865983540641822) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548461) (lf 1130511268542185492) (lf 1548461) (lf 1548461)) (node (lf 16040911047) (lf 7231862349700968775702) (lf 16040911047) (lf 16040911047)) (lf 3309935)) (node (node (lf 352291) (lf 100067235512366) (lf 352291) (lf 352291)) (node (lf 7047094345) (lf 1130512369932877872) (lf 7047094345) (lf 7047094345)) (node (lf 139104933028021) (lf 8560172056890246201400) (lf 139104933028021) (lf 139104933028021)) (lf 139648916504606)) (node (node (lf 97318390243469) (lf 9150548940839411433544) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712332) (lf 1130534364192292972) (lf 1712332) (lf 1712332)) (lf 2056435) (lf 112163273048140))) (node (node (node (lf 1122313) (lf 786448) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925142) (lf 698139315498287116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 6789077437138304417806) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 29139004465157) (lf 117653516173342) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325175) (lf 828747553654112278) (lf 17114325175) (lf 17114325175)) (node (lf 16040943787) (lf 1062939679260983332) (lf 16040943787) (lf 16040943787)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 11677728814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044945627757707400) (lf 1130512370469748792) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136905775538391) (lf 11543273516)) (node (node (lf 91277957880799342247591950) (lf 1117004865827766348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134704470319301) (lf 6493893499862860808200) (lf 134704470319301) (lf 134704470319301)) (lf 1148555360443678910) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 138546786844688) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 9002803816279254106120) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3514795)) (node (node (lf 42334217805837) (lf 12214255644) (lf 42334217805837) (lf 42334217805837)) (node (lf 1007677) (lf 1130537656284774412) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 7674674275065304383502) (lf 1990887) (lf 1990887)) (lf 3408207)) (node (node (lf 14429642887) (lf 783720898397323308) (lf 14429642887) (lf 14429642887)) (node (lf 117111747322053) (lf 1130512369127571492) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203773452463) (lf 8781587017975575740452) (lf 140203773452463) (lf 140203773452463)) (lf 136350381572112)) (node (node (lf 7046897673) (lf 138550545711156) (lf 7046897673) (lf 7046897673)) (node (lf 114912724033677) (lf 1071964473856475204) (lf 114912724033677) (lf 114912724033677)) (lf 66528440393833) (lf 1135002771931029550))) (node (node (node (lf 9463472261) (lf 98961281417232) (lf 9463472261) (lf 9463472261)) (node (lf 99517816152213) (lf 1130481580922486792) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 6051207673089068548108) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 95667109314694) (lf 138546787385372) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056371) (lf 1130531059349127182) (lf 2056371) (lf 2056371)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455)) (lf 3228003)) (node (node (lf 1269907) (lf 116559775957036) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 129752774836262) (lf 1646665) (lf 1646665)) (node (lf 66528305913909) (lf 1098979471933243430) (lf 66528305913909) (lf 66528305913909)) (lf 107213926793246)) (node (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 1130533262801600592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775456441) (lf 12215148598))) (node (node (node (lf 2617368583) (lf 1117004865827602448) (lf 2617368583) (lf 2617368583)) (node (lf 65424767508519) (lf 1130517864806744072) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 8707691942095406694412) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 10035244958226898321416) (lf 954862082686615582) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16980091053) (lf 1044920335634071572) (lf 16980091053) (lf 16980091053)) (node (lf 8121032777) (lf 9076536757075279380502) (lf 8121032777) (lf 8121032777)) (lf 3309941)) (node (node (lf 1466531) (lf 918829987938271278) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 1130531061630828592) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135043461982863540) (lf 9076861034940148318264) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878297596391964716)) (node (node (lf 130304007577741) (lf 138551887888456) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1099009161364930670) (lf 14430150867) (lf 14430150867)) (lf 114852565098911132447113276) (lf 13087014990))) (node (node (node (lf 13490004103) (lf 17046683664) (lf 13490004103) (lf 13490004103)) (node (lf 1515577) (lf 137998104838156) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 7231862345302922264590) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 10182981059645083369476) (lf 138546787237918) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548465) (lf 1130517865746268182) (lf 1548465) (lf 1548465)) (node (lf 13429788191944845590604) (lf 8560081973902582349860) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 94568939094032)) (node (node (lf 7046750245) (lf 138550143057966) (lf 7046750245) (lf 7046750245)) (node (lf 15772262603) (lf 1130531062167699512) (lf 15772262603) (lf 15772262603)) (lf 140204444672183) (lf 1135001672419401772)) (node (node (lf 131403519221931) (lf 9298276018015710412876) (lf 131403519221931) (lf 131403519221931)) (node (lf 1098995421161226388) (lf 8781289765007005958152) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523849849) (lf 1597536)))) (node (node (node (node (lf 1335443) (lf 94563234840592) (lf 1335443) (lf 1335443)) (node (lf 8929043885775664726162) (lf 138552827412566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272585) (lf 9002839845076273135624) (lf 6510272585) (lf 6510272585)) (lf 3293449)) (node (node (lf 112159649513604) (lf 954875276826345500) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558540946620442) (lf 738675560569667598) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925315) (lf 7674728318260832927758) (lf 1925315) (lf 1925315)) (lf 3424599)) (node (node (lf 10134659209) (lf 810742497369554988) (lf 10134659209) (lf 10134659209)) (node (lf 954873085387358340) (lf 96767425511462) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139654017663150) (lf 9076861023945032040484) (lf 139654017663150) (lf 139654017663150)) (lf 139646432993296)) (node (node (lf 7181033515) (lf 7896107283534492270646) (lf 7181033515) (lf 7181033515)) (node (lf 8117504253868195217548) (lf 936857584546742342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147497) (lf 963877534721294388))) (node (node (node (lf 10000375941) (lf 900819985864507408) (lf 10000375941) (lf 10000375941)) (node (lf 101716973625493) (lf 738675560167014408) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 6789140486433576091660) (lf 1810587) (lf 1810587)) (lf 3490077)) (node (node (lf 11678113926) (lf 918828887084204062) (lf 11678113926) (lf 11678113926)) (node (lf 9224227824150015983770) (lf 1130485979774369812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927751) (lf 1044916484390043668) (lf 7449927751) (lf 7449927751)) (lf 3228009)) (node (node (lf 10478164998020038606868) (lf 136350985551916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453641) (lf 134150821412902) (lf 44535120453641) (lf 44535120453641)) (node (lf 112434528969722038816768052) (lf 1108015258624950310) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 100060054863902)) (node (node (lf 90671650296583557193433100) (lf 112163608428616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523155985) (lf 1130538760359821392) (lf 44535523155985) (lf 44535523155985)) (lf 136905708437688) (lf 1144014371850010678))) (node (node (node (lf 4765048839) (lf 638992) (lf 4765048839) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 1130533257969762312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 8560226075896518934540) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 1543675923) (lf 963870381587218462) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 1071941933398343700) (lf 8523341879) (lf 8523341879)) (node (lf 16644907238) (lf 7674674279463350894614) (lf 16644907238) (lf 16644907238)) (lf 3342711)) (node (node (lf 810742502000967812) (lf 95663954706478) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147913) (lf 1130534360165761072) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023543) (lf 9076861042636729712710) (lf 2023543) (lf 2023543)) (lf 918841537910636588)) (node (node (lf 8707709976289488486540) (lf 13690847308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 1130538762775740532) (lf 14430134419) (lf 14430134419)) (lf 1139548161054572732) (lf 963886879429279828))) (node (node (node (lf 5033271307) (lf 138546786844700) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 828747552983023628) (lf 8120639541) (lf 8120639541)) (node (lf 17114587351) (lf 8781388847497343172622) (lf 17114587351) (lf 17114587351)) (lf 3260741)) (node (node (lf 12147925125) (lf 14227767326) (lf 12147925125) (lf 12147925125)) (node (lf 581699) (lf 1130533258909286422) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 7674674287159932289060) (lf 139104127639725) (lf 139104127639725)) (lf 100066497314832)) (node (node (lf 3825524745) (lf 100067638165556) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162629) (lf 1130534360702631992) (lf 59928820162629) (lf 59928820162629)) (lf 140204310421719) (lf 819750800632234030)) (node (node (lf 1071961176731410602) (lf 786510) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 7986667603) (lf 6789140484234552836104) (lf 7986667603) (lf 7986667603)) (lf 211114689232992) (lf 16912769148))))))
set_option maxRecDepth 524288 in
private def p22360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16543288c0100c601846698ceb18f613142048cff0b6e16e468d8d19080a0974291856b0db61b34345832b075e345c318c4c709c11026685861d0ca2300467584c5029a018463d806319a6013417f8d1504aa1a2426384c91a2e346c0f583af081218c2344c06b066e138468a466d80d60cdc2728d148ca3342c1a1806a8c6b1b94361461d8c3a342a318c16f1c0a0caa30ec06b0676341c19b834302223002089c4b307da14fa088c03d00f50216377866d053d01ae68a86a7009a18c4035806500d233ac6698c0118f6053434480850b2a16dc2dc8d1b1a32097426184070a4615ac36d86df0d9a19d4328861d0c6a05bc0888113000202ac03a468999d60194600817f19fd18c63538689025e18c2719c0df1c5f0fa401980f68c63345431886a69c5307dc15f4cb587d610a236ec5250b1118c66858ceb098a300434486310b2a16dc2dc8d1b1a32387c20185230d1a1ac436e856b04ba38ba318c689024a33ac344804d19a6342c26282ff080a0ca434586cd0c6204ac65a80df1c511aa61d780b51c351a2668586a919d6131467f806319a6095417f804d0d11386e25f83af064d380624e851c8d53386c60046a79a2a33d460083330d4d19ee17e867a8d4f33d46008d15025e048c67f8d0b0d52334c719840500ba0d9468386a71c0138ce12a8cea8d5338cc67f807b007232d401e8d0700ba101467582550d4f16c43544333860e132c1af833287f715f413843f787ee10e41fd467b87d200cc21486a30d4e1b94358867b0dba0c54246856a8d53037c1f48111085218d433a86a88d131014194868b0d9a18c408880df1c01188e19380b5816a188c3444e358892110c2094e338246334a26ec36509b938c601983e901be0c5408886790c5f1b8c3174e23860a010c7114e2f824a334a716c67b07d21b94351842c944713a427d459d8b3a288a715c405065135b62748d6c9c53044412e86811a35389e06f81109c4b126424d80229c0b38143464e2387360c72206c40d08a538862b684a69c3f014c7044cf599d605fc0bd8cff05f233d22edc5050a12176c6e246818992137a307c60f0d01386e70d8cfe9c3b186c03a41c99bae01d2042c4cb09bd00fe01f80850392027270dc17f19d5386634686b10d9e144a70bc4eb0a1138560f385129c2713ac28e4e11898e1472707c6390c8938360d482be9baf375c33d4e0b8056380a704c2ff0982100c19441d383a6072415f4e078d3e1a1a702c6b10ca5380e17e84b307ce0c526e8c58b0a2a129a20dc30706b2374220cc4190882106a700c129196937fe1f48314863f0c1418f4dfd849e1a2a36cc4c108120ca230fc6b10c3d09ce2688065066909c613882ab04e5138e2dc84e28c471b64311424f8d9a18c2125c24f0546092a6fdc36109b937e621e843705de17c26fbc5771b61057e0a9804102bd196e368865a8107020c04e4df58a4a155a6f9c4a50045228604a88a09be3020c05b4def810602822c8c5250ab116362c684970b210e3e174838e9bdb02ec0d1808303c119ae370866a9bd7020c04f4de98272027a6f3c6870da71b943694de5810602e26f1c1550346008a6f0c59914c9377e00a84a69bbb1314193c2ff064d1b5636686d49bb7085c15f4dd983ca20b26ebc6e50c351a1634286e30c3136be0098dae9bab06840fe4dd3875621326e8c03d063d14a625385cf0a52114a6e7c4c709bd373643583c513f90c4e17e83129b971b8c3424dc9887e11441cf4dc785fa12b41a383129b8b072c15f43898aa6177a053c37508ae0e22051c0a30012029a6e1c3c701b137062338317073d36fe2e6847f0b0e17c26dec13505c202cc0a44dbb8b9a15b42f844318a92129a1c7c1a1041e08021c5c38b08620e3a2f9c5cd05d617ca309c6130c8d17de51285f71451178623585e09b73172c2ef8db78a4a129a303c153007609040b24605800a181c3024db58b9a15b42f884410a5936ce14585c29b630bbc2f74daf803202e26d6c467074522962a885c08d4b085c136460b8c161a9421448899046229404a88888beb17342fa4dab860a054c02480228daf0f84214462b8dca18aa365c6e30d95183e30786d695772af455d84529b53012418e4da78d621a026d2c3fd0851368e1ad8da18996366a043c139010d367e0498095110d367636686a486630c1c1984d9b860e0cca65fc3e9197d36662fc89409b2f08e4293855a9b2b0ba417d4d938c2a19226c8c5cd0be5363e23383f29b1b0b3c17d46958dde1a526c5c67f0c5b1b3431646c58db21b126c4ca270a0624ea6c3c5cb0bc11a7e372867a8d331b1436c867c8c2b185434c46578dd2195a309c6130d3d36162148d838cf61b943514d818cce1b8431d4d6d892635b433c45ef8b9a17ba6bfc67b0dca1af26bec139017135ee27585069af3133428c4d77834207fa6bac4cd0b1535ce0aa8157057d178e2e582d70a06178a6b8c6150c52036231cc6e90c71199637486648d6b0c2418584528c9f068416982be8a4304cc232813e8a3f1b8c32740bf8a3e125429040bd817a004405f46038c061ad424946618da2198232fc6ef0cbd1b9e37486e68c871bbc321464b8d66192a376c6ef0dd935be151826c9adb1b8c35a46178c2e18fa6b5c133012205046b4c0d9126718e43748626904735a44998093104535a6048809710ad359e4f883bd1405) (ReplayFast.packedGroup 6 0x6040978c74810304bc02a83590d4e01ac19b8123010204a46808cd504aa32dc058c0df00660fa463f82fd00ae053435186a10d3e1814317851f062a043424480b102dd02060358055066e0d64353812300ae05340c08129199a2c3458882fd195e037c019867507d219e433f86010c5a3674040807d1c6603cc21684290586116c0a08483080219cc31b46b39c5a19d2353cd09030233ea240cccf04aa33ea1f7c5b118e90e4e01886e0866b12cc18a4331807a0c7203fc4af0baa150202ac33100fe048c02a8c6d18f2101402e8129025e319c63a8c7104aa13147138dfd0651094e12a8e2680ab0154035812300fe0cc409782530756121c4e142738066380a129c06b19a233f467482550c62343c0f588e7133625441768480821f100c66b4055825e0cc403f81230252015463a8c7d030231c202ac06b00aa33341398cfc80ab043c02a83ab1b7a343202ac9c100aa1014674405580aa09540c08d0d196e345c202868b049e389a087c25319a901fe035810f00d601fc6b78065066a1ba203fc06b066201fc01b831d063e119c1c981231c460fbc1e183c913fd123e4ae810b12911206247820287df01ac0978d1b02520fbc125848107820eac41d8cb304523442240c85b083e21721f7c3ef090235aa2f5c4c90b6a1b72240c7070d72120431886b91a26132435385b50a4a17ac278858f091f0acc1354485908e042c43543e58da23404672817d19e509c6244831280ff01fc091806b021e09c46148c7718da0e041f28c79080a26f40948c6707d212144e343e580ca0cd44cf8c7c84e301ac03f810f024609c468c812907ca015403582731a0a310465982fd006201f41c080df07d20c4433c86010f821f14242c46707e611241cf43e5986e33440638dd284e301ac03f810f024609c41f28055025e04a41398d051a1a31046598cfd05fa00c437084ad0b6601f406f86790d3e180435e848f09b10f9661b8cd519a2333c25d83ab00b200c435986e084e70eac20289c084e301ac03f810f024609cc094812f04e20f9402a86cd090a031c61f818118751b3668e8ced04ba36fa242c48519f632bc6818ce505fa12b412e86cc890b12146738cad19e20bf425682590d9b101c718448584aa20fa1f2ccd5199a094e0c08cca821f1b3403283350ddd01fe091884d18da30a441b806b00fe31f468c8c79080a270431886d880ff31b454e8aa1007a267c63c82ff00ba101425d87c706521a1c345824f1b3a32042418485025204bc6338c7501be00b471385b3021e1814129842900fe05241f28da98c9a10d2640c42707c20c7a4cfcc6d04e63204638825d080e167c4cf89cf051609c2426c837024601ac42683ab1b522702426cdb71a3220dc0358c41018e213431888e69b7f101c4cf4db7825e0cc441b812300d636dc1d58d0d19fa36f60c08ce89b6f27046db8da99b52101461b4db7988236a6063884c91cf0eb41d58d0e91bb237413e88e6866301941984c7f890e10b241bc06b18fe20dc68c8d6f867a31e268cc065066920de088806518fe048c318806b1a32031c094812f106e344c26485b509b9346619e8c409a27346419e8d0f1a260eb4203885a8e0f1c1c1e0870a906f346c125833d188232cc6878d11018e0eb411488369ad70cf458b4d1b867a33f268cc33d19a131fe0358c7f00ca1ae21bcc379010d2c5e58a8b1708a531fe03583310d7131ee1c083128ddf0d3c1a28d088dd30d3c63e46e39ade0bea370c3811b8d1b6e2e285250b851b661d583a918fd1b463688cf702f233b2368c1810326338a366c345067a3412002c62d00091ae61a7833d1a190cd626583348d6f13346e846b1858e35aa357c30518f51a9e1828db68cef0bfc36c43898b960e22053c3bd014d04fe099813e828704d40a14149826a05222ebc5c70bad05060998140827704cc09d413d826604f2187c2fd061d0c4617e8310828f04d40a34145826a05120b7c14d02dd0ca617f83288bd317242f4432585fe0c92195c2ff065519d61a586a68c9b19dc32646418cee1902308c6750c21188633a86208c1b1ac4306468d8d621a32319c6b10c651a4e36886928c531b4431446678dc2199a338c6e90ce1182637486088ce71bbc33946698dde19a2356c6cd0db51806371860089271ae424946ab8d6e124a21ac6af086919ce35584348ce31ab421a429f8ce60a7a337c671053d1826337829e800b182400246018c020012306c60d0009184630880049a2f131402f83ab064d345602c8e1a84e70c1c1394d0b8686387a683c05f1bb917862e585e099ff11ec6de40e7826e039a296c5cf0a5917b62e685ec8be317342f8416582a605920b0c15302c1058e0a9816286430c1419044f18ba213c22efc5cb0bbd17762e585dc866b0c1c19a421f82ae087a18ec30506390c6e182831a99eb0bbc6df4ceb860a36a22f1c46b0bc5334e02c805f18e131ee1cb831c8a270acc156826c8917122c28946c386b2366a035c6c319d601ac0c08cfe8d4f00cc3534c01899e366a359ce07064d18fe31f829f0d6619ca361c12f0d851b9626684eb094d1b7e30286868d8733d460046a785fa12b46ff468985fe38aa18ac2fd062919b616a82be8ca3133470944098baa28aa035cd150812132c035840f866e1382206c40f0819187623383f4881301ac19b8d151a160bfc30e804d0cda)) (q (ReplayFast.packedGroup 6 0x2c6a654cca903d2079459d4ca988a2111c21f844d1546079c55d475f827203023aec72b054e0ae40ef82af02722d6453c8b5d161206f40ff8b1f0eae07ac39bc0c1154d1cae15382b903be114409b843f02721cdc5ac8a790e562c243ae83a3074a0c140118b1f093605dc3578b548ebb2c240de875d07060e145a88b49163e0c741b1817514891cae53c8b59054e0ae40ef8451026e10fc09c81531b56008c1d28b49070a1d7c39580910e091e6653a8a6d14e607940db87568e6f32a409b81390e6e06dc0dc8a7302a61e640114c7f875631fa3ccc1b9027204dc0db8a731b5610fc22883a514ea0ae41578d7d03fa29b43cc81e509ea1e0a3ccca7505720a9c157843f03fa29b40f28d870f311cde15382b903be32a4658843f08a20e946be87368ebb04dc09c875d0ebe008a3b1c76307060dfc541476395160e145c54737857204dc157813903fa1d5c39b80230ec21cd4664875c8e6f1d8c3af8737199302cc556838514d932de65b8cb982e2061c5204cb7960e05ec51f4cb3996606240be8b0699672c640b88b32996304e409b83050046128424d82af1afa31dc28e4cab85720abc28e8d7d03f932a615382b903be2cdc0b1817116351d5e09b81390eae1d540114c81836e29ca63fcd7d14d90e2623482d50711182e201860b1c1131ee120816098f3025c0a04c6786160c1c20a483f877a115c04b8141107e319a63bc15503f931b623a85c90266116c3384c6788ae0e32632c54b094d310622d8c36838b112422184168383071414a81c0986f0b1c0488140984f15d42c3c47f0be109be2c3826e96230bc46c840e787be039a586c2d11b0d09be08c826e9543199c1174a9d88fe17ca331c66303e1270e2bb85f08cc7192c33149c182ce07b24dec29d045d267e3338658871b0dd41c6499b8a9e177a306c60d0925252622183a291cf040c1fa48718cd6191a436c1751a4d21a60b281da90bb0f5c20a426182ce098242dc375076921366c983b4907f1a4c31e483b808e0c7241bc095015608240a48dc30f8f18a432447c587d200cc6c283148e0f00ec0b1466d8ab2155410b866c8ddf038410f46e98cc219ba19ac3ed06691b8604286550385125e24b8e00805300a41a6824e8dbf01040b146b9808a1ae236ec527043d090e022824302c91b5e02483208da312742ac46cd8482059235dc049063d1ae611f81648d6712d463d46af86c21382351c10304910dde1bb84f086af132c1ab84e280af015c61386af0d463532357cd3f00ae309c0bf82f91aad1a9e1ad84e08d4705ec69f46a1897e014c01383a901a20c9c342c68500e91a3e01d81648903085c176826e884f10dc20b43a7822a039a127c3e90629015e09780571a9a355c0bc8d3e80af015c69f4111839e058a02bc123084e358c67080571abe019419940578252332408884811952015c262805d080a1a2c1278e2704aa0e9a344c05d080a182e305868a8cf7037c03e802d06570bfc36f805c82230cdc1958d6306820d2c6af8d5d00ca0442195c3370656357419d8d5f0c5f132c270400580660bf406f80051c650cae3178d61066e12046548057029a04a4664803d09061abc31884e100ca018c6328d65096e357c670807d005a0bfc1d780df080a1844347832a8c5f0cdc1a7833d1ac6357c300c0651b41120603084811aba120c6b1812f0c5e355a240c3a70c02347c2408d630c5f060469f4481807618bc19b835f06ce34fc6af8d6102c613140e78c65070212040948cc889030fbc24086788c5f018403d803b1a3e04bc6ab860182e634fa241c03d06ca01ea240cdcb00ba048c670442783020e9e0978d5687430e8421d83a687df00cc241432590da21c420e886880bb017434442538a86129a05ac5a30cf5016602c8d1503d202d2087c3e9196d02c60d484a6810335fc26c40558102015409783ee80ab020402a833700d602c41af8365021e33a467383ab00b2048c6658405064a1a1c345862b049e04bc0948ce5195a38cc13d8e26821f02c4040805700aa0cdc03584811a2e1a2c1278d9d00aa0d9419b812f024604a4129859500d6043c6e6842707d232bc2d186811971043e2028681021d120602a835f0b6204bc67e40b1810204bc2d685b11a01020602a833701020d7c1b280b118e231e463b8cd3098a048c636840506521a2c6ce84808a3f0fa42144481825210a41f48c668803360c18840b180aa02041b2835f066e01ac0588ce919ce0eac02c812319961014192868b1b3a04a421483e9195902c602a8081066e01ac0588481024604a468b868b1b3a147c20284008a3f32ac1f48c7e89070fa4188448180aa0cdc0358d170d16093c02b836504a704bc09181290902333c65884051c4d03ce26485b509bd02c602a808106be0d94682833700d6048c668812f025233f465982550161020604080f318e1020602a808106d200f419b806b04a633b467483ab00b212ec193868b1b96367435d842d19de048c66584050906031c61d839b0dae0c82241c10d19d1094e09782528857121c03542538102015419b806b085634046868d170d16093c02b81230252335465b840504a510b625484d88857020402a8123066e01ac0c08cfd199a345c202868b1b3a1006243842a821b101442d4081810233b402a835919ce01ac19b810d025232b2086c4870d65020604080f398fa) (q (ReplayFast.packedGroup 6 0xa9c18681db063628c428686a714a2298415c82af09c20cdc02c8a3503fe1d7a286ca61027204dc6d582b9055e132c26486a9148207fc02281e7147229a45288a4d088e10fc226841307e60fa4201896286370c6c0178d7d123a1acc265850c8d670c6c0178d7d123a1a9c286c17b14ea2cec595805915450c6e09c8137054e0ae418681db1b560cdc317881c861b2474023830d15a235f401786b305720abc1008ca910610c3621f844d072a0d8441d831b0a12143424a830d1bf52b4648e802f149a298415c82af087e113465b8a4103fe079c5688c7b0d72299451c83f907da2592568c2a7055e0bea48ec04709d6247454dc40f150700bc52c817b166529ce2f88a6f898e146248ec4c71955227e2bb811a9107104c20187ee90a705e4524481d869a0d0c5c347cf9afa2a7a3e4c3ab1afa2ab2395c0d5019e2a2a359c0c9019e29b202cc07d018a0ebc02c44e38be2146226ec189147d103e017819502fa2902017c02f16aa103c5a284dd032e291226ec02f16aa103c5a284dd02a6138a26ec02f16aa103c5a2804709ba1acc2d981370272008c182830716922d34256812902462b1c57584050f891ace01d84e3831a2c2226ec34b09ba138a207c72b005e2d54023840f09c604945758137027204bc3598023060a0c1c5a6836f080a1f22359c6b316a91cae0178b55081e049409b84470272319c01186b382a62c240bb8b1e881f00bc5aa840f163d138e19b834b069e2d2401c8b5089bb00f45a4440f82ee060c584803b14890ca609b8139094637ca01cc395063900be53c8451026e10fc09c8039005e008c1828b4906522d441cf838116a2121c3e7432994f204e409b8039005e008c3548328866716dc26f432989c2137c1838b4d06ce2914029830516920cec01881390e5601d406180b9154d0c7e2a685de805f2074522802f06662d32017c0390d52103c40e8a4514f2054c584802f163e00e435483290cf205cc5a2831f16921acc7018b5116c20d9c271431f8d5210fc22684dd06ca16e418f812d07e90ca658f805f098a054c58481371b960174704832915d62d941fe811b04d205cc5a2481d82a62472354c1370272389201cc04714f2003c0068a6f007220745228b49069a1aa2395c34d0c36186434f8dcb1c16342c5b085b516c91aa622382af0e56138426f835b169a35f40298aa700fa030c35484eb0a3236ec25346a9954e2d7435481eb163d1cae15c82af098e132c5ae8b1f03fe2d34028872b0ebe2a9c03e81eb0d5120765378b4914f22d446e4838116a2121c4f6403994de2d2401d8039158e0a9c15c81db14f210fc22683e907e6220c5a88dc90702207444f809110a5220e223844d06ce138426584c9169a2d94209833b0806271a39bcb0911062912395c13901861cda186c54d07e9011e3958047061a2d24537c03d148a012448ecb09110705d458f430d808e29e45ac872b004a114421f844d061a12c41c283a5110606f4584803b008a291456383f3069a00a41f48683113e1884048807500a22c7a441c43f08a20c341d2804714f22d641c2872b054e0ae40ef8883008a2b1c1868cd4910710fc228830d074a011c53c8b59070a1cac15382b903be2074025812b148a2c240c58b44903b2c2401c8ac7103a089c0978b44903b0a9c15a891c8ebb034c1c0881c808f011c395875d14ba00ec4418b1a939335f455c488382e22cda3aec0470eaf05ec59b43cd844238ba023c72b054e0ae40ef8451087e11343ae8ccb0eae06e4023803d007600e41d283f3079a220c48a89c906ce06245c7488383720e14496881d110603146be8a9a879b113421f803d00720fcc22883a500761d5c0dc83cd070a24b44418b8b18022b42441c883054e0ad4078891d923a04bc12243cd807a06e41e689c8808f0a9c15c81df0e561d74665875714de29cc65c8385122a29340238a8306fa10fc226831b199a0fd265ccccb0eba1cac15382b903be1d5c5398c0114a206e45c58cb912292e2e228843f061a0cec1d2892694e71cac66582a70572077c3ab8a6f08a210fc5c5830d070a0e945394b8b922a29341b08a8383122962539c72b19960a9c15c81df0eae06e46be8a35018a2072537c1b9054e0ae40ef8451087e0e8c52a8383090e24ba4e4c7631716034c40e475788a210fc518803d007600e41d2875714e6062454789c90ec629bc5418cd5887e11341f983e9125927265378a83087e11341b38da3150e0fcc19d83e91391332e665879899a3061c58c4ccf86860d445cf4ccd898e0a9c1578dfb0b720bea665c06f196e06e439582a70572077c2288137087e113409c8dab008a0e940c88cc918f60fe40bd8b2715862cfc1c283ed125933260bd8b22922b2454024803d147d2456526803b16251d7615c82af0eba35f4100475d922a1d7465b49158eba2454658ca7302e229d248ac43f08a21cac01e83a5054e0ae40ef875d19621d5c01e8cc916260e1448a81e7160d332601e817119920e145934cc9922a082c40e4cb1963a05c459d4abb81822aea3aec43f08a204e409b8dab074a1cac01d82a70572077c3ae8c8194621e660bd8a748ebb04e40dc8799070a1d7448a4799949a05ec593472b854e0ae40ef81630e551d760608ca88eaf32c46408a928e571d7439582a70572077c15781ff0ebe32a43ab8cb10f322a4a658c1b50372) (ReplayFast.packedGroup 6 0x2d520c3c28d05f505be0c88b22818300bc0608a3500ce28f40348a51008e111c2268415080a21aa095c3ab1059030652080a9148a011c017800705720abc21f844d03ca07f465b817914921ae40b28a39048229941fa83eb105d01362ba8412808f011c060804d018a0324518404d8182011c64080c1008e033c51a8047019e0304017806914a229042628067147a01342028187025628e40b7825d14d20304520804702fa29640dac5b70d0105be71386330ca6082c0b74187808e033c060885314810306023802f00c204bc06080c5155605e455140c194fe05e453a4047805e0ae422382af089a29e40238aa701862914031806515d607f45a68415080a04bc027407d919e02bc477404f963e2bac15782b5168a09ac12a88df0156252a023c04d000e111c226806100d2019c5228b4d163e2bac0688027029a13145a88047082a0d0c202817f11362d14045812b0656037c5634047866e131402e817f0d0e2d14315818302ea04ac5aa8b09158e0d840b280df079a2d22017c047009e01f40178039807a0d8c01c402f818200bc0da804f03c600ec0c3802f032606240978b0e83c7061c027802f026e04e40118193060e111c21f844d0252048c09783f3159610545778b6916da0fa40e4c4050fc1061e02781c904e2061a0e4c0c1005e06d60a98cb2830f03045c78a8f005e013c6be8ab5018a10fc226812907e62b5c1f48866818301f4027802f05720a9c157836709c2131c35481ff00761d7c0ed8ca905720abc0ff891b041a20c203ecd7d057203040178047055e07f403e8ca9011a061c0c48ab503ca2cca0c3cb0703ca2a7a046c4eb1c2101f60178187055e0ae40fe807d054e03040ed804f011a126c3aa8725036a025c58a87810d863722046c08d005e061c06982af057207f403e82a70182076c027827103c60cdc0e4881b036a2c4c1a38b1883931144223843f089a36840e44271826e04e4182803d0045078e0178187057201f415380c103b6013c2288447087e11341cf8cb303c60d7c0e4c1c91655078e6598451088e10fc2268da1063607260b88b16830f0304658802e80fb023401782b9055e35f40fe807d14ea29b406683ab1bb101f615782b91afa07f42288187054e03040ed808d009e00bc21f81e304e20e7c0e4807d036a1d7203ec0d3160e334c54f84c5075601f40f2862284e30abc15c81fd01a604dc09c803d0d52008c25086f90a3a32a20f1c13702720ce40e4803d0d52008c250851d19521d543c281b50db107265898aad164e06d41d581e5122d061e24f82a7057203040ed804708a210fc18283ee81830234027802f008e114415c8137055e10fc09c81531b5600ec1cf86a9004603046be81fd030e07247098ca883931e0c3c3838107562ab20c3ca7514da0eac0f2878681830c1c0178a87170e034c1c08704811b2a2c017808d018a35f4558408d9afa2cbc545804f005e0ae409b82a7055e04e40fe8ab103ca1bec37c80230076076c03581b51035013e01782b9055e04e4186804f011a29545cf872b123a2ee40ff8b2f0182079c55883af10590236046804f03c6061c0e4838118fe2a1a0e4c7c9170d061e04681c903c600bc1be804f008e114415c8137054e111c21f844d027236ac0ed8e1704e2061c58b42718752061c58e41e3805e0c340e4872b10bd0726046837d005e013c02382b9026e0a9c09c8a3114a2034c1c08a4d1b56076c51f8e17036a0c9a046c047005e103c186804f011a114409b843f027207245188271147e36ac1cf8a4d03c6131c0a98a410faa0d2442941e394a20ce401880d3027229841d484bf00b20f2c51a869d0d36030434f86cb03c6122c189427183920a9c15c815903b628c401781b501a6013c5288271064f29841d4881e84e30a9c15c815903b628c401781b5008e103c186804f011a04dc09c84c71c2e372418284e1063209c20e4c30d009e333c0178799005e061c0e442718eda008a0e4c027005e0c34395804f08a2111c21f844d03922c5c029868506d90726017804f039205ec59541c9861a009c017872b00a61a14186802f0e56103c027808d008e06440298139026e36ac0138cc90392138c683832704e22c9a271c447055e0ea41d586b309d6131c6e785b709c51ace22882b9088e0abc21f844d027207fc55d41c980a607221e5c3a907951a9e5cb80ed16fa0cd463d8bd686db1144223843f089a2c5c5838d170f9d03b658e8b7d0d722b7a046c451026e10fc09c8a8f14b22ec45d180270e560cfc17f80530d4e1acc0da8b1902a636ac1cf836d171e22643e087c3011a008c0228ad71c3a1a7c30280ed06211ace5478a5917622e8c39586a700a60cfc0138451026e10fc09c81871632054c6d5839f06da2e3c44c89270f86008c022815d15ae260407880751bae0c42353c13702720e045c78dab19a118862a1852c87df0e7c284404f809e29041868a5514622a6c2658047060e00bc22882b9026e0abc21f844d027205e465b8a4902a636ac35c839f149a28e41f9838107d20d240ff8a6103ce25521a4c2b5089a13ac6e784a70b7216dc296404f861a00bc09b81390e5605ec0c88cb714ea2cbc5918dab004e1ae41a48b2715860e041f78683024a1884573804f00e90d265978349164d14362a185de86372cbc5938b07070206d4493430d881e2a0c48e802f0572)))) (q (q (ReplayFast.packedGroup 6 0x4e451f4269800a0a9c15a81d9049207440b04109800a0cdc19d862f14a100a60138005026e103c0848159006a07440228c7b000e00940248161044200a448a8a5914722994256834b049e0fa42d4867f0c5a367436a8e33022628f42918a6904d2369408d40298052123c0928af8891f060c0928ae68053123c56b8bc7171e12cc014448f83060d4c5618b3f164e123c70540298052123e6c58e3282130014084448b83ae0e64051440f800a016e02d8a59148206045244335956a065c55541d983b228fc520817314910c7659d81751639052e50385fb140504260a5810914b1089e307811282730744283405b80b604e20ecc1d9031605fc58341d9964605d4587414b82962ccc0ba8b188297060c0c78b0682732dd40c18b22821329040bb8a3e80b7065c0bf8b32809f07640b14005824604a419a8005025e016c027836506be111c2268415025e0abc15a826b081e04240bc825502e6052c20280770271052e2288447087e11345a681c9162d04e609b81390f5a1ec40114109889a10fc1f9813702722b0c5958109164d013e097800500b60a9c22382af056a113403d826b00c2019420a840f009e2b0c5518b2b080a052c0e48631048a2c1c59d8227075e260a0a5cb1f030a2c1c0b181d9008e1214409404f881e111c2268415025e0ad4157826b057205e412a8173063a07f40a58aa7080a013c422431d85720abc0e48631162a2a7c101831d1639103e573817902e62bac0e48ae482972cac0bc8b4c80b7052c02d8b2282972b2c5778137088e10fc226813906ca0d7c1f98b69082a2db4084c3e9080a1f843ef80770045016e577805b029a2b2c223844d00f601840328aab082a2db420284c5021200e47118b7114fe0cf433d4109959610fc22683f316d20fa419d89c6800b04bc01e800515de2b2c5b48b2300b60fa403c862f09c213945b684c90b2a0cec3058b82800b113421f803d07e600dc15382b5025e00ec122806f08a2111c157826b000a2b945608b07122a0fa412a80790c5e267419d8b16800b113421f83f3029605cc5738ac3164e29d411383e912f620e444788d70212022c00243ef881e2dd219ac12f066a2dd41f781c9081f2c640b98b3287df04bc5ba8b5502f22cca19ac12f066a0fbc58f818116890fbe0c9817d16450d1e1b4807a866b04bc0e48333866606340bb8b2286672c3c0c08b06863b07ac1d7848f119909c61f6895a839300ec01a4053826e04e424f84a100450146266851c806b07440b14027804e2ed4028833704e22e4c0298b1b006a12d41f78a5d06ce0d745e08ba7097606345bc812715fa0174343869f049e04b456d405380a2009c5da81c9007629740298ba706b60d1a029c1c900762974029800700822a4c0128051066e0c7403a80c313910c760e4805100760c8c138836f1726011456d83e914ba014c01283370c36186434f8dcb066a342c5e88bd506661a020e4c31d0486014419b81c91782009c5da835b174e0d9c52e8053063a2b6c1388b9307d20ccc226843f07e60a9c0b2824116f20db45ea85251b0e15521b6c5a30c150cce2ca85b50c16015a18ec027176a01440e48bc106ce29741ad8ba704e22e4c19b82a7056a2f4470586791b96342c5ea84c9063a05941998248863b01440138bb506ce297435c8b7902fe2cda0e4c15304e22e4c0288027176a04dc223843f089a04e418e8a5d06ba2e9c1b68bd107e20f9c2078077023e008c57e8c670391103e0138bb500a20c7452e836d04e22e4c1ae8ba7097612b419b82a7056a2b6c019824f0cf2372c02e8afd02ca049c124436d863a29743038b7903022cda18ec4d3068d09c60138bb500a20d8c52e8361068d043615c82a70272027c051804103b9014601383d11769010e1018210804f01441388ab9004e2e9c1d582b9055e2cdc0218bc10c622f3410181eb067a2542028c31d021a0d945e0804380a22c6c0bb8b36804f04340138a9300860c741ac80650d52366a18ec31d14b90ce601b809e863b014418e8b1a821b0eec21f8451073a014458d8027152637a401b810c84e3014458d8d7d00c2043618e8a5c80a3009c54983bb08a204dc21f8139008201440868ba7166e009c54982b9055e09c455c83ab06722d640fe80cd1bb10ce60208139067109c60138a93008204e41388b590673073c04e427180c21d5c52e410d80ca297459b802715261b7c0e7817b16b101466d5839d1bd1009e19c8b3704e22974028802701a2043455c817f068e2de41b6806900ce2e9c57e80750d4218645e68dcb098e19dc26f85b717a90db608689c8867309c41a88a5c863b05d459b4271821a0ce455c410d8776114421f8089074604dc09c80c707de297459b810d075a0eac5e68ba7060e133c03282711b362e4c1af838117820c743818022863b00ec1b64271807a0d6418e410d87de29740638447089a09c40328063174e2bf420a810c84e30fbc52e80c70776114421f8089074609c45c9838110a109c604482b9026e0a9c09c82711b561cb43e681e1012e1d821f7cb3702fe05ec5bc82f916b10f363668165079708fc1fa436d82ee2c6a1a4c47d02910d1e59b818317810ce60308d7c865707fc05e4327888e0abc6c8431b9046203a186c30d0636030c0638a54863728c40658a8a861b28d453680d11561078e0f18b1f032a2cca0f1c17b0306) (q (ReplayFast.packedGroup 6 0x23c4169854f0bc6177c17d8455055609240748129107e02a451488f105ba0d2432286490c721984459813f11fa0a544e0895691fb024c09e483f8d0a20fa478c20b12dd235e16582268af715ec17488d691df06440ca817b1a65239e0bc8c088eaf0b2c290454787ba15bc2a3875691af15ec17389af11ae02f4484896f02ce02ac1058c8291bf048c20c48d785e615ea467c44d088e10522bdc28d0af5233610b826a8af715ec10788cc8af70a342bd46eb8dd6175a2bdc57b119b0b4c17d48c197de30ac0688c909157226c525819314b5226e5238b47032e2d5a063cbef17ca031c6094899980a320c0618c4290a72d1c590817f148d20fe6418bef02fe323a2bdc2f90af51e0e5f58bf1031a2fd22bdc83f144e15ec10b826b05a6048c08e8245038e17dc2e6888f00b60afa2bdc21704da15ec13582d30246047412485b500b61eb43c1483f907e26bc429896e911f137c6e784c90bdd214e0b3890901562146512827d104517d616e81430c92191c330866b03e6099428785f4907f081441f896f10a226bc61388531212042c50d485385b6242405581430c92191c330866b03e60994287855f0bdd21460b389ae907f08144d7896f02ce20fc514484584d224cc06b483f85b61a1448483490c92198440f89fe8ad3157c2df42b992de26bc0b382db0d0a0ae45148a1b12121924323856902161984335826490772a9455182be9073085c3c248378a1e3642411c0bd1909207e28880af03e520760838146903723041ab88fc9027383c354480f8aa2040c12547f789e617723f9c5ef08fe163a3f0c47b13fd1f7e1df89fe8f9f091415f8159033206fa3e6c0ad0f011f2614a81ec8beb157c2fa47c788f6257a3e1c5ad19311f064b78a1b121227b430d86b59c1e089a07cc6b51b7103d649d83571421000607c800101e9112621c844907491bee0ab86fa8f6310dc4a447ad8ba2069415f425b826a190c32f825b01091aa623e86a88f33018403d4787927615d445947858aee09b23afc75f11151e0e16987050436151c12447819ae219223b5c61b19fe27ea3b0c9190aea222a33bc67712451d7e43d861b115d1d76170814884cb07b414e82648c3702ac170861a8d33196c31e46778aea225227dc69909f518be233867688c3118427a862e857325bc48489af143602ac35342a585660a9415c80b08eaf086c29647378ed21dac253472d8a2a1cae28b87058fee1fcc25347038436151c6da461993fe186448446fb8432008a372c2570d851b6667f82e10cc5096e0f6825b028518ce08185028b0b161431941a7834e080a365c2f10b9a16142c080b19ae602c415f46c3934e02b447040bb817a1a140904035806a129c00e80ba8d67086c15f46a981560522353c10b02851a86455822713c91a7615f8d73034a129a34dca01077e27ba342c67b12be02b4468467b815602bc4784677862e0e7223dc0ad08f6052211ac235057d194e28b84a68c671604253462f812a0e361df838c8c4706941bb461b88f2052230cc0ad0291183e0d284f08b7319341954111808204422cec10b08f2051a1fbc10307ed15d62328c3686e7130c0b1803b06e5140e18b83f689cf15c42bd84a689c70b8441b412b86a604aa26ec2c7107d0cfe25c842c84df0bbc137424f867e1a82019c033049d1316163848e84eb0b5413a4269859609a211dc34d1c1505be11d816e898701240b1433186ca0cc225fc2eb0be61b942f844b5937a06fa247c46318f1103e16a81030aa609221abc45f186d089e231822686ab15441fa40db82921f1c06d432b86ea117421a431d886e110415ac55111cd09d62a785dc84d311940a0424d8a061782113c0930281078e2b98e20836b09440f6416f81c21b72095c4ad1c1616a40404121824204ac0ca8183190504ae649817b191504865f68bef02fa2fd2089cc73190605d45f740ed89d603062678518816b03340954035802e377a014c355072a33aa002c027005200d40f18035000a03045228a59009e137201ac0ed000a00d402780c1024a02d2076c035009e00bc00282b9055e03b426584c7065601b2076c035009e00bc003816501da0a4426f40ed806a013c00280c1016b02d40b78b1e816b05ec0bf8b44809f01040274035800a32dc39b4029804e00d401440438806179c2ce4035806a001417c81d8806b03b405a850f03a200d400382b9055e35f402140ed800a13240da84df03b216d401a804504d102d622382af016a13ac53940b5816a2cec18e8bdb02ea05fc01a81d102122df4076802502c22e5c63d8221069a2f5c35385230b32089a05ac005016a044c17c81308227001405a8a3d1482111c15782b5089a044c0ec81b5082e09d4534825d080e26b205ac005016a04840ec8113808a00d205ac005054e10fc15a844d147202d408481d9147e044c1268a6507ea0fac115898a822700140da8a69088e11342dc835709ca373c528841306c229842018a55075227f2084c049006902d60028a39087e11341f98a4d07d20424089840f03b200d400380f31492290409b82af056a09b4534811b04ae130c1fe80b4881f001422382af089a06d42dc8a6909be373c2658a610bea294420984030bce283a089c109000a28e41f4803305fa29040a68a650966380c33c867f0daa09a40da8a690986378429181130a76180c11585d309ce) (ReplayFast.packedGroup 6 0x32c0d841c980d606ee0ba8d30836324243f4892e81db070c4d7827d1449035e514813d1142028c164838912b624ec06b84f301da142424e81ba81db1864125826e81af04f405188a11276096c17482c905aa0bec1c485cb0bba2c342a5843f01ae315c4d782df01da269c15f81f7188a31642f3870518ba060c2648c5481db04f445080a314fa17241098239036230fa06bc13d1142028c164838912b61864163826f0c4e18f432d80d70332062c0df40d785920b542ee854b027a256c12d80d70152036434d827d135d035e1e782031aea373c07680cb0d36035c61840ed81b231243728c6281af166c6174083831601aa01fca2905920b542e981c90bc236244af82c905aa072423585df04b60ba41c481c3027a256c128803f17ce048c4a589af18720acc04180a901ae22ca041c54b188a080c12e8d7518b900fe12882c905aa072423585df0a961784279825b05d20bec0e185cb027a122c1cd803f056603b410180831bc903b60768d751b9e0da41e18c1b1aa634c409189af04ba337a128c13d0592174c0e181c905aa17846c484f304b60ba41c4895b0b96186409982c701ae02a445a825102ae0acc10c862701ba0eec1e18203052a03b46e7836907220c64043802300ee0dc2128c5c9129628c44d782bf05be06645f182510dc1252e0948980916b04f44ad82c90712070c30c80d70152072416a85e109e6096c17482fb0b96122c1cd803f0566080c0768dcf06d20f0c06e86278c4e206e31c892e81af035c31286270c8618e440d834985ca0d2201fc94b007e001415f41c984b60ba416482d505f60e240e1813d0146228449d88b517ce04a44c08955039217724aac21b042626bc16f813d1142028c53e85c9047230fc0d88c570a1206ee24a858b18ba179c2758c58836306ec0d880850c6e24ba45ac13d0386228449d82c90712256c30c826f0c7a18a406e80d70d3609f43614619912a09f445a424b8c7a196c0c581c08387070c51441c98252072412541c3827a0b2416a854f0bbe11ac450827509e60e244ad895511660b1c13786370c7a190c32d81c30536242423e861887870f0c4ff4981937a00ec12247cf85ba2c4423f89fa85930b2451341a7893213340d3802285db299c2ea8a5e8593096c4c0899b05020b341768217027a27bc49d85f711660b242e680910aea18f432d87cf088e17cc2f88515119a04744de800f001a16123e7c281059a0bb410b82050f9e047446649ef84b6266c14082ed1072242409e8a2905ca27ba4cdca27027a24244d7899b0f0d283e05689fe940317dc51349fb92c616744fd49ef88fa1e1c707861893030a344c049e5893a12542c749d187ae272618b8d8e938f083449e43c3878627424e1c87104bd270605c8c76937b058c12249a78ba238324cec3d708ce0c5c1f8499b8c6e190c4c1c96313fd260612d897b859a36524b1c2dd08f5257e04888b28d67173c359495b841a24ea497c0f51165230616a899a914322844428093125d031e06388c10186032c62748a1812222824abc5310c05096e146825a88a70f7c22941438c86050c083826a92971b7c122483785de270a331c6a90c1b192c14f45538a1e198a12dc8b3027a25bc12d82d50aa60e242ee85df09e611ac49d82c7012208240cd826f02db1a640e1416b82da05ac30646a18122066c0df4083800e020a32fc4d10b1506d62e481b48aa7096c4aa896f0d422424175819b0412154c16680ab0cbe22cc32a8637058e024413781c309e6178232fc2e10c86197c0a481f108de20da350c96f0aa604f44868909116628a435486450c7203d2137c2c706ae1a8212dc955121225bc4a58a2704b6085c1378927916615d431b86430ed5096e09e892711660b242e382e10156066c2ba863704b626ba4aac13d1275252e09e8a27129324ec4868909116615d431b864312671aa45144927841224ea0dac6a90c8a19243048661036924760c68d268dd71904375491785d60bea409c8130ae9243617082e31219245649e8091116d23f66038bfb031a3032436c5c30aa92146324862901ae20fe0b38c85031631c23f4ce0f06911f2621b83f28f83112c21e83f28f6b046c098476192e6222c48c876101221e3631e865b03811afe31e80910336196c0df466d812230aa2fac20b041a24622dcc3bf015e03621eac3d519ee21b460a43d587aa060c0c78ce28af70b7406d445d8d8a1afa22ac0c3181d0f565fe8177180904f614682d3027a0a5e174820f05f50a5624c849f0a3104f6484813d0af60b4c126829512de0e244d78cf5026a22cc50889ed0f82286c14b861b08f20f542dc89fe852b04f416982eb05f6242414a896f0156059c4284295840a15ec169854f184e23f42ef8157086e20fc3c687e90156059c08585f4827b24242bd87c908aa0bcc4b787b5145202ac17086a90c8a192431c86290cc226bc10b857b05a609341c482050b9622cc50889ed0126089c22e813d01ae0a5407481ed048a09240bf81c7039e152c53f866c8f6b23f40ab82170f6a20fa3e4c90914521f2422a48fd85a6153c13a81d1048d1f262bd82d3049a0b74102896f01561aa40b386450c9218e433088b313da1f24113483f85a6153c13a84ff03a2091c10d85c5094e13242df44559212115416982fb05ce26ba22ac45511e2289413e85e39a42059c4b744558af6))) (q (ReplayFast.packedGroup 6 0xb8430d85350c8a192431c86650dce198413485d7011213cc05e8c9d03e6143c0f88199053a07840ac822e83e737d46d8416999ea179447885951bee143c34282c50fe21fd448489ff0bfe1dac36c86f10c8a19240ce86390cc214840f780eb01de05a430241ef83e60a6c0f742b984fe33d42f28133058a171c47882e70fe21fd4484868514362894170861b0f0a37dc32286490426143c31c86090cc214840ce81f301d603bc0b486050de217fa111c22312de1a1451480bd017e27fc2888c9a8447050c19482f7044625ba128c11907f5088e486846502660b142e3821111e200fc4848a290d0a1aa432286490c721b9c330852104d208a411180890bae1824279819903c202f405f89ff0a22207c0bf816500762fda0a1c8f100260b9c01f8251078626444b988b7127a242c16181330572066c05582e10caa196c0a1864304260524219866e878725bc4a48cf51212249c49d439b831631f215cc15b0d41094600982e71b1903962a280ec8027004c01f82cf05ee094400982f7059e00fc0728891112a221413c829f841a056c0b08cf281cb004c167829f01ca004c167895a853f00fc48f85750c6e190c01f897d11b2258c4c24251932226c413c825084c70b0c22f80f1027d09464c889c7127a2454118c15b189a057c679422b930624220dac2dd0b39004e0098a26827b13242c9401380260ba417d820f040a0ca4072c9af116603942ea893b02b6019e048878d0ae900de02481648027289c01f80370bea004c4be8923129a19dc44a82c50279004e01b80130422019a071c63b0cce08b2033c5f505f60b64175806701c635242ea82511232056c3b04037935e004c11881b5065214d410a88f10bc60bcc01b822b02ce1a14411422b92e2234461382dd0b7e25ac2af80e1821611e41318871028d00de4b7816705b6242401b81990baa00142fb803f164a34d415f81d119ca08ac65e80e1057216fc2b7821e84a3059c6904231802606d44b781671a6d06d613c8328802726bc00981b483db056c49d41b5944e14bc0da40e5858a09e410a80e4836b0ca41628279042a22cc072c93b02b603942ba413d82b61afa072caa10c75038e01f89911122251446c891f132624344094067807e09e4448894511b2247c4c98133058e02ac0cd81b480270a5c00940399b0208c2009c013144e066401c89af017a059c19482790cf6321201cc5c7007e2514445894d11a20b1410a813305ba0a7c32587c6806f171c09a80ab065207b416282150dd1004e09e82fb078600dc0f084f305f6081401f800500ce17346b982bf0a4e05bc36e80e501c6156c00c80210016004c05b84bf0d0a04c421b807b07e609444e480390142325c65181811911019e01f89af00ce25bc0b3890901560ca413c8b25190a0afc05b80190db90ca601f898e80cf00fc00986dd057e112c222896f0736019c0348415057100de10283c3081e00fc1f7896f144e37c420785cd007e00dc0ec82bf02de1b740718130806f103c2e68089007e01bc094803700f60ca415f86dd01ca006404f89c90aba113444a88e101562112226cc270d0a2144422875e865311346f483291392156a1f7c5cd00261b740e9844d088e076419985f11b22048c0328525099a10542c785b507dd103e044803f144e103c6f8806700d2018400981d90dba0afc15c844b088a1052207c03f135e25bc0b38909015620fc642884504f222421cdc9af007e004c36e839a878700fc0b280090016001c05b86dd135e25bc1cdc1670cf620ea09ec52f007e0ab417988f1059213cc51389af027a076c04488b30723119416586eb04d104f602781650076002400380b7113204f40b3827912890b260ef826f83ba096e020816484a304a424183f28497006c006809e83eb110c1cf41c986160c141f841c38a82123429e41a798a6306c0618c96827b313422a8c8e81db1454329403f851a00fa050c7df13d900460088007014100fe12d82e905920b542e5813d007e0bec0d3821701da2c340e188cd04da0474365800f1379069e16482d5007e04f40d38157043607240fa85df086e11ac70b85f283eb242412d82c90392153c0fa872b135e04f412d82c907121f3c40d864483eb0ba424f84950a2a1fcc25f41c984b60b2458684370e5a17ca0d3c25b05d20b2416a803f05f6172c07685df027a0b242e582d504b60ba401f82fb01da2c344a5854f0a96070c6b982bf03ee07d42f985ef08fe163c0d3800b000e03fc3da41a789a2252c4de811d01f601b40d341c389e60012076c2e9086e10fc71485f281af0074007809c807f04f412d82c905aa0ba401f82170ba6035c07681c312be36220e1c13d04b60b2416a82e9042e03b4279840f12b6174c466811d048a05641258d88836311f4172814681db13cc2848005134d035e09e82c905aa035c2f088a081af0b2416a85e1027a0b2416a803f042e252c12d82e90146035c5f385dd119a09b46228119030617ac62a40d7827a0b2401f81c304b6028c16a821712960ba42ee854b119a09b408e8119048a16242f584c309a20dbc1e783c317d2065c62f403f94520b2416a81c3007e035c2f085d31b12257c09e82c90ba6070c16a803f01ae17846c484f304b60ba417d838912b603b40d881c90497070432e8617125d07260ba8c4483630b241c4813d0916013c4d782df0392) (q (ReplayFast.packedGroup 6 0x2ffc0c18ce4886310c42318173031623f2231cd3302ea3072218cd0119da05fc601442f885e34846938197180910be2178c150302303a217c18302fe3512130c2db04c1103e21088c487f7128c24c858e87df098c1cdce0f03690b7e2a284a6822710fc129800481c703c40718262807314dc01c40f9842a143205dc5b10b4e3272050c5b10f85019e23c803480ab13bc0f04013802600fc07c80670b9a0bac16782fb00aa174c1498287025e08ac05d81a10916028408985f10bde10dc22385170a2a177c15f848305bd028624581a10ba617340ee84f309fe07fc0028517057e120c253852b0a4e17c421b85de80ab004c03382eb01f20b3c17d803f00aa04bc050888f017606840fe8165071f002400380b882270b3c17585cd034207fc12d81a102a6011c15f852b07f61ada050c01300ce0bac07c82cf05f604bc02a803f014206840ee81db09e6022451388b3131e103c51240a191e21a1405e811280ab004c03382eb01f20b3c226401385f2015407c8067014207340e8803f05d6004c58685dd086e11a42c885f0814303e400983b5041e0e3c34280a0871f03e410780bc871b1e0c0cb839a865331d464c818f0f050a6665e8cc302ee32ba09dcc8518ea05dc64c405585f203e4167806705d600fc2e68013065201540e881c702ca2c342ee800b087e150c10f82be81430f3c05082990719015607c8013041e0ed402a813b0d0a02f41e780a100d6062c5f9413b817a0e3202ac06701f20bac009820f076a309c05e838f0d0a0f3c050813b00a90e3e07c8013076a0e3634283cf0142325a194c3b500ce083c2bb8df9161a1a1405e83cf0142074415ccc97053301ac09dc173191103e603382eb02760b4401f895b02c203e417d82930456289414c893b02b60ca214cc5ad19ed08ae175888e81f30be449d806704220bac09d82d10b9a0ca407c85ef0be207dc21b84470bbe08ac6b982bf0a4e1cbc07640f98532019c108832902b600fc0b082eb0abe0e346c8851503f603e443d8895114e09e415c40f980ce0bac2af829906520e346c884cd02b600fc09d82d102c21734048822b01f211ac13c80a30d8630a21c6c06708fe10dc14c822b10f622bc44a80e185ba09e410a80e08457056c09d8b0d09e60a644ad809103821954321822b135d0a6603382eb02760b4414c82e3850e0bea14cc2f905310b7e29384310ab10a660338211007e04ec168816105d6173414c8db10be237e428b851503f6111c2ef826d1ae6149c39b80ed0e8a1cbc06b87a10fae02440ad80ad18510a6614c8210857302b463a40f9961e30fc6b980a308d603e214cc03f131e019c2bb813b12b60a62126c52b043d07b616e80e08277004c13b829312b600fc51388b3131e24ec09d81ed144a0b2c048863d0c7614d432d8667096908be23483f0845b15443514067945200fc033898e83330ba4107844c82b302ac06d40a985c61aa2033c067059e22cc161822f049a27b411386370c861bb41f7815912120b944848349015211f45128067059e1aa44b782e9071e0bec28782870bd215944d741598586019c167824d13da089c31d86670c7a1a4c31b8463012604cc2e48529057226bc508821504f20b7c0788085045a06640ac81dd09e60e321f7c8b30586019c167822f049a27b4113863d0c52024c102820f12de16e44ff422f87de280209dc787144d019e01f813b00ce263c500895b053226bc10a827905a222cc49d82c30122056c29e8a1108d22c342ef84f30a5e07044cf822e85330b444598a2512760b0c048827f02b60a644f6848f0c7a18ec32d8667096a070429787f6853324ec0ad827f1166024416182d105d211ac2f085df09e614bc0e086550cb2197432186670c2e08bc0a08213053210bc143826b103a242229ec2c301e2038c1ab43ef8526004a07ac3cf00d5019e4ad803f1166263c49d82c302b603d4513853d0f0e26bc033863b042a09e42ea8aa081eb24ec048803f131e0b0c16882b9142203d4078863d0c76196c33381c1037e13cc14e83ee8a7b0a24009413b92b6172401f88b3131e24ec4b782e302762422294c2d1063f0b9c18f452585a20ae21eec56f07ba104a290c4d10a5114360cd82c10c1112fe35a847a891b0b5c286448b803600544e044838ff20fec16b82be88bf119c1d2845f074500e6161803904c511e600d8015016d119627f858488bf0c5c1e84455850e245a226c29305f510ce10e826c881f14d41c843fb8946008410f40198032002c04f438d93fe0e344f641f38a4e07ca1f7c5dd078714bc11943b585ae093218fc28905f50ae6234831e853f0dd41df83b4807303c401c429b8036003404e425389e62c32118c2d10bbd089623585e10bbe13f4129413b8122066c09d86451265088e26584a683e711a42ac413b858e04cc31c86570c1204ec11281be83e30b9c2bb86e2835b0f6c1ec821e82d306b4042414381d603bc3084013944e050c0098205041e24ec194815b116615d431e865b0c6e190c04882cb03e5004e00982e7007e0bec15182cf03e205a44ad893b131e024411841f19166004c01f81f10f0a263c13f8a2483e706fc14d87e1121107c64848a0f127615d431b8643069228a20b4c89105f60b3c14f88848287289c459801311e2050c1948211044625bc15c816919ea119416282f7007e24243428a1b144a) (ReplayFast.packedGroup 6 0x1ab426083e7095d13065ce8b290a46097426044af8b76282a249c4450646112c2098b8516d6100c24944918d1a1b0426c43d395da04e457f4353810209ca1a0cb2903022daa18ac491166902d652f8139148d01665bd819714bd015e0c18b40806b016405a8341006a0f4c1e583530052100c68586870d161a7c6ce819100ae166411d8cb516d61ae45674057806a0d0402c855f016a0f4c1e583530322342c343869f00522e6c5c080570d720fa4571405780560c54188805706fa07921a9c44b087a0fc422283230abe104c5a5835316c5124e1f38a0a87a717442e7815309b6129c22283230896157c4414341816a00d41e9806f068216dc429819102f62c921e9c0b50d0200d41a0cb6702f62d0a05ac03505fe10f42e5844b027202d46e784df096e13241a083cb07e2015c274849307a62e745ef8b4307ce08ec0a68a13142a255c33c4493896212bc5cd43d389d21114191844b0992104c25b85cd05fe100c6858a1d14421fac34685610925015e225843d07e21114191841317a62e541a980568797173c2e582430f8215521a0c02917322f3c5ee802b0962342c343869f1c0600cc5ec824315c102d605a813900b217442e7815309b6129c0078163039e0c8c222844b0e2a1f541a084130fde100c5ce8057070a2a621a0c5cb100616d43998093152a175454b405986820164318802905760ac430281ff12a617344ec884f0416179c5b343418c6200d402c82ed96be05ec59e4059816a0f4a021c9c50a22276201ac34105da04e402785d10b9a28cc1e58a6f148e00a42e882bb0b9e0ac40a98a6300b228dc02181ff0069010e19184450b9a112c26d84c914d6104c02143cb948e00a415d82b10c62298c521835583fe19ba176c34105da297a1a0c36707a10bb61918445087a112c52784b10682299c17684df09920fc42098a6b06a70f9c2cc840314150bb65338a4f0ba2173c21e85cb0896054c1a98a6b0992129c1f882ed07ce1f9a1a9ca67149e00a4291835314761ae42b443538b2a299c13983ed0cfe1b54176853a8683293c01485cf0b96090c51d87c10aaa16542da8a6b08061f120f2c5d10b96141205ac44f087a04e408883a4805302d4014833703ca1aec32c423f889e10f41cf804f073907960f28045020605920f2c1e5066e139405a8029047a00dc32c423d887a112c1aa41e583ca02d40148a5b06862e920f2c0b500520d4c1a08a52816b1a3c01483370b2e02d411f80cd869633aa05ac0290b2e08fc2cb80cd016a0cf45a940b5847a165c06683cb00c202d40f243cb867a2cc20f2c33d156502d6066823d0b2e0ac415d806103fa079405a8179051a2dca066c029047a165c31382b1057601840fe8ba1155e2cb41e58b4f03ca2e94066882d098e0eb45d543cb80522cb40c08029066e10f422586550cae1aec30383ca8b2f0cdc1e8423d866e08f211fc23f068a0cec5d0423f97120cf45c64029866e08fc032802889af088c26acb3502f62d5a1a5c44f087a04242f583a2847f0d4c111834b17222cd419b86bb19d600dc26a823f179113561208490847f112c297861d047e12460bf8b76869f16542d0859716d61a6c5cd40298446296c26a822314b61a7401484910696293c52183370d760f8401b82210446296c35086c70daa135c0c0853f14960904533402982a60d2c5278a43029a189c2678a63088a0c1c21e85d1089e0af42908a6b096e0cdc024822314b60d3c52b80290d42297c36284e90d56148c53386cd0302292a350c627099e298c675837d098606ac0148a2314bd0d2e1a586a08d4f290c0be8a468d43088c1a68a5b066e0192111c1530445197e2e785cd0cbd1a6e2e785cb0d351a761a78a568d3709042ab42238ba2173c18382228d0b01040e78dee8cf7174422782bd088a10f45ce8b89060e148233bc181167119be0f389528ccb0e1418941398ba2172c09c465d8ba203062e680c08cb3196452783431711196619d834d14a5195e1a08b6e8cab0d041a58b888ca7048c57d464f96de017c592464b9662017c5d046278ba2173c0a98305094d186625d84bd165915ae25684ab1735130620184c10ad508de11b86ee8c2f16d46fa4611847e057a302c4c909c117fe17585f0862b00ac258831484b7090412d45f585a6193c3d6851c8bd7073c26145e986ce13822f2cd4907ce35022f1cc1907ce307a2dcc1731815167617080ab08ee036a2cdc5f9142d10ae0ad83d10855164623383f08b1f0b442ee45898eae383c0a34581842e0a0c351454b88b620321c6c2f10bdd0dde27e8376827f0b0c09f4329871a0ca2142c2851071151616e86a6896b0b0425a4541858e050210cc291101d03ee07d82188a7b14f4697817b183114f60c888e68a6f3044691817f1a8114ae23a847710310326055875c818b031c06480c5019a2fa206ac0d501a62f820eec15303b90f5637b82070df108d61ea823516ae123e523848383062c821efc3df113511f622d86b0885f1aec0e783a087bf22ac0c8819516ed0e9e1d3842e83bb05540ee421987be086223ccc1302fe3492231c4630842109447d44639202107448343a791de0e9c0be8193180d0e9e4778c0d02f2307210cc219074d10ce169869c88630bbc2c0843280cb019411ec03b00f508d611e8234831f10c423c846302ee063c47e44798862065c0c088fc88c7))))) (q (q (q (ReplayFast.packedGroup 6 0x10f42e5844b06de0fc402e435580620d72095c07f06aa124432e8bd9167a12f4095435580fe19740cb8b7e80ff00cc269835500fe12241ef803306aa122425c807f091e16ae0c181971649123e09c84a90052292c24786bd0b661362247ca4f027212a4014869f06a60444519448980fe12e409c84a90052122435e869f091e12442db8a4f14ce0d4c1398a330b5628ea2dbc4910d3e04e4254802903062ca45a0835304e629dc56285ab839e1842248c5cf0b961242244c139095200a426c85950d36169424445a183062cb21aec19716dd01fe09c84a9006200a41918b89169e0d745b785b3067e1af434f86d306a619d45448ad3039e090c0af8bad04420f9c03f435d827200c40148607025a2eb434f85a90d7a0cfa101c03b0a1e00a415d82b10f322cb4557820303d6254441480ad11950d56019835d06a9165e26983de875f079c521412d80622e240148607175a09cc0968ad286ab00c42b4413980620ebc5d48139169e0d545d2856982fa2cb21aac139169e0d54529851f82f62cb21aacb4f00520aec15883670c622cb41aa8baa875f088c1d78bc302722d5c59a817b09830c8c52d43af875e04e41918a5f07a7060c59c43af86ba2c840c1832301690d760be819514860c8e1ae8064806717442e5823f00661302138c19316a500ce0188ba104462ecc0198b3100622e841388bbd171a088c5d984bd029a12b417e83070052174422785cf057a111421e81530a421ae42538bbf15aa133c29182731ada2eea138c0311742088c5d985cf0b96090c1e9803396e606045984031806200cc1388bb31662060c0c08a57025e2dca138c033047e0794018851f006608fc19180290ba20aec2e782b1087a112c0a98bb700822eec2b484a709922efc598864b0b2e2a3436f81cf16a607fc0f3817b02f2295c5b985610c0e1ae45598bbd15aa0fe41d782708b2f12c41a986791b9638222b4c03100662edc0208bbb09d2147c2588029001e058c0d5856902222a341c284fb89f60d4a2b4c03100662edc007816305760aa40ef82b105f600c428f8033087a172c22586b904b62b541fc8bbd07da12ce2ea87e68083174426385cd0a3100c62e885cd006229bc018851f09660dfc1c08033047e07945e18a95022201040fe44b3806608fc1918029096507f615d82b10b9a07f405f404180660c8c2cb80410b422c840ca85691485168602080330646060c0be8569148d165e53d817d14ed158e55b8aa902fa2a922b0c03b1bd500c601883230066147c11f80290ba2173c22285cd0896054c0f28bcf06fe15845e287d513ea26fc25384c909b62f744f88563082627aa2b0c51f006200cc11f81e5179e0dfc191802909a612ce1b489be806300cc11f851f064600c41d4802906d22712018c3a90ba2173c0a98597075200a42e885cf0b9614142d08b391a0e1a1c2b0869f02222a540188381062226e418984db07c212cc2aa8bd28ac30aec15881ff0ac116861bf89de8ac32ce45ad853583ce258228fc033047e17442e5851f00662e3429a8b99075200a42d086cf0d1a341c59445358ac22e440198b8d047e17442e78153098e129c29a8a8507061f5229acb2902222d2c0bd81790a6916862b08b9100662e3411f815313be0e0c54281111696168425b84c717322ca42748e148b4317442e785978fba129a285c5d10b960744285456b82fa2ca22b4c061068d15865948181030614d65b5812f149d147e2828b94898314145db44bb97a6013c54b43538062199202cc37f070200d656e804f14e100ce01a85cf0b9600cc02c8a5b06a6090c3e0855b04820c52249c17f16690d4e01a8059172200cc52d832306de00a421e85cb08960fc45e483e713962cd40bd8b57027217545e14059806601642ca85a90796122202cc03300b2293c1a0c183165101661a084bb006a0c8c019836f0b9e172c02c83530923090c1e9c2410f82156a1a9c03500660c8c1b784bb06820164256802907a604e435c849114ce0d4c51d4491832a04ac5b143d3897600cc1e98bd30256297a1e9c44b087a0fc401a803306460dbc1e9848980ae299a1e9c0290b9601761f385d5139501661ef8a4b0272016402e812b17010176014844f087a090c08887c1159a0e9402e8a80868300cc093c19701030604521405d87d20e144dd4033806a00a401982430796181c02e812701022b340c08ac4824f00a401a803304860f2c303834100b9020601480350066090c1e5805d0976165425680810ce901762ca8b9115b20fa40918afb080a1a2424487c4806700d4014843d08960fc402e8b91179200cc3298b770b5612cc20287c502522b62019c3e709660c8c01484450b96112c0968ad9006619fc3168d9d024e105457d84050a3e38cc29a8a0c80bb00a425d856b07a62e6c249805d1606049c1e98490892700a4343869f00662b8c0968491970206045a043d38ad612ec01485a907a6124402e43d3892616a41e98123095f2ba40c08af087a700a42e885cd095e049c574817d07a604b455f86750d3e1af419f8d79160112be0938af28927130424983e715e6049c1a0449389821114191844b082616a421e83f1006a124c2b08403095d15860938b0489271114191844b082616a421e83f10b82124c50581810a77100c5a144c1888a0c8c22584130b5212ec21e83f1006a00a4202805d0d16) (q (ReplayFast.packedGroup 6 0x88c33b8bc2806700ac00880330212297c02c8b7b02fe2ce202cc011077600ee1a5803b0dad00ce01580110c4e0164060803316b62d5c02784c714f6093c5af40338022189c02c80c10196131c01940cb805605ec59c8b3d009e093c53b40c185760ac45238a4314b6131c0ff8a63075214d2018c031006d01662698011006e00c4353402b8056016406080cb02231a9c52d40cb8022032c26184f305760aa401581df025607f2065c011098613cc15d82a90056077c158811102560804065896110be082c5548163815623ca088c13902222eaa09cc01106b20192088c02b018213cc00884c305760aa40ef843d089604441ac8ba5169e04e40c98b6f0c0e1ae45d68ad307ea057e1f589f8827300440888359075a2abc095c0611bc9044603282028183004401580590c4e12dc01b80290446131c06083650d76040c068c23d09c9032e1d583a9157903065298a4714c6290c27483a903ce3864683402b80b20eec0088627019a17ac1a5802b06ca088c2638a531466298c1c183a913bd00ae008803707760d2c36b803b005615442e2402b80220eec1a5802a80ff10542c6405980de13cc1dd80110c4e016406084d701960dc403f40cb888a112c26384c908260bb4065817b169e2d9c1d4840313f9032e222844b08262cb41d4853b13f9030600883bb06961b5c01d80cd00b2189c18a84db0055016603784f30776134c02c807f8022113c21e844b19d61aec06683a307be096c02ec6b90c3901662698011006e01642f5803080b31114008830502a610f42e8844f057a01bc1dd84d306e21484279803707461b5c01d88a5005500ee0088049087a112c1e640358d720fd2018c06f05760af415883df032a08d2015c5cb0b9a00ac5158a2f0bf6289a015c5f70bfa359a008c0110056088c01884d503060654590403382f62cd2018c0310056088c0088033077608fc01a8b91166a0dfc01d817f16ee12445e485cb0baa216201dc02b0446004401983bb047e032c0688ab70d0a2a4201ac011068200cc0188011077608fc1bf8183032e2c94248807e806300ac111801100660eec11f80310a160f4c5e14031806200ac111801109062d5a018c02b0446004401983bb047e06540f28bc2805700c40158ba50b420042015c01100622e240158033077608fc014815300b22ea4258837f062619f43628035035600ea01ac031171200cc02c8ba906fe0044015802909620c4c33c82fd0ba2173c0a9816102c6003c253815f165a2eb40bf824116dd004601983bb047e00c415d82a902a600441118b8914a61c1c06080591752077c1bf80351756277c2b0805c806b17442e7803481830044018822314a61c1c0d58b8900660eec11f802902a6142c0888ba9151212c41bf83530cfa1b1401dc5d10b9e288c5d58035898e1f542534011806200d45298ba500222a24018805917522cb430c812a8023030401d8033077608fc0e78011068d04ae0198031171200a41c9869f03021af45b7842d092216945d640c180622e942b48b4e80bb0eb4557403580660eec11f805d025600d40f28a5e806b00d402c85d101822f3a02cc033077608fc0f2403580660eec11f8035172a142c2b58b4a806b12e40198029095a04e426c86bd0d3e0e4c33a80590976090c01a4059805212e401984ad0272136435e869f04e60f9c187812900b104e601983bb047e16541e585a903ca2f4a095c05d060e00cc1dd823f0ba20aec2e782b102a62f0c5c8804f0a162a442538b5707022cd426780d3178a07fc0f3882a80bb0c1c2e885cf02a6017409c81c302562f120e1c1c3167a04bc0c08b7e83870c1c2e885cf02a604aa03fc07f168104e602e83070ba2173c0a98a630257133c253405d806600a4274805d14b6293c25484b906fe04ac523811114660e4c33c867d0d3e1b1435e84f7085a290c52782fd029a06043018a4b0a621244533412b80660174527837f0a1e0eec11f82bb056208141d781ff12b1017601983bb047e00ec02e81390ad60dfc0e18deb0255070e102850f05760ac4100895903d2158a09cc05d007600cc28783bb047e0ac42e681630256073c5a58d7706fe27d44ac851113bd04ae01d8163035612a401980310052054c095867b150a0d3c1c1833f08ba288a095c03b02c606ac222830702a610f42e8844f057a148425c84a9006600a41bf8a230d9218d46d386bd072610b42cf8a9880bb00ec01984e900522e44258837f00ba2d5c0b18111035613ec548407f887a172c22583f107ce17544f4405d805200cc1dd823f137e081428782b106e62cd46bb81e712b100ce018803300ba01fc09584c1174904ae1118a5306ce18c41018baa80ff01740198139006200a42e885cf087a172c225815300fe2e245d282fd096204ac35c849115a60fe45d6827307da19e40af84b3094d057e25b84c709922eac5d78b2d09d2148c0a68602825700c45b78031025504b65b7812b82fe2cb203fc05d04460c5401981390446017432e8bc509d22e442588491179208ec1f3867d0cfe1b1436a85d50b4e13dc27c81c3070a06ac110815f15210176018807f00ba2e2432e8b9880bb01fc019805d006204ac0968b6f03022cb2095c12b025b0c8c32e8a628257124409c84a9006200a45298bad025a1a7c35e85a90c32136202ec4d3006604e4018802900de04ac1aa8491175a) (ReplayFast.packedGroup 6 0x1f7438a874b0ee204ae056847c824f200c2fe87fc822311d423b875282130b4417d41038056040c00b8295001e015a081c715002e0eec14a800f079e1ff43ee85fd10060ed43a58771015a1ccc07bc20d08f9035e3c0814880bf083c02f40d1893e0c2418280d7073e0e84235850680c7018c38a405789320c1c18284df06d100fe16680d0801f00fc00787ef1006015c20e87e481bf0bac2f985ef08fe0fea069c2d108a9034614782fa819b33fc1ba80b3077a2132060c2e102b1027e0cd80b30db100ee0a38e0f04c500d61758c26806711ac4604021842a09ec2b381ec803b159413e81671a71003e007801780261c3a007c7150e661d2c3ee801d002e02e400783c5015a00843ea809f079e024c6164021818200fc3f7803b00560a4c01982210ba60c1c18580cd01a2008401a89c90c2e03a43ab86370c86051420284071941008601f8021002e003c251855b020a16fc44f813081a30c14185812906ce363c63580f10fc9033618384a3060a0c2c1b785c50252363c2ad40cb853e1a5431b40c18ba60162019c0330bf20c143d28809007e1fbc20e87e5016b15441fb40818e2a0f143ee403b88de11d423b8471007501d61778284805700ac3e540658ab61712031c74b01561e4202fc2e91ba900ae0158337002e003c03d40578a9a015a02cc49f0932128c38288090bf2200a02bc305061608ba015c337005500fe23f803e80570f440158307060a015c610833d1845015e1a2833b184900ae1a6802a809b053c0a88608809302b41a4403f860e0c2c026403b860e0c2c3a0804d0ea500d623381c880671c3c01f87a080631f741de87d4805b14f429b402b860e0c141a883431ab100a624a850880230f5c3e4885c80070d943184001806600ac008800107c21b5c1a58b5300922dcc0bc8b30800300cc015804916e60044313802900022ecc11184c900050006019802b00922dcc0088627005200045dd84cf099a000e5d0864b06da2efa000c02b006601245b98271005600cc018824315aa00d400880370442130c0d580290bd604245468bb7005a12a419f86bd0d8218d4315861f1446000407b80930006037c03a8af70246295a018c033005601245b980350022189c01b822100522ef4255803b1776015c19f819300622eda02bc02b006600a40088627006e088401a8bbd09560aa402482b70492134c25b86bd0da614fc2918bbf09a22e84598868902fa2bdc5a9811f06e20332024c035005600cc0088037087a112c12086b9177a0fd456a83eb051e284a01dc4cf099a2e843258059177d00d601580330022189c01b803b16e609045de85a90b3200d201dc5a30b6600d65df84c9176500ce00880370b9e172c0198243048200d42ca85550076034402b403b802200cc01a80370482017a01ac0490076049c01a405d8af2104a024c03b006a004401b8033048201240148445056210f415b844b06c6019403d86bb056a018c42e826b095e273c4d1810b11b900ee0088037005210f42e585cd089601741b186bb056a00ea02ec0350022020402e86ba810300d4008803700661544040805d86c20172040c0290b96173401d4035802200dc01982410c4e00a40408a4b006a2ddc11184c906c204b45c2864f0d760f843054081802200dc01982410c4e12dc024802906c6019403d86bb16de018c1f0868915e100d60198011006e090401a405f86c20d8c2d88b77006b00d452540578b6216b45bb403b93a627742fc89da8067004401b84c300661ae421e844b07ea1aec1b183610dae0e5c1ca82bb0552077c01d82050b5a015c53380b50522172c204405780ae0a442e5818308122ce201dc43d08960fd42e58ad917922f0c1f585a70baa0a4450c4033802200cc35d836306c200ec5bb805d8926296a01dc01100661aec1b185ab0102292a01ac183164900ce008803705520adc351403182122d4a015c031006600ac00880c1006a04240654035967206045bd4031807600c421e844b0c0e00d201dc3bb00221b5c1a58031083600cc01d805d169e2c845af818107522d1c4fc86070d722d8c1f58ac880bb0044019803b0062106c0be80c1165a2cf430386b907522d040af8ac48077004431384cd07761b5c1a580330076017402f86b90182032a01dc445002200c420d844b0c4e133420983bb0dae0d2c01984d3006e088401485cf0b96034c01d405d802200c41dd86d7069600cc26985cf0b960fac02e80d38c0e21b2065cb4703022c82060c17d03262c9202fcac902fa2b1202ecb6302fa2d0201dc05d00762d8a02ec4ab0b5200ec5a78b2116ce017c02cc5231c12379c29f403b941205f429d8b2c806700c401580110c4e111421e844b027200cc1b28bc3174a013c0848a9116ae034c01d86070d722f241fa8ad907d601642668bcb0826100c4324059966a2d5c15d82b103fe2f140f38964807700c4008803306ca00ac5e18109007500ce1dd8011006e1aec066803302060aa415b82490aa2139401dcb7716ae05e459a403380221aec67580310896181c02e40318056004401980c1006200ec11184d702122f0a01dc0111752042428f8b4e806301641dd801100760044269803101830044019802b14be294c08480ca80b300cc02c80c114a6032e11181108183016401980c109ae2d3c0c88b6e8183165c02cc033005600440848ba916f6))) (q (ReplayFast.packedGroup 6 0xc069401d8006034200dc003014100560018062801b008c001c00d0006007416781dd09e600140428186800706240068185002a054c00d87110e8e0be417b8085088e02e43ec81d9066617cc05680031569061e0c481858ffe17e4402417185a204b2054c3c5015105ae167829680cf0b9c0334111855a04420b4c5010c4505360a6816a82af0b6c132415583a210ba0a7c2910459047e14481f082230aec088410588fe05b42f8410388fe03e616882eb016f06142f940a58432130c05a408582aa055c2e682eb057d00be17882be801b172c00682d7005e021204ec093004d00be17981e5005d0036006801b013a0292054c209015e11f2052c5cb05a200bc1798085822635ca03dc47709c501061618226805f05540a982d103b60072013c15f01561e0200fc28b04a1007600e802f05d2040c1ea401d805e007c00e82a102ae054c1478247048a047403d80270b6a049a00ec02f05d6201400f828d094a00bc17582e70936162c03d801f05d20a840ab8153048a00740424027814a01040138cda808309740208d20814b352c0208cdc810b054c042879302ce338c6968d2104b2062c66c811f180902162b2827d1a95007601784a505d60b9c24d858b00f60ba40428207003a1dca042c1530f26159413e8d3902e2340a03dc02f05ce1eda00fc01f005e0bac0528804803f00bc00f82e90e721cd439d819b05820b9c39e82d9042a0bac3a785c90dea1d0c39081330c7e310200fc02f05d20b9c175801f0f521de43df879b02a6081c0b3815b19c5007e01782e9002a006c05b813505ce0b6400f8085020a061c03d80a90e2e17ec385407b842a1724322850d00f5021609a801f005e0ba400a801b016e0b9c006809d020a02143ad86ff01f21ca2082c00d003602743ac86fd0e4e03e610480ab0cd902162e48135005e0b6410a80f90c8a02a438c86f70a4a021438440f9805e0b9c16c80f90a1a14940a7401f805e0ba400d85c905ce0b64006801f02a61d543ca877d0efe1be41608215036e14943c481050e4a02741ab809101e205a20dbc2e90f2617ec3c540f98f7a1dd407c87a6830f1eec2fd87b282d318dc61981691869021610a8135058217240cd850d010a191431b80a904c61bca0a7c02f05d20bac3bc87590e6a1d543b2872304c618dc32180a90ded01ee3b985fb0ed100be01785cb0b9a01ec3ba87790bf21da203dc02f0b961ffc017807b0b9a054c05287a902b62c2c106871c814b128424d84a50bf21c1203dc02f0552061a017c00d02aa00540ab801b00f60b4415f8005005e13cc2f080a480f701ec0aa801502ae0bd40db407b8eda053c0f48153024e13cc14d807b06ca0d9c1d087ff09ea1f4203dc00d002a01ea0dbc2bf053600ba0a7c1e903ce0bd43b6800d003606dc04e814e836f054c0de81b903e9053e0a981f9036e053c0bc8c3a83f3054c6218be502ea30f20f3c15502ae079c15f41e983d21c420facbfd029e05fc67141e9800a35cc08184a10a0e054c67c8d2905ea05cc6a341e7801a005400d809d005d0796006801b013a0ed41254103841a082c3aa82e90915035621d84f0819f040c6d840c787920f0442f40c5818e031406a8bf3019e30b20f1c3c5126907561e783d106c20e920e4c52f09e60e420e1c3c511e5070605a8ceb0431032e0658226835306a41bb419588f60f143e641938ae6145c1c6418580fe17c20b6c5830afe018a0afc47701910186048816d1881010612c82551a59009e66e825719b1000e0af8003098e006c0a98157001a12842f4818500c2010401381930fb21d1c38883a1015a1f441df8ca5193e0e146164193854e074c04e402782aa055c00d82bf087e1144013839d06721d8c3e8418980261c2a0afc003098e17a40af418583f20bac28d418380f201dc011415f89d6131c28c808d05e201046e7815f05a205f42da85430be203b42238d7282fb177c21b843f0be235cc069415f8a0a141c0ea81d71b9235cc06985f1086e07d2030c06103f6023410882cf1bd9056616b848d1b0e13fc031407f899a361c275807e82a315dc6d9400f801e10ca0a4c00f0df5051e00782de8273003c232412d801e0892076c00f01d9039600780e48163003c0584111801e0a92081c00f0b09036600786ca81a7003c0f140d1801e139a050c00f18c902060078de280ff003c6dc4063801e129a011c00f0045016622285cd0896197c03f40438086254a018c15b038100ae007843101d9005e1418480801f1c54015800f041e04b2007c791002e020400b8031001e1d2c170811100c6052432486290e6600ac02c83b50faa082c04980d8806300c43fe406785021a92018c103005604e42ca849900620be426f8499093e128c0338063014100c62ca80170bfa200c01880d301a10426175810882730ba41078d76825b00ac08182e91aed036638a806301b100ae38a8771041a00ac1dd812d002d049e1f28127030a06240b88d32824f051c0b9891c81bf04d42e482e50cc500c601887fc81a3040c06f405785d617ba015c0d1005500c62fd8808805700ac182830706d2049c00b803100ae0c14183836b0e0e01ac24f85090616149458682750b1e10dc2da87e50826107409c4127802e01660938058806300c400b414f99ca33cc0bd8bfe828f34840bb8d4482731e7c0ad8766824f003c093412d8e66) (q (ReplayFast.packedGroup 6 0xd6c0de85cf07ba38d42df84370a4e0afc0e981cb03a9014e01a80bf001e05a405e82f900a600040e881c7039e05541bc83a10f620c6401b81bd03fe151c04d405380a6016c0918149037a093a0a4c1810479016e243818b00d5014e2438064801f02f401a82cf04820f3c11282f305f2007c02d825109b603cc0358001038e073c36b81bb024601e412780770d1e021c2b781bd00a6052400741bb80020c341b582bf1b2e16fc2b78411046e04c2079c18b06ca093c079824a8317062c0dd8c1a8317062c2dc4251844a108c021405b806a089417c824100ca171436d805b038e073c2ad8123010e03ec21180ed0085093e1af88de8497092c1f383e90252331a125cd5b02520fac66242498bf227ca061c17f04920f9c62580c31919092664380c3188d08be2f1822f07ce32740618c5a845f31440618c9482e705cc65e41eb83d632ba0c0c57909c105ce1f48d2e821f043c0c0818d19ce04a41178cac821f04a40878173197e34ea087c10f1a1107ae1f48cfa807b00f4190417782ee35546a781eb07d207d2032c06b00ca06340b98d3c80cb35440bb8d3080b71714167818f00b600040e382f300ca091e11c82be848b26740b480d08483166c50a40d58b861b6c2bc81bd02c6034c0d280d4847f083c0d082cf10d108f63008418845f12b43e240658db601920fac9670bf225a20bcc1791815010e05f8043015e329a0e2c1f5120504de0de85c2814f0f8c053409b845e071420c8417026e0cbc1968081044e026c18c844884770dec2064235878e228a063c3c5018e271209bc13708a5020604080990019087e42f83bd10a9077e0d281de805f17340d0802e82f7306c698817b1a8503962bf821f0f5a0392117c439084d08b62788014844f140400a408181020032112c3c5078e277a111c965084a25d2043c087038a0dec0de421d89b6005210cc3c5078e278a08cc56f02c502060408378802f046400b41ff822e07fa101c3c5078e2782100c3d708ce0ad20ffc115001907f643a85fd10e507ee48885fd121d07e648981f58bf224420f8c8770bf221d20f4c2e705c50616105807c819f21ac03983b5019e05ac1468287116226b44f58905131a27f40c1c2dd058612fa067c86b00e60ed40c28182805700ac06741e7943a17ec510418980460e320b1c4ff002901ce50f886b00e6058c106893882c7286c0c4816b0526058a0c4c86b00e60616105896c813b0b0c0a0407d878e0272039ca1f00e621ac009807d02c505b6107828d12f501f6435801310d601f44828939116202446e689fd015a061a03ec29302d501ce0c4807302c6286a039c07302da286a039c29310d6004c4588dcd00fa061c044896d13fa2414170815f08e61914324864701b618e4330866b00de01cc3ab89cd01d204c40838157135a054441b8df709b610dc2218e1303aa0e8a0abc16703de055c287855f00ad01f60c2807c83bb241423b896d127203240e6ce0f188106e60e381cd057d06264358a1b030725b44f583c7120a009c04988b082870efc0568182817302e40a1414d817205320c3cd6904d1061605580ad12b9060e3c0834882e308541304139841e04e20b6c5f91441058e2fe8a1c82b311d41de837519fe02cc288884c82730a3c4bd41058526245a05cc159030a1d2417580b90a1e04e408285150fb6060c3c741398fda10840b140b9817206141758057020a033c2af87490fda05c43dc40b982da04e40c285f300ae10dc23f89e5161a02e427984fd02c61cc43e987db09ba1dba0c2c8070272061c0b1418382c611cc17f8301037105b60b181590bfa20020acc7fb027304e40ac816d1016171c398816308b604cc181830105261c7c0c1877b0aea061431b41838e62058c22d813306060c040b5875103061e720b6c15902c604e43988303060217e463681890c8a1904149816d18821ddc0b5874d02be1e5a0c2c1850ce5056609c81590c82201c0c4c73102c6116c09983030602172423a843482b314943f1813902b2201a0c2c4770ea10566398826302c6116c09982fd06060c042e484750ce61a443d18275118213cc23587d3070e0f1c3894139827200d43f681590abe1d240b8c16308e20c0c17f818882b3058c01a87ed08e204e417f830100ae1d2428781b50fb6121c0ac41398e62058c22d813306060c040ee85c70ba60b2c0b888371bee11bc2878673086a04e431b864d0d2e0504044828b0e921f6c67f8185077a1e3c1dd87d302d635ec3d841718e6207742e3816308b604cc01a87af0f5611c409c8697090e05c438080ad0e7d07763dc81dd100106e667f80b30371077667a81630fda14940ee41e5843a18820eec41d0fc506f62bc856f002900e610a827b007106e66c983b8836f15443194189821606d4309840a830f17ec3fd418585fe0c0423983b0830711dc6d4815e82e30bfc1808473076505b638d85f90e3d03e623480f882c7004c38641599b260ec20a9c55f03d9051e1668dda815f051c0578162828f258405688d282730c041818670825b11d423b8902816f0bac168846b016d011602281648007000c0b840b7800602da07cc00301f1040e0018102820b000c08240cf8006033a076c00303050396001816c80ff000c03f40d380060562015c0030055034600181468173000c09c40a1800604b2042c00301d9018e00180e48047) (ReplayFast.packedGroup 6 0x270c2a2400b842a059c0da810b1385001e00580070235028624b855a80ff10fc223807f064d019e26f84c900cd0056178819301420a8c094808503520052094c5431b6901fe03f85f0824f37dc2bb828b00c616fa091c0230b7d04860428b10802320dc6fb84410a2e1454008801481d70b2c2e3821501d614cc11485390c12097c0cf814c823b10e427f81630bb2008c29641198736131208bc20d00631a64018411587fe19c2089c9950bf62662062c0c51179043e0578830821b22e42fe88ba820322f42fc88ba81ff2184010884081fb0b4c2e6854f04ea13fc0be40fb931614944ca40f990aa30dc49840f38bf627c2073c46904a61372072c15b01e9035e1068030818f031c48940d59b32250a061c9430bf624fa02ec0c300b9013e30a804e819f383c61b404f815a013a066c0491269031e2fd890e818b17ec45c40c38bf617e451540bf92f217e44bb40bb926e00e449240818bfa27c2036c9410bfa24fa02ec05d145901a623b80cc80c304cc31f8c3680bf21fc47b88c70152205a027c3bd009d0166112821e80970b9c0a3401b800a033a008c57103c9003e163806080130b5400d85de800b0b3c002820f05d20bec0b682930012017a006c00f10690016002800d000a0b3c01a847f05d617c46c884cd007a0694447801105f607f41da8113079e087c00c80648023384c16782f9051a09bc008402d90ee17ec439400f90c633fc40c400d801a0ed40f8400d902a20c443b885f02b22152002c005001a017c0b68009801201a41c78de5047d00260b58125059e083c0f4816d05d2068420c80591b5e093446782be800b02f4004806f000a0ed4006804a801300140078009076a0034028820b009607ec0558121190605fc26f8c8f024a00b2025c05103f6021c105859c801f002400283b5001a0144105808707a2324405581fa801300141da800d040a0144043800900de16740fd4009801a00141da806d017a07ec17c83b500a2057c322863905c211dc04382050156035c04480db001204c400780bb009603f40808080817703ec07f808080970ed40254043834e05fc6444009822e045408e808113a2002418c8047008605742ae80c3045d021e1e28079940a17f45014077936a17f44d9406d840a00141da800d09ca0f440638051017a07ec23b80ab004e0304651808900de065c17c81a680bb17ec2fe8a2e8097157402380bb1172098c4ca40058096001454e800d017a0f3c11280af1922082c02dc9790bf625d2028c05112e9012e05e8225079e081400682f305f2012c0578113057200662e582cf03a2071c00c8b0d0bba0afc0ae81f28033172c0e881c700320592027c47310b5001605e80048033091c2ee4005859e013c002812f0031001602782cf03d202fc17582fb051a001200cc2fb05d602fa002c005059e02fc1e7847f05d617c4062801901c901462fe8976809f00341678205017e125c1e782250b9a11fc17585f10b0619446e782f9009603e408185dd0ab210fc2fa823900c9012e0fd804b0bfa22ec4bb807d13e5012e4f8897500fa22e2023ca130bfa2852021c11d0246012c0ff403d817e01442c34005800a011c279810c805b0cb42648418804b08642fd82028023384c0ef851c801f0cbc036400d859e066400683b5001e0b3c14982fb055a00d411283cf017e0354008857909961064091810e8023034c21d805d0a861764116400d859e003c01a829305f60aac05f800d029e009401684db048a08941e78011021d00b61d3812700f20592012c2cf001e0a4c17d82ab001a053c1e880c7021e048c0a4868f024d003600782cf052602f401a80bf05f60ac415782ad05560c7c2ca83fd00860cdc006837d02d204dc10e81bd0a8e093c164805b021e0d841ad8399005a10641bc81db023a07fc012803d02320fa410580af128e253c13c8c68807b1004214400d844a0f3c236810f024604a403c807701ce003401e824f037a021c1bd84f1009e01ac0798240807b170c01e823b026d010e05e803507a2031c02184230481046601683e707d2046412185e5182e05fc695411997f233040bf8cba821f05ec23c819102f1026e4eb85f913b1016e1e28053940a17e4503400f806a0b3c00780bf05f2035402984db01a6016c02ec5dd023216fa02dc43b0a861764307821c80a700d405f80d5076a0f3c05e85cb030213842df84950996153c20c8053161a075c1798123003e045436e830d0bb5014e21c843700b900f61b4803d06e1003e01a80bf001e014c1e783d102d209140de84db0526170a029c035001e0f5c05e80bf059e0bcc17c801f00a605a410081bd0b8616fc06884cb0832048c08e805b006e363a029c3d7044a014c008805b000207440e381cf061a0afc04d84db021e1274278823708760fd409882b5022a1b72087c1bd01a216fa04dc181038216fc0b2800b0db900461988123025200441af814880a70f5c03285c503a2071c09b82430aa213c401b843b07e5003e01a80bf001e05a402983d105f2026c0e881cf026e08741ad8361037a0f7471a84370749026e17982f900a60f4419b83bb006a02fc0078169017a08142ca82cf07fa026c037836706c6048c094807900ee170c36d80810af2089c07382b303c2022406e86250c8605540878299027607ac0bb817282ab07d40af81c481370f440ec818f043a)))) (q (q (ReplayFast.packedGroup 6 0x2340ea8dac8053008401a886b007a20342a5802910420b0440a8021006a21ac23888750b8e10744338047108e121410a82dd036a00bc2c486450dce056414981b30bae14bc11481530b7d011e09380208053008401a886b005200f62928039883a219a014c831102a008401a886b1042066c17082c110ea171c0178029108d00be09a8190805320c441088151bee217c2878207013d0086014801b008e0ed4175807f05a200e4010816b005e09dc0928213007a1084487403d807a10844d988b913e2060c501403d826a0f3c02c84710102152c07f885710920dd40f681b50216191457a8114804300e4014801b008e0ed4010881510fa238c10a82790842235447682db02ce010431b86690222101c12f4021807200a402383b5003600f401089b3001625d2010c2210042253c4d28185034d00f604081890016212201cc02900720a1c0b5403980722054023802904560ed401e890e809f328c0c68c96807300e40148047076a013c4ba88b9030a27c2027c039008e00a411583b5007b01641e780bd015e328c2d78287192d00e60148051003500a6014887d008e058c01480391172225c01088b11152040c54e896308d6143c324804f114500e601488b919ea00a421088b08053011c01e802911c6243c01c84690206068a01ec163008e00a40418a03127e00f44d9408388420194081846908d602ec0518059079e02442d6822b18bd01964fe89ad127200f60e68962805300f422d8163008e0b44110802b014601641e78029031e027431e8629050e07a4629820502c2020c06e4029879e016467a82210052065c2128a0880530bac03f82d10b9a11a41188b0d0a9200a4058808500ae099c115816100c900ae16885e109fa00aa01cc03911fd00f60d28163008e0b44110803d03ba02a446180e70bc21084279815511a900f61758103153a11a401e86d109d6163a054c1bb140624fc0548974837700844a7817d124906e61e388ea834b011c168821103d1058e023822102c20144435810308d601641e7806b02b62082015c28700550206010884680a310844394047837207ec00d805102d60a1c03b810d008e06d2028c1fd03f6006c028815f021a011e322863903fa088422d804104c6107c210804702c6069404089f68373043403681fb03fa021c620863b0cce18f432d809108b6083435880ad1406169c0cf40e781ce108447a40e787fa108423188c501ce23b20c9c0a9081d06264138021106505c6131892c80c3066c0304141880a0eda088c27902e1029e0c981110311025e1638457012e050431e86930c8204cc053832a82430bc4381831d024106be46188f309ba23aa08cc3fd135605ec49b811913cd06b64d985fb136d038e46188e311fe056c10a827901c506a64ca85fd132d069e4468893112e002c43e414991a6253c01183ef12c9002e13c82e10015034e2bb81511bf2136c069411b842a09e416e811a81c70b0c0714001800206e203fc2a700fd003e110800e813302640a441a5827e03a428189c907b2155a0d1c421120904de16880030bc213f426d81368343085444b403b88ee00ea0cfc27f02b6083425a419987ce0e2a0cbc41d0842284a0c8c2150c1a06d20c7c8890635062e2248d8e82df06b40b78d8e830314944da4061842a0b6c0304111822213c2025c8c1087e10dc01982750a9e172c2df8e170be600a4284849d09da012c2c9417d839a186a0bdc8ff083a241200bc57d002d05ce210832480130ba402b85f10a2e145421b800882c727542fe89d682bb0bc404281f70d65056631c854b101a09a42a0882482630f140a54025936a17e44db400f8036008c0078905004a24e403d886a804b008c007807313d60a3416680330bc2079c27981091162081443581311271003e007802302b20014012816303e201ec06a402582e60df422b815d004a09d4279817b030a20820bdc07b02ef137442f4173851a2a74084850f040a0014034815d00fa217a0aec80d00f6221a0acc023102a0014461887d00bf02a4479400f80be003c011404380de010a07cc24913e903ce07989f4804b00b406180ab004a0824358400f801e001407c86370c86057c42a40f99146116c07c400f800a11dc0b9800f03e2032406a86450c723104080400f859a05640ae80330bc2066c104800f018905ce23f80b702c700d400282e108ee07f40368a9d019202ac0cd82090aa5017e0118163000a05cc00280350066017c2fc88c91102206405488f882c700140b18173902222fc43c80a911d1058e063847f016e07ea097c8ad08462272059c0b310bd033e0e188148047251c0b98023019e0b340028179025e2592067c8d3111a20c4057845b12f2246c0678348804705cc0bb802311a622344188075003605e44a7847105ba06d408586450b12107c31c80e911ae25644b2816312a505e620e801a804705cc0bb8291004625da0bbc17305d60476108803e8047153c46080fd04ea10dc15584ff023a008c2de84c70bd905ce0288389044505a64cc85f9132d058e2a8850282bb11ac460802c82b30ed401980c282ab0824098414f8c5e075c6e0400f89e6003a0a6c2d3025d05260d18378828f0f144b0413d878a261a09dc3c5115104c60cd800e825f0a442a8814f0b0217142df821b027904a609a82dd0b8e06d432286390c1206bc134411b8216) (q (ReplayFast.packedGroup 6 0xd4039815f0c921984323866b0016007c09e80db1bee143c0f7817502fe009c04480bd106e111c2bb82cf05d617341498513057e16fc0178d9718e9007e001897e802b0044006800302d206a401a8073112605f462080230c6e190c0da841d1316049c4bf401180062482006c0031079002e0858156800f0ff40b94003800e004400180c5052605ac4438003000e03141108011052605ac0b0800d02b6002c11a80f4801700540038003018a0a4c2928061116204dc0974003802a0b4400882e9001a007c1498525089a05ac10280030042230c00586370c86001c06689428043003400f829302d600542928003001618ec333863d0cb60b0c048802101e2056c06b81bf09e60a741e1858e8043003400f829302d600542928003044205844f383c701c9000e00a85250526001c0018021126e098c20e86371272190c09b85790b86132c20c8107118606c4211892a8043005416885e109e6003404880311881007e00a82d1001a001c00f80f3008218dc32180210186006c0b58287035a06d40634021808218ec333863d0cb6024c161820d02b6035c0df84f3053a2c342c784690a5e067c11980f11425007e00385e1076a13cc0618091022e3102008c00d002a001c00f80c50a4a22b4008888d10fa228c03d841d0036221a008c015000e007c0628293001a0b441da85e109fa0084446887d110e0b040cd80df0426085444b82e70021008600388bc803f003400a80210a4a007c0128037007605e4461403b84c618dc321815f02f2246a01bc007025a25944f380410c6e190c06488fe804b0094014c05f11a5009662086370c86057c012810f069100960038978803f0054010852505260b441da80030bc213f40128937083a24e40de85c30422007c26582fb08320b64083803b01c5009600a82d10bc213cc0108525052600340aa8965083a108c4a9813712d90086006801505a2001c02d802101e6010431b864302be031a010c0070bc20ed4279815501850036003802d05260884006816b10420584010805901c90086003802d002a2054406852510ce098c31b86430526000c20e886b0af2170c265801f0832041c01d81b105ba212a006c007002a00b4406852510ce00340bc8820801b00840038015005a149443382630c6e190c2958025001a21542e4809710bd009600a8007005a06ac40a8525052608840b0802510d604dc2154025883a00f2010c1ab000e005401682110a510056003801502010076012896300a5005600381f100ba0a4c00a816b01aa07e40428052802b001c0fc847708b607c402e80bf0192191431c8041027e310404e826301f203a406a80890482006c20f809b062e27240c583d907b602f42808227043a02642e180ed09a20dba008c01d04d9002e0208c4102e1001e0148021006a0044167801b020a081410780070a4a0ed40058221034e05240bd807d083a279a005c2891bee15dc06986310b85001e0088021059e0414107801b005208841498037034e008410782930052001c46988e304f2059c05e80af1909001e0108293041e0b3c014803505d6173400d80bd015e005420e80071356002c4b24015878a051c00589a8800f08142388221002a01144a782790236042c2bd817518de31d40038164808b022c049808f01120f84161845b0266081423882210182057c17080710c8a107c31c813f01d201142e3804d01721a0c0058311134a268418b850302de062c5568dc4808b002c0c0402f8aee20dc6fb81510b7e0234263802f00aa034201bc021106e110c6fb850f040a006c01b887d111a04ec454802700d2022420e88a302a222b4046845e806f00840578837088637dc2878205003611c416180371222070c479841d030e032c47f808911d6117c0468150806f00842bb8df7044200dc05085be806f20dc22185771bee08140a885bf011a131c06884ef09c200bc0f08089002a0eec0a78224805f10dc2208037008a0fca00ac027030e25da008c021005e149401480350442011c008801500b20f3c0b0806b02f601440ad888680a3019420e8118808f008401782d104220412017c021052600d40398029005e011c028808110fa230c479841d0aea024447f863d083e1a4c03188e508c2015c2f988eb0ada11042218317014e07242c840818152020404f806081530a4c03180570abe02c404f80a9112d02c6070892480c7145403181228153015c2af80e0813f15d431b8643036a26a4042c3c5015a03da028c047024e02040288083883a23fa040c41d126d01466fb850f00a2018620e88ac80a311c420e857513f218dc1e280ad0c861a540a08144808f250448888bb188218dc20e8643142a06d409389b4805f008401a80730052011c2e38459058a014401788e310fa230c03088d2805f171c0178083010205244464083924a24dc1f78886805f0b1422c80af005e223448d8147129e1ac410a8128805f04d416284590b8e11c40af82e10c8a191c31c86e70cd602044928887126a042c01784bf0b1202740ce841f126203a4077808901d624a42eb831709e6062a040c15f0c8a0b8409a817d03421432028c211023d011e4a08911117605f44bb403d905e002c4214029804200a41678815006a21ac2a5880d020a083c418800b108e37dc41b885f0a1e10dc2218cff00d21074322885510ce18e404e81510112) (ReplayFast.packedGroup 5 0x4406816d006609d442a84f302ee2082005c001001a00440074009800e003400083890012030c0cb801a8013001c0168131000e00b4062820d08fa02b40a5800780020034175807f051a04240048007102a002c0b583b50032223c0dc80bd079e01ac057804e801700340008009000e0e24005801708c5002e00680010012001c43e88150006003c011819311e50026175828d01fa00d4025400780020034175807f059a001c00e800902da002c00a801f002f0a3408482eb00fe0b3400b401f80ca22c200ac01500190076006800f002b00041c48196800f0004006828d02120bac03f82cd000e0054435801782ba2a7200ac00d000200461c480388017085c06c4007801a00041c48007001d000600081f9001a002c000805d000a0534008801a8017003400081f100ba035400580a5048204041ab86370c860054039801700390056006800100ba0294008c41d0481002e006800103e2000c007802302fa0402000c00103f60bac006803f040a00d4039800b0006244443e8011027201d401180bd019e02bc471818702ce024c64488eb07a206dc0bd4011801a004409080828023230c014887c80172054000c00d0022000409c8003004600540af86470cd6192433080ab05d600fc1028075000a01cc00f83c5001626a200fc0030022003400081390046005405582eb007e081403a800500e611dc06080270112008405e801e8043057c323866b0c921984055841d001626aa00fc28f063a02d42a885ff0b8a15cc3578042802b000c008800d000204e4011800505d600fc102807500e6211c24281b50c92191c330866b0166055a000c011000a01cc23b82eb001a0b3400181fd051a05b417d8023040a057c05586490c8e1984335800b00ee019c10b80bd010e0304037833500020ca2008c2eb001a004401a803f00e6081400f8015024201d401083c503c604ec04f8a04804310744fc8937025622b200fc011001a00d400a8121007201ca00ac01105d60474006401185d6003416681fd00da0a3417d810d040a021c23e80ad00f10036006800311b50036006801b083a00540088595000603ea006c00d0042007c31b8643000626640248986804300540088595000600d407d841d1319007e001801e8023004400d800308422652008c011001a000c4498091022604f411580250042028c1e78c5f0b5a2652010c00d0006224c0898021002a02dc015847f00c9009621080f7015a2622010c0150006008400d841d084203ea010c00d0006008c0af86450c72007e0088c4111250056001816903520054167801f041e041200fc00302d206a400a800d0046082c23b82e10156))) (q (ReplayFast.packedGroup 2 0x9d4019800b000605b42a7828f000e0b3417482fb040a13cc1c4800f117a221c45182e5012a0654454400f81460f3c0078d9f18c200444a181431269004662084dd0c7a27e43498198801f27d44ef893105ca02440ca400380020034004800b0006008c007803307121074456818513cd002e00680090016) (q (ReplayFast.packedGroup 1 0x21bc000c001001a000c1c48007000a05ea003c001001a001c019800304ea13cc0d7887c800f000c00380c680070004006800900660164000800d0012) (ReplayFast.packedGroup 0 0xc00080128007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22360 : (runProg 6 (evenMask 217) (s22360,get4 s22360 0) p22360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h83 h96 h103 h108 h114 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22360 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4715 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,(R (R Z5829 u103 103) u112 112),Z1198,Z1198⟩,⟨(R u44 Z2193 44),Z6798,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3317⟩,⟨⟨(R u1 Z207 1),(R (R Z5072 u78 78) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),Z6060,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z7093,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3639⟩,⟨⟨(R u76 Z500 76),(R Z5295 u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2770,Z7516,Z2770,Z2770⟩,(R Z4003 u72 72)⟩,⟨⟨(R u20 Z998 20),Z5608,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1937,Z6524,Z1937,Z1937⟩,Z3038,Z4386⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1307,(R (R Z5859 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2248 44),Z6839,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3359⟩,⟨⟨(R Z296 u72 72),(R (R Z5160 u78 78) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1484 93),Z6115,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),Z7143,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3725⟩,⟨⟨(R u76 Z594 76),(R (R Z5439 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1763 u114 114),(R Z6404 u83 83),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7567 u83 83),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,Z6572,Z1973,Z1973⟩,Z3061,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4841 u72 72) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1348,(R Z5978 u83 83),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z6950,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z5217 u79 79) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1505 29),Z6178,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2589 49),Z7227,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3799⟩,⟨⟨(R Z695 u16 16),(R (R Z5504 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u44 Z1826 44),(R Z6440 u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2972,Z7633,Z2972,Z2972⟩,(R Z4232 u79 79)⟩,⟨⟨Z1118,(R Z5762 u103 103),Z1118,Z1118⟩,⟨Z2035,Z6654,Z2035,Z2035⟩,(R Z3102 u108 108),Z4553⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4880 u72 72) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,Z6014,Z1382,Z1382⟩,⟨(R u45 Z2337 45),Z7013,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩,⟨⟨(R u65 Z440 65),(R (R Z5253 u79 79) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1567 29),Z6220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2677 u84 84) u114 114) u120 120),Z7390,(R (R (R Z2677 u84 84) u114 114) u120 120),(R (R (R Z2677 u84 84) u114 114) u120 120)⟩,Z3861⟩,⟨⟨(R (R Z931 u84 84) u114 114),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z931 u84 84) u114 114),(R (R Z931 u84 84) u114 114)⟩,⟨Z1856,Z6482,Z1856,Z1856⟩,⟨Z3000,Z7810,Z3000,Z3000⟩,(R Z4338 u103 103)⟩,⟨⟨Z1146,(R Z5793 u103 103),Z1146,Z1146⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,(R Z3208 u128 128),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4720 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1204,(R (R Z5839 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2209,(R Z6808 u83 83),Z2209,Z2209⟩,Z3323⟩,⟨⟨Z247,(R Z5099 u78 78),Z247,Z247⟩,⟨(R u96 Z1446 96),Z6068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u49 Z2490 49),(R Z7099 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3645⟩,⟨⟨Z529,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),Z529,Z529⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6354,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2783 u114 114) u120 120),Z7525,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,(R Z4022 u72 72)⟩,⟨⟨(R u20 Z1002 20),(R Z5629 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1946,Z6536,Z1946,Z1946⟩,Z3046,Z4394⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4816 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1323,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1323,Z1323⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6887,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3395⟩,⟨⟨Z300,(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),Z300,Z300⟩,⟨(R u93 Z1488 93),Z6124,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2523 49),Z7165,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3732⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5469 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1789,(R Z6412 u83 83),Z1789,Z1789⟩,⟨(R u113 Z2933 113),(R Z7573 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4142 u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1983,Z6584,Z1983,Z1983⟩,(R u44 Z3066 44),Z4466⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4846 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1356,Z5986,Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z6963 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨Z359,(R Z5221 u79 79),Z359,Z359⟩,⟨(R u29 Z1509 29),Z6188,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2603 113),Z7285,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩,⟨⟨(R Z748 u16 16),(R Z5524 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1831,Z6454,Z1831,Z1831⟩,⟨Z2978,Z7640,Z2978,Z2978⟩,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨Z1124,(R (R Z5770 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2048,Z6664,Z2048,Z2048⟩,(R u45 (R u29 Z3121 29) 45),Z4568⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4886 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1396,Z6022,Z1396,Z1396⟩,⟨(R u109 Z2361 109),Z7042,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3572⟩,⟨⟨Z459,(R (R Z5277 u79 79) u103 103),Z459,Z459⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6244 u83 83),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2682 49),(R Z7492 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3875⟩,⟨⟨(R u20 Z942 20),Z5571,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1865 u108 108),Z6494,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3018,(R Z4350 u112 112)⟩,⟨⟨Z1158,Z5800,Z1158,Z1158⟩,⟨(R u44 Z2151 44),Z6723,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3237,(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4775 u72 72) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2235,Z6819,Z2235,Z2235⟩,Z3327⟩,⟨⟨Z261,(R (R Z5122 u78 78) u112 112),Z261,Z261⟩,⟨(R u76 Z1455 76),Z6080,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2502 49),Z7110,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3671⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5308 u56 56) u79 79) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1734,Z6359,Z1734,Z1734⟩,⟨Z2807,Z7536,Z2807,Z2807⟩,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1006 20),(R Z5645 u112 112),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1956,Z6548,Z1956,Z1956⟩,Z3050,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1330,Z5954,Z1330,Z1330⟩,⟨(R u45 Z2299 45),Z6899,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3427⟩,⟨⟨Z314,(R (R (R Z5179 u56 56) u78 78) u120 120),Z314,Z314⟩,⟨(R u93 Z1492 93),Z6138,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),Z7205,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5477 u56 56) u120 120),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1813 u103 103),(R Z6420 u83 83),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2947,(R Z7580 u83 83),Z2947,Z2947⟩,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨Z1102,(R Z5700 u112 112),Z1102,Z1102⟩,⟨Z1998,Z6606,Z1998,Z1998⟩,(R u64 (R u44 Z3071 44) 64),Z4492⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4868 u72 72) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1362,Z5994,Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6982,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3503⟩,⟨⟨Z366,(R (R Z5230 u79 79) u112 112),Z366,Z366⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6198,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2615 113),Z7311,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1836 44),Z6462,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2988,Z7706,Z2988,Z2988⟩,(R Z4251 u79 79)⟩,⟨⟨Z1134,(R (R (R Z5779 u56 56) u112 112) u120 120),Z1134,Z1134⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z6678,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4895 u72 72) u112 112),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1410 u83 83),Z6036,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2383 45),(R Z7082 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3594⟩,⟨⟨Z478,(R (R (R Z5287 u79 79) u103 103) u112 112),Z478,Z478⟩,⟨(R u93 Z1594 93),Z6252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2731,(R Z7499 u83 83),Z2731,Z2731⟩,Z3888⟩,⟨⟨(R u20 Z990 20),(R Z5578 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1869 u108 108),Z6502,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3029,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1172,(R (R Z5811 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z2183 u108 108),Z6737,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3260 u128 128),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4783 u72 72) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z5850,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u108 108),Z6829,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3351⟩,⟨⟨Z283,(R Z5148 u78 78),Z283,Z283⟩,⟨(R u29 Z1473 29),Z6096,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),Z7122,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩,⟨⟨(R u76 Z548 76),(R Z5426 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,⟨(R (R Z2834 u103 103) u120 120),Z7543,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1042,(R (R Z5649 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1966,Z6556,Z1966,Z1966⟩,(R u44 Z3055 44),Z4416⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4831 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1342,Z5962,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z6921,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z5187 u56 56) u78 78) u120 120),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1496 93),Z6150,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2576 49),Z7213,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5495 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,(R Z6432 u83 83),Z1819,Z1819⟩,⟨Z2964,(R Z7586 u83 83),Z2964,Z2964⟩,(R Z4198 u79 79)⟩,⟨⟨Z1111,(R Z5753 u103 103),Z1111,Z1111⟩,⟨Z2003,Z6614,Z2003,Z2003⟩,Z3093,(R (R Z4499 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4874 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z6988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3530⟩,⟨⟨(R Z377 u16 16),(R (R Z5242 u79 79) u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,⟨(R Z2649 u56 56),(R Z7320 u83 83),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3854⟩,⟨⟨Z883,(R (R Z5555 u56 56) u120 120),Z883,Z883⟩,⟨Z1848,Z6474,Z1848,Z1848⟩,⟨(R Z2996 u114 114),Z7733,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4318⟩,⟨⟨Z1140,(R (R Z5785 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 Z2115 109),Z6692,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3201,(R (R (R Z4634 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5064 u78 78) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z1415 20),Z6054,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2395 45),Z7086,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3632⟩,⟨⟨(R Z485 u12 12),(R (R Z5291 u79 79) u103 103),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6270,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2756 u56 56),Z7507,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z3994 u72 72)⟩,⟨⟨(R u20 Z994 20),(R (R Z5583 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1906 109),Z6514,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3033,Z4366⟩,⟨⟨Z1183,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1183,Z1183⟩,⟨Z2187,Z6752,Z2187,Z2187⟩,(R u64 Z3267 64),(R Z4704 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4716 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1200 u83 83),(R (R (R Z5832 u56 56) u103 103) u120 120),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u44 Z2197 44),Z6800,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3318⟩,⟨⟨(R u65 Z221 65),(R Z5093 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1442 76),Z6062,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2440 44),(R Z7095 u83 83),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3641⟩,⟨⟨(R u76 Z501 76),(R Z5297 u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6284,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2780,Z7520,Z2780,Z2780⟩,(R Z4014 u72 72)⟩,⟨⟨(R u20 Z999 20),(R Z5626 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1940,Z6526,Z1940,Z1940⟩,Z3042,Z4388⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4810 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,Z5861,Z1310,Z1310⟩,⟨(R u44 Z2253 44),Z6840,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3385⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1485 93),(R Z6118 u83 83),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),Z7146,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3726⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5449 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1765,(R Z6406 u83 83),Z1765,Z1765⟩,⟨(R u49 Z2895 49),(R Z7568 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4130 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z5669,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,Z6578,Z1974,Z1974⟩,(R u44 Z3062 44),(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4842 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R Z5980 u83 83),Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z6959 u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z354,(R (R (R Z5218 u56 56) u79 79) u120 120),Z354,Z354⟩,⟨(R u29 Z1506 29),(R Z6182 u83 83),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2590 49),Z7242,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3811⟩,⟨⟨(R Z745 u16 16),(R (R Z5505 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u44 Z1827 44),(R Z6444 u83 83),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2973,Z7635,Z2973,Z2973⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1119,(R (R Z5763 u103 103) u112 112),Z1119,Z1119⟩,⟨Z2037,Z6656,Z2037,Z2037⟩,(R (R Z3103 u108 108) u128 128),Z4556⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4882 u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,Z6016,Z1383,Z1383⟩,⟨(R u45 Z2338 45),Z7014,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3542⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1568 29),Z6224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2678 u84 84) u114 114),(R Z7489 u83 83),(R (R Z2678 u84 84) u114 114),(R (R Z2678 u84 84) u114 114)⟩,Z3866⟩,⟨⟨(R (R Z932 u84 84) u114 114),Z5566,(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z1857,Z6484,Z1857,Z1857⟩,⟨Z3005,Z7835,Z3005,Z3005⟩,(R Z4340 u103 103)⟩,⟨⟨Z1148,(R Z5795 u103 103),Z1148,Z1148⟩,⟨(R u44 Z2138 44),(R Z6718 u83 83),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3209,(R (R Z4659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4731,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1207 20),Z5840,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2215,(R Z6810 u83 83),Z2215,Z2215⟩,Z3324⟩,⟨⟨Z249,(R (R Z5110 u78 78) u112 112),Z249,Z249⟩,⟨(R u76 Z1449 76),Z6070,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2491 49),(R Z7101 u83 83),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3647⟩,⟨⟨Z531,(R (R Z5305 u79 79) u112 112),Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6356,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2785 u114 114),Z7531,(R Z2785 u114 114),(R Z2785 u114 114)⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨(R u20 Z1003 20),(R (R Z5634 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1947,Z6538,Z1947,Z1947⟩,Z3047,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4817 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R (R Z5869 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6889,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3413⟩,⟨⟨Z308,(R (R Z5173 u78 78) u112 112),Z308,Z308⟩,⟨(R u93 Z1489 93),Z6126,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),Z7174,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3733⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5472,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1791,(R Z6414 u83 83),Z1791,Z1791⟩,⟨(R u113 Z2934 113),(R Z7575 u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4156 u78 78)⟩,⟨⟨Z1095,(R (R Z5689 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1984,Z6588,Z1984,Z1984⟩,(R u44 Z3068 44),(R Z4483 u103 103)⟩⟩,⟨⟨⟨Z87,(R Z4848 u72 72),Z87,Z87⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R Z6968 u83 83),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3465⟩,⟨⟨Z360,(R Z5225 u79 79),Z360,Z360⟩,⟨(R u29 Z1510 29),Z6190,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2604 113),(R Z7307 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5526,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1832 44),Z6456,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2979,Z7641,Z2979,Z2979⟩,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨Z1125,Z5772,Z1125,Z1125⟩,⟨(R Z2053 u56 56),Z6668,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1407 u83 83),Z6024,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2363 109),Z7045,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3575⟩,⟨⟨Z465,(R (R (R Z5281 u56 56) u79 79) u120 120),Z465,Z465⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6246,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2708 113),(R Z7493 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩,⟨⟨Z953,(R Z5572 u112 112),Z953,Z953⟩,⟨(R Z1866 u108 108),Z6496,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3023,(R Z4352 u112 112)⟩,⟨⟨Z1167,(R (R Z5803 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2152 44),Z6734,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3256,(R (R Z4677 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4778 u72 72) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R Z5847 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z2236 u108 108),Z6821,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3333⟩,⟨⟨Z262,(R (R (R Z5123 u56 56) u78 78) u120 120),Z262,Z262⟩,⟨(R u96 (R u76 Z1458 76) 96),Z6082,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u49 Z2505 49),Z7112,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R Z537 u12 12),(R (R (R Z5309 u56 56) u79 79) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨(R Z2810 u56 56),Z7537,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1007 20),(R Z5646 u112 112),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1957,Z6550,Z1957,Z1957⟩,Z3051,Z4410⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4823 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1332,Z5956,Z1332,Z1332⟩,⟨(R u45 Z2304 45),Z6903,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3428⟩,⟨⟨Z320,(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),Z320,Z320⟩,⟨(R u93 Z1493 93),Z6140,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7206,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3763⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5478,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1814 u103 103),(R Z6426 u83 83),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2953,(R Z7582 u83 83),Z2953,Z2953⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z1105,(R (R Z5702 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1999,Z6608,Z1999,Z1999⟩,(R u44 Z3072 44),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4869 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1366,Z5996,Z1366,Z1366⟩,⟨(R u109 Z2328 109),Z6984,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3505⟩,⟨⟨Z369,(R (R (R Z5231 u56 56) u79 79) u120 120),Z369,Z369⟩,⟨(R u93 Z1531 93),Z6200,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2628,Z7312,Z2628,Z2628⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1838 44),Z6464,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2991,Z7710,Z2991,Z2991⟩,(R Z4252 u79 79)⟩,⟨⟨Z1135,(R Z5780 u112 112),Z1135,Z1135⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6680,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,Z3158,(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1411 u83 83),Z6046,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2384 45),Z7083,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3595⟩,⟨⟨(R Z481 u12 12),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6256,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2734,Z7501,Z2734,Z2734⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u20 Z991 20),(R Z5579 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1870 u108 108),Z6504,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3030,Z4358⟩,⟨⟨Z1173,(R (R Z5812 u56 56) u120 120),Z1173,Z1173⟩,⟨(R Z2184 u108 108),Z6740,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3261 u128 128),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4799 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u108 108),Z6831,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3352⟩,⟨⟨Z292,(R Z5151 u78 78),Z292,Z292⟩,⟨(R u29 Z1474 29),Z6102,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),Z7124,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3689⟩,⟨⟨(R Z564 u79 79),(R (R Z5427 u56 56) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1759 u114 114),Z6382,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2835 u120 120),Z7544,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4043 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z5664 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z6560,Z1969,Z1969⟩,(R u64 Z3057 64),Z4418⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4833 u72 72) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1343,Z5964,Z1343,Z1343⟩,⟨(R u109 Z2315 109),(R Z6946 u83 83),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5188 u56 56) u78 78) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1497 93),Z6154,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2578 49),(R Z7215 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3793⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5499 u56 56) u112 112) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u44 Z1820 44),(R Z6434 u83 83),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2967,(R Z7591 u83 83),Z2967,Z2967⟩,(R Z4202 u79 79)⟩,⟨⟨Z1113,Z5754,Z1113,Z1113⟩,⟨Z2030,Z6616,Z2030,Z2030⟩,(R (R Z3099 u108 108) u128 128),Z4502⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4877 u72 72) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1374,Z6008,Z1374,Z1374⟩,⟨(R u45 Z2333 45),Z6989,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3531⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5243 u56 56) u79 79) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1564 29),Z6214,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2662,Z7332,Z2662,Z2662⟩,Z3855⟩,⟨⟨(R u20 Z894 20),(R Z5559 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1850,Z6476,Z1850,Z1850⟩,⟨(R Z2997 u114 114),Z7745,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4322⟩,⟨⟨Z1142,Z5786,Z1142,Z1142⟩,⟨(R u109 Z2116 109),Z6694,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3202,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z5068 u78 78) u79 79) u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1417,Z6056,Z1417,Z1417⟩,⟨(R u45 Z2397 45),Z7087,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3633⟩,⟨⟨(R u76 Z488 76),(R Z5292 u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6272,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2757 u56 56),Z7512,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z3996 u72 72)⟩,⟨⟨(R u20 Z995 20),Z5591,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1917 109),Z6516,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3034,Z4367⟩,⟨⟨Z1184,(R (R Z5823 u103 103) u112 112),Z1184,Z1184⟩,⟨(R Z2188 u108 108),(R Z6793 u83 83),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 Z3270 64),(R (R Z4711 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4718 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2198 44),(R Z6806 u83 83),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3319⟩,⟨⟨(R u65 Z226 65),(R (R Z5097 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1443,Z6064,Z1443,Z1443⟩,⟨(R u44 Z2446 44),(R Z7096 u83 83),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3642⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5299 u56 56) u79 79) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2781 u114 114) u120 120),Z7522,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u20 Z1000 20),(R (R Z5627 u103 103) u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,Z3043,(R Z4390 u103 103)⟩⟩,⟨⟨⟨Z35,(R Z4811 u72 72),Z35,Z35⟩,⟨Z1315,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1315,Z1315⟩,⟨(R u44 Z2254 44),Z6848,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3392⟩,⟨⟨(R Z298 u78 78),(R Z5162 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),(R Z6120 u83 83),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z7147,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3729⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5450 u56 56) u120 120),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1787,(R Z6408 u83 83),Z1787,Z1787⟩,⟨(R u113 Z2921 113),(R Z7570 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4134 u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z6580,Z1975,Z1975⟩,(R u64 Z3063 64),(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4843 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1354,Z5982,Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R Z6960 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3462⟩,⟨⟨Z356,(R Z5219 u79 79),Z356,Z356⟩,⟨(R u29 Z1507 29),(R Z6184 u83 83),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2591 49),Z7249,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3813⟩,⟨⟨(R Z746 u16 16),(R Z5516 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u44 Z1829 44),Z6450,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2975,Z7637,Z2975,Z2975⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1121,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1121,Z1121⟩,⟨Z2039,Z6660,Z2039,Z2039⟩,(R (R Z3104 u108 108) u128 128),Z4561⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4883 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1386,Z6018,Z1386,Z1386⟩,⟨(R u45 Z2339 45),Z7029,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3564⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1569 29),Z6238,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2680 u84 84) u114 114) u120 120),(R Z7490 u83 83),(R (R (R Z2680 u84 84) u114 114) u120 120),(R (R (R Z2680 u84 84) u114 114) u120 120)⟩,Z3868⟩,⟨⟨(R (R Z933 u84 84) u114 114),(R (R Z5568 u56 56) u120 120),(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z1860,Z6486,Z1860,Z1860⟩,⟨Z3006,Z7844,Z3006,Z3006⟩,Z4342⟩,⟨⟨Z1154,(R Z5797 u112 112),Z1154,Z1154⟩,⟨(R u44 Z2140 44),Z6719,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3211,(R (R Z4660 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1213 20),Z5841,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2229,(R Z6812 u83 83),Z2229,Z2229⟩,Z3325⟩,⟨⟨Z255,(R (R (R Z5111 u56 56) u78 78) u120 120),Z255,Z255⟩,⟨(R u96 (R u76 Z1451 76) 96),Z6072,(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u49 Z2492 49),(R Z7104 u83 83),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩,⟨⟨(R Z533 u12 12),(R (R Z5306 u79 79) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1712,Z6357,Z1712,Z1712⟩,⟨(R (R Z2786 u114 114) u120 120),Z7533,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u20 Z1004 20),(R (R Z5639 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1948,Z6540,Z1948,Z1948⟩,Z3048,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4818 u72 72) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1328,(R (R Z5870 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6893,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3417⟩,⟨⟨Z309,(R (R (R Z5174 u56 56) u78 78) u120 120),Z309,Z309⟩,⟨(R u93 Z1490 93),Z6130,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z7202 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩,⟨⟨(R u76 Z605 76),Z5474,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1799,(R Z6416 u83 83),Z1799,Z1799⟩,⟨Z2942,(R Z7576 u83 83),Z2942,Z2942⟩,(R (R Z4158 u78 78) u103 103)⟩,⟨⟨Z1096,(R (R Z5694 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1987,Z6592,Z1987,Z1987⟩,(R u64 (R u44 Z3069 44) 64),Z4490⟩⟩,⟨⟨⟨Z88,(R (R Z4860 u72 72) u103 103),Z88,Z88⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6971,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3467⟩,⟨⟨Z363,(R (R Z5227 u79 79) u103 103),Z363,Z363⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6192,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2612 113),Z7309,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5527 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1833 44),Z6458,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2984,Z7680,Z2984,Z2984⟩,(R Z4247 u79 79)⟩,⟨⟨Z1132,(R (R Z5775 u56 56) u120 120),Z1132,Z1132⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6674,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4891 u72 72),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1408 u83 83),Z6030,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7054,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3589⟩,⟨⟨Z466,(R Z5282 u79 79),Z466,Z466⟩,⟨(R u93 Z1590 93),Z6248,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2714 113),(R Z7495 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3880⟩,⟨⟨Z954,(R (R Z5573 u56 56) u120 120),Z954,Z954⟩,⟨Z1867,Z6498,Z1867,Z1867⟩,Z3026,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z1169,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1169,Z1169⟩,⟨Z2156,(R Z6735 u83 83),Z2156,Z2156⟩,(R Z3258 u128 128),(R (R Z4679 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2237 u108 108),Z6823,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3335⟩,⟨⟨Z263,(R (R Z5133 u78 78) u112 112),Z263,Z263⟩,⟨(R u29 Z1470 29),Z6084,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),Z7118,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩,⟨⟨(R u76 Z542 76),Z5422,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,⟨Z2828,Z7540,Z2828,Z2828⟩,(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1008 20),(R (R Z5647 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1962,Z6552,Z1962,Z1962⟩,Z3052,Z4414⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4825 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1335,Z5958,Z1335,Z1335⟩,⟨(R u45 Z2312 45),Z6905,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3430⟩,⟨⟨Z323,(R (R Z5184 u78 78) u112 112),Z323,Z323⟩,⟨(R u93 Z1494 93),Z6146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z7207,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1815,(R Z6428 u83 83),Z1815,Z1815⟩,⟨Z2959,(R Z7583 u83 83),Z2959,Z2959⟩,(R Z4194 u79 79)⟩,⟨⟨Z1107,(R (R Z5703 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2001,Z6610,Z2001,Z2001⟩,Z3080,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1368,Z5998,Z1368,Z1368⟩,⟨Z2329,Z6986,Z2329,Z2329⟩,Z3527⟩,⟨⟨Z372,(R Z5232 u79 79),Z372,Z372⟩,⟨(R u93 Z1533 93),Z6204,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u20 Z2644 20),Z7314,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5552,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z6470,Z1845,Z1845⟩,⟨(R Z2993 u114 114),Z7719,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4314⟩,⟨⟨Z1136,(R (R Z5783 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u45 Z2084 45),Z6682,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3169 64),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4899 u56 56) u72 72) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1412 u83 83),(R Z6050 u83 83),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2385 45),Z7084,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613⟩,⟨⟨(R Z482 u12 12),(R (R Z5289 u79 79) u103 103),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6263,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2754,Z7504,Z2754,Z2754⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u20 Z992 20),(R (R Z5581 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u45 Z1873 45),Z6510,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3031,Z4362⟩,⟨⟨Z1177,(R (R Z5813 u56 56) u120 120),Z1177,Z1177⟩,⟨(R Z2185 u108 108),Z6742,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3263,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4804 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1293 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2243 44),Z6833,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3355⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5153 u56 56) u78 78) u120 120),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1477 29),Z6113,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),Z7125,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3690⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5434,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1761 u114 114),Z6386,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7555,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u29 Z1056 29),Z5665,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1971,Z6564,Z1971,Z1971⟩,(R u64 (R u44 Z3058 44) 64),Z4419⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1344,Z5966,Z1344,Z1344⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1498 93),Z6156,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2579 49),(R Z7216 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3794⟩,⟨⟨(R Z693 u16 16),(R Z5501 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u44 Z1823 44),(R Z6436 u83 83),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2969,(R Z7606 u83 83),Z2969,Z2969⟩,(R Z4206 u79 79)⟩,⟨⟨Z1114,Z5755,Z1114,Z1114⟩,⟨Z2032,Z6620,Z2032,Z2032⟩,(R Z3100 u128 128),Z4506⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4878 u72 72) u103 103) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z6010,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z6990,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3533⟩,⟨⟨(R Z379 u16 16),(R Z5248 u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1565 29),Z6216,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2675 u114 114) u120 120),Z7341,(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩,Z3856⟩,⟨⟨Z926,(R Z5560 u103 103),Z926,Z926⟩,⟨Z1851,Z6478,Z1851,Z1851⟩,⟨(R Z2998 u114 114),Z7761,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4334⟩,⟨⟨Z1143,Z5787,Z1143,Z1143⟩,⟨(R u109 Z2121 109),Z6696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3206 u128 128),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1422 20),Z6057,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2398 45),Z7089,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3635⟩,⟨⟨(R u76 Z489 76),(R (R Z5293 u79 79) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6274,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2768,Z7513,Z2768,Z2768⟩,(R Z3998 u72 72)⟩,⟨⟨(R u20 Z996 20),(R Z5593 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,Z6518,Z1924,Z1924⟩,Z3035,Z4370⟩,⟨⟨(R Z1195 u83 83),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2189,Z6794,Z2189,Z2189⟩,(R u64 Z3276 64),(R (R Z4712 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4719 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2199 44),(R Z6807 u83 83),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3320⟩,⟨⟨Z244,(R (R (R Z5098 u56 56) u78 78) u120 120),Z244,Z244⟩,⟨(R u96 (R u76 Z1445 76) 96),Z6066,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z7097 u83 83),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3644⟩,⟨⟨Z512,(R Z5300 u79 79),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6350 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2782 u114 114) u120 120),Z7523,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1945,Z6534,Z1945,Z1945⟩,Z3044,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4814 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1321,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1321,Z1321⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6876,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3393⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z5167 u78 78) u103 103) u112 112),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1487 93),Z6122,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u113 Z2521 113) u114 114),Z7148,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3730⟩,⟨⟨(R u76 Z599 76),Z5464,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1788,(R Z6410 u83 83),Z1788,Z1788⟩,⟨(R u113 Z2928 113),(R Z7572 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4138 u78 78)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5682 u103 103) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,Z6582,Z1976,Z1976⟩,(R u64 (R u44 Z3064 44) 64),Z4462⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1355,Z5984,Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z6961 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩,⟨⟨Z357,(R Z5220 u79 79),Z357,Z357⟩,⟨(R u29 Z1508 29),Z6186,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2602 113),Z7269,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3814⟩,⟨⟨(R Z747 u16 16),(R (R Z5517 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1830,Z6452,Z1830,Z1830⟩,⟨Z2976,Z7638,Z2976,Z2976⟩,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨Z1122,Z5768,Z1122,Z1122⟩,⟨Z2045,Z6662,Z2045,Z2045⟩,(R u45 (R u29 Z3115 29) 45),Z4565⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1390,Z6020,Z1390,Z1390⟩,⟨(R u109 Z2360 109),Z7039,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩,⟨⟨Z455,(R Z5274 u79 79),Z455,Z455⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z6242 u83 83),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2681,(R Z7491 u83 83),Z2681,Z2681⟩,Z3874⟩,⟨⟨(R u20 Z941 20),Z5570,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1863,Z6488,Z1863,Z1863⟩,Z3009,Z4348⟩,⟨⟨Z1155,(R (R Z5798 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u44 Z2150 44),Z6720,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u64 Z3216 64),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4765 u72 72) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1229 96),Z5842,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2232,Z6818,Z2232,Z2232⟩,Z3326⟩,⟨⟨Z258,(R Z5120 u78 78),Z258,Z258⟩,⟨(R u96 Z1452 96),Z6078,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2498 49),Z7107,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3651⟩,⟨⟨(R Z534 u12 12),(R (R (R Z5307 u56 56) u79 79) u120 120),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1733,Z6358,Z1733,Z1733⟩,⟨Z2787,Z7535,Z2787,Z2787⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1950,Z6546,Z1950,Z1950⟩,Z3049,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4819 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1329,(R (R Z5871 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u45 Z2297 45),Z6895,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3422⟩,⟨⟨Z310,(R (R Z5178 u78 78) u112 112),Z310,Z310⟩,⟨(R u93 Z1491 93),Z6136,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),Z7204,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z5476 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1800,(R Z6418 u83 83),Z1800,Z1800⟩,⟨Z2946,(R Z7578 u83 83),Z2946,Z2946⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1098,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1098,Z1098⟩,⟨Z1996,Z6596,Z1996,Z1996⟩,(R u64 Z3070 64),Z4491⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1359,Z5992,Z1359,Z1359⟩,⟨(R u109 Z2325 109),Z6974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨Z365,(R Z5229 u79 79),Z365,Z365⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6196,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2613 113),Z7310,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5528 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1835 44),Z6460,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2985,Z7691,Z2985,Z2985⟩,(R Z4250 u79 79)⟩,⟨⟨Z1133,Z5776,Z1133,Z1133⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z6676,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4604 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),Z141,Z141⟩,⟨Z1409,Z6034,Z1409,Z1409⟩,⟨Z2382,Z7057,Z2382,Z2382⟩,Z3591⟩,⟨⟨Z476,(R (R Z5286 u79 79) u103 103),Z476,Z476⟩,⟨(R u93 Z1592 93),Z6250,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2720 113),(R Z7496 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩,⟨⟨Z962,(R (R (R Z5577 u56 56) u112 112) u120 120),Z962,Z962⟩,⟨(R Z1868 u108 108),Z6500,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3028,(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z1171,(R Z5808 u112 112),Z1171,Z1171⟩,⟨Z2170,Z6736,Z2170,Z2170⟩,(R Z3259 u128 128),(R (R Z4680 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4782 u72 72) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2238 u108 108),Z6826,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3337⟩,⟨⟨Z267,(R (R (R Z5134 u56 56) u78 78) u120 120),Z267,Z267⟩,⟨(R u29 Z1472 29),Z6092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),Z7120,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩,⟨⟨(R u76 Z547 76),(R Z5423 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1749,Z6368,Z1749,Z1749⟩,⟨Z2831,Z7542,Z2831,Z2831⟩,(R Z4038 u72 72)⟩,⟨⟨(R u20 Z1009 20),(R (R Z5648 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1963,Z6554,Z1963,Z1963⟩,Z3054,Z4415⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4830 u72 72) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z6918,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5185 u78 78) u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1495 93),Z6148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2575,Z7209,Z2575,Z2575⟩,Z3769⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5490 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,(R Z6430 u83 83),Z1818,Z1818⟩,⟨Z2962,(R Z7585 u83 83),Z2962,Z2962⟩,(R Z4196 u79 79)⟩,⟨⟨Z1108,(R (R Z5704 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2002,Z6612,Z2002,Z2002⟩,Z3087,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4873 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1369,Z6000,Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z6987,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩,⟨⟨(R Z374 u16 16),(R Z5240 u79 79),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1535 93),Z6210,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u20 Z2648 20),Z7318,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5554 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z6472,Z1847,Z1847⟩,⟨(R Z2994 u114 114),Z7725,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4316⟩,⟨⟨Z1137,(R (R Z5784 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u109 Z2110 109),Z6690,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3183,(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1413,(R Z6052 u83 83),Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z7085,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩,⟨⟨(R Z483 u12 12),(R (R Z5290 u79 79) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6264,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2755 u56 56),Z7506,(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u20 Z993 20),(R (R Z5582 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u109 Z1905 109),Z6512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3032,Z4363⟩,⟨⟨Z1178,Z5814,Z1178,Z1178⟩,⟨(R Z2186 u108 108),Z6744,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3265 64),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4805 u72 72) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1304,(R (R Z5858 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2247 44),Z6836,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3357⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5158 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1483 29),Z6114,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2516 113),Z7129,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩,⟨⟨(R u76 Z593 76),(R Z5438 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1762 u114 114),(R Z6402 u83 83),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7559,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4047 u72 72)⟩,⟨⟨(R u29 Z1057 29),Z5666,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1972,Z6570,Z1972,Z1972⟩,(R u44 Z3060 44),Z4448⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z6948,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z5213 u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1499 93),Z6172,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2587 49),(R Z7221 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3795⟩,⟨⟨(R Z694 u16 16),(R (R Z5503 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1825,(R Z6438 u83 83),Z1825,Z1825⟩,⟨Z2970,(R Z7625 u83 83),Z2970,Z2970⟩,(R Z4207 u79 79)⟩,⟨⟨Z1116,(R (R Z5757 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2034,Z6624,Z2034,Z2034⟩,(R (R Z3101 u108 108) u128 128),Z4510⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1381,Z6012,Z1381,Z1381⟩,⟨(R u45 Z2336 45),Z7010,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩,⟨⟨(R u1 Z408 1),(R Z5252 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1566 29),Z6218,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2676 u84 84) u114 114) u120 120),Z7345,(R (R (R Z2676 u84 84) u114 114) u120 120),(R (R (R Z2676 u84 84) u114 114) u120 120)⟩,Z3857⟩,⟨⟨(R Z930 u84 84),(R (R Z5561 u103 103) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1854,Z6480,Z1854,Z1854⟩,⟨Z2999,Z7789,Z2999,Z2999⟩,Z4336⟩,⟨⟨Z1145,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1145,Z1145⟩,⟨(R u109 Z2122 109),Z6704,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3207 u128 128),Z4650⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5071 u78 78) u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1428 20),Z6058,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2420 109),Z7091,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3637⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6276,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2769,Z7514,Z2769,Z2769⟩,(R Z4002 u72 72)⟩,⟨⟨(R u20 Z997 20),(R (R Z5594 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1936,Z6520,Z1936,Z1936⟩,Z3037,Z4374⟩,⟨⟨(R Z1196 u83 83),(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u44 Z2192 44),Z6795,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R (R Z4714 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22360 ok22360)
