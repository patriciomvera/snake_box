import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s20627 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7896071241543333707806) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 101166881374256) (lf 792728653582860428) (lf 792728653582860428)) (lf 118761685827734) (lf 3252619)) (node (node (lf 900799099506311300) (lf 819750794793762862) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416606373) (lf 828753599491670054) (lf 12416606373) (lf 12416606373)) (lf 16577798375) (lf 1144008871808360492)) (node (node (lf 10268876933) (lf 139650862661696) (lf 10268876933) (lf 10268876933)) (lf 12953575607) (lf 69826975031351) (lf 7895891089861657165840)) (node (node (lf 12751986838) (lf 7674737322161552801800) (lf 12751986838) (lf 12751986838)) (lf 57729259970569) (lf 3473695) (lf 7084333434206809341976))) (node (node (node (lf 1335443) (lf 8855401012569777553438) (lf 1335443) (lf 1335443)) (node (lf 105015105872015) (lf 135252279214136) (lf 105015105872015) (lf 105015105872015)) (lf 14564384921) (lf 79169938022416)) (node (node (lf 774698310208405636) (lf 11677564974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957927) (lf 972874285125926960) (lf 101717107957927) (lf 101717107957927)) (lf 1974507) (lf 107214598307894)) (node (node (lf 100615985504407) (lf 17046683724) (lf 100615985504407) (lf 100615985504407)) (lf 11806492703664705601584) (lf 16510681304) (lf 8855211853688846254096)) (node (node (lf 1368103) (lf 130851279847436) (lf 1368103) (lf 1368103)) (lf 128107132035209) (lf 3506491) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 7896026213243641315372) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 130855843250256) (lf 62126769446959) (lf 62126769446959)) (lf 1585337444088922200) (lf 10201096216)) (node (node (lf 96217938911371) (lf 7896071254737473241142) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515703) (lf 972891877311971408) (lf 1515703) (lf 1515703)) (lf 140203773485231) (lf 963880284506996808)) (node (node (lf 48929945346069) (lf 1048699) (lf 48929945346069) (lf 48929945346069)) (lf 6778626117) (lf 17114710206) (lf 105562780467216)) (node (node (lf 7046897703) (lf 96766553096206) (lf 7046897703) (lf 7046897703)) (lf 1712209) (lf 3375437) (lf 139648178307096))) (node (node (node (lf 10134610055) (lf 11543347244) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849681) (lf 747687706687225892) (lf 132503030849681) (lf 132503030849681)) (lf 8929278100447367282850) (lf 13087522846)) (node (node (lf 97316511015049) (lf 1080963973644025910) (lf 97316511015049) (lf 97316511015049)) (lf 1466539) (lf 16175194321) (lf 17046683715)) (node (node (lf 828746454143238280) (lf 6789140484234552836104) (lf 828746454143238280) (lf 828746454143238280)) (lf 1646665) (lf 3326217) (lf 6715326495137909162008)) (node (node (lf 11745452171) (lf 96767089967126) (lf 11745452171) (lf 11745452171)) (lf 7852466245) (lf 3440987) (lf 7379481342685233922078)))) (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 118759067680816) (lf 61026049777679) (lf 61026049777679)) (lf 1777753) (lf 3416479)) (node (node (lf 1138699) (lf 9371765740242601426990) (lf 1138699) (lf 1138699)) (node (lf 101167016476820) (lf 7969930279830390702118) (lf 101167016476820) (lf 101167016476820)) (lf 16040911047) (lf 11677319203)) (node (node (lf 30238650343447) (lf 1080969471202164800) (lf 30238650343447) (lf 30238650343447)) (lf 12819292335) (lf 17114783975) (lf 6420178585559972954128)) (node (node (lf 352291) (lf 972852294893371400) (lf 352291) (lf 352291)) (lf 110514274869385) (lf 3260709) (lf 7895990173451506008088))) (node (node (node (lf 1409359877) (lf 9372026940224896368670) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 118760409858116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 680011) (lf 1080943082922860560)) (node (node (lf 94567463469188) (lf 117659421818926) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642742935) (lf 7674737355146901635140) (lf 105015642742935) (lf 105015642742935)) (lf 1974445) (lf 900827140743299136)) (node (node (lf 100615985488019) (lf 131948912312396) (lf 100615985488019) (lf 100615985488019)) (lf 106115624272048) (lf 15571026104) (lf 783705505100316688)) (node (node (lf 1035927981531652258) (lf 747674512547692556) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8560226109437932765320) (lf 3408193) (lf 9371810764144247308312))) (node (node (node (lf 1006706695) (lf 7379562415175108132908) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605713) (lf 135254426697816) (lf 35737416605713) (lf 35737416605713)) (lf 942183) (lf 107212585041944)) (node (node (lf 783713206245908618) (lf 9371846809433940754486) (lf 783713206245908618) (lf 783713206245908618)) (lf 1581241) (lf 1080995317913796782) (lf 117653516156995)) (node (node (lf 31337759285257) (lf 76974940848136) (lf 31337759285257) (lf 31337759285257)) (lf 109964384813188) (lf 70927023611969) (lf 109960827043856)) (node (node (lf 7046832165) (lf 9530507278) (lf 7046832165) (lf 7046832165)) (lf 53331750395921) (lf 3539277) (lf 9372026936926361485336))) (node (node (node (lf 13355901063) (lf 1144008871808434220) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607889) (lf 882795695508586532) (lf 132504104607889) (lf 132504104607889)) (lf 7852564517) (lf 1080971123556745246)) (node (node (lf 936828446616682632) (lf 109964048269376) (lf 936828446616682632) (lf 936828446616682632)) (lf 499757) (lf 16175145137) (lf 1080981571400237142)) (node (node (lf 972878684850667656) (lf 7231871349203642138632) (lf 972878684850667656) (lf 972878684850667656)) (lf 40136939708425) (lf 3277079) (lf 7895918115857467949080)) (node (node (lf 11068262641749675245580) (lf 135249997512726) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1531272257321074708) (lf 3408225) (lf 783713203023888414)))) (node (node (node (node (lf 1597573) (lf 963857187447865374) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 135251742343216) (lf 97318524510375) (lf 97318524510375)) (lf 53332287348809) (lf 3506559)) (node (node (lf 3020038157) (lf 7896071250339426730030) (lf 3020038157) (lf 3020038157)) (node (lf 12349374612) (lf 91268055990310) (lf 12349374612) (lf 12349374612)) (lf 15503777959) (lf 107214061436974)) (node (node (lf 47830836371475) (lf 963880277192048712) (lf 47830836371475) (lf 47830836371475)) (lf 17114325167) (lf 16577781943) (lf 8855148803294062952464)) (node (node (lf 1400995) (lf 82472767504396) (lf 1400995) (lf 1400995)) (lf 128106595147913) (lf 3506477) (lf 7379517368183718068248))) (node (node (node (lf 4630618117) (lf 95669054717996) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 13154385988) (lf 1450033) (lf 1450033)) (lf 6510338079) (lf 774702703288090648)) (node (node (lf 25840603766799) (lf 8855401021365870575662) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 936856483223175236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69826572574827) (lf 963875879145463872)) (node (node (lf 7895918115861830975622) (lf 131955757547606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953518256) (lf 115457138711704186634747998) (lf 9371729694952907980816)) (node (node (lf 3288653861) (lf 8560226075896518934540) (lf 3288653861) (lf 3288653861)) (lf 44535388921869) (lf 3547567) (lf 10201169944))) (node (node (node (lf 1543626759) (lf 864785692898099244) (lf 1543626759) (lf 1543626759)) (node (lf 7583834161) (lf 135255903092846) (lf 7583834161) (lf 7583834161)) (lf 1990885) (lf 1144021517937393688)) (node (node (lf 26939175854093) (lf 1080963973643862070) (lf 26939175854093) (lf 26939175854093)) (lf 499755) (lf 1974385) (lf 139646433067075)) (node (node (lf 10330573028832560988180) (lf 107761266884616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1630279) (lf 3293443) (lf 1080943082922934288)) (node (node (lf 3825606665) (lf 118757188632596) (lf 3825606665) (lf 3825606665)) (lf 62128917192721) (lf 3424597) (lf 7379472335485979164702))) (node (node (node (lf 1677860873) (lf 139649520484396) (lf 1677860873) (lf 1677860873)) (node (lf 1080969475564880016) (lf 1044925282094219300) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15638241445) (lf 878307491996762156)) (node (node (lf 1543675923) (lf 12885524544) (lf 1543675923) (lf 1543675923)) (lf 4362592287) (lf 1990771) (lf 131954482479200)) (node (node (lf 19059408908) (lf 747672313524437000) (lf 19059408908) (lf 19059408908)) (lf 57730333745223) (lf 3391773) (lf 6715389545532692463640)) (node (node (lf 97318390292645) (lf 101166076067876) (lf 97318390292645) (lf 97318390292645)) (lf 65426915254295) (lf 3514795) (lf 819741998700740638)))) (node (node (node (node (lf 1597575) (lf 10603986974) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 114361557975096) (lf 131403519221927) (lf 131403519221927)) (lf 5973286937) (lf 878296495001272336)) (node (node (lf 5167489029) (lf 900815588086579246) (lf 5167489029) (lf 5167489029)) (node (lf 65424633258007) (lf 891809491833110576) (lf 65424633258007) (lf 65424633258007)) (lf 16175145161) (lf 878307492667850806)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 70922862534705) (lf 16577798361) (lf 7084324422609508073488)) (node (node (lf 11611185285) (lf 101164465455116) (lf 11611185285) (lf 11611185285)) (lf 119310502109321) (lf 3359031) (lf 819738701508034584))) (node (node (node (lf 11074084997) (lf 9371729710346070769708) (lf 11074084997) (lf 11074084997)) (node (lf 4362477615) (lf 135253218738246) (lf 4362477615) (lf 4362477615)) (lf 70925010329681) (lf 878307490654584856)) (node (node (lf 87420906365067) (lf 9372026949020989390894) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655833) (lf 8560226107782356140102) (lf 3825655833) (lf 3825655833)) (lf 132507192090799) (lf 1144019866924638272)) (node (node (lf 7896026205551422750854) (lf 139654083887216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 680003) (lf 115457101795695841518534718) (lf 100065222246416)) (node (node (lf 3825606695) (lf 936825696897597452) (lf 3825606695) (lf 3825606695)) (lf 12248998395249496195084) (lf 3211591) (lf 1143997876692156440))) (node (node (node (lf 9597689991) (lf 109962706092076) (lf 9597689991) (lf 9597689991)) (node (lf 97318524526737) (lf 16509829238) (lf 97318524526737) (lf 97318524526737)) (lf 1990887) (lf 864777994370547742)) (node (node (lf 44531361882121) (lf 131953610063926) (lf 44531361882121) (lf 44531361882121)) (lf 417835) (lf 70926084153425) (lf 786499)) (node (node (lf 119307280507017) (lf 127552476479496) (lf 119307280507017) (lf 119307280507017)) (lf 98531217821732469624815622) (lf 3547567) (lf 131951059927056)) (node (node (lf 3154485291) (lf 6494001592850987663380) (lf 3154485291) (lf 3154485291)) (lf 14027391120) (lf 3490135) (lf 8855211861385427648542))) (node (node (node (lf 84122371432583) (lf 1080958476085887020) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466515) (lf 7231952430489609371686) (lf 1466515) (lf 1466515)) (lf 7047274567) (lf 13087637548)) (node (node (lf 172051) (lf 1144019866924712000) (lf 172051) (lf 172051)) (lf 8523341879) (lf 204517015437412) (lf 7084234350616960499728)) (node (node (lf 1288081174635470862) (lf 7674674271766769500168) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 57729796874309) (lf 3522845) (lf 7895981166252251250712)) (node (node (lf 97318390243469) (lf 96768163708966) (lf 97318390243469) (lf 97318390243469)) (lf 119311441649815) (lf 3285391) (lf 8855256897381701435422))))) (node (node (node (node (node (lf 548871) (lf 864777996316704798) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 107763951239216) (lf 1433647) (lf 1433647)) (lf 135254427492502) (lf 3449251)) (node (node (lf 900803497552822404) (lf 7896026214343152943150) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416606357) (lf 7969876236634862157862) (lf 12416606357) (lf 12416606357)) (lf 15638257863) (lf 878301994572759086)) (node (node (lf 83572884127876) (lf 963875879816708160) (lf 83572884127876) (lf 83572884127876)) (lf 12953575599) (lf 17114783987) (lf 8855121781696298680336)) (node (node (lf 12751986830) (lf 891787501600555016) (lf 12751986830) (lf 12751986830)) (lf 48933703852041) (lf 3490079) (lf 7379481339386699038744))) (node (node (node (lf 1597587) (lf 9371909846634584522782) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 12349079608) (lf 131404458746023) (lf 131404458746023)) (lf 14564270233) (lf 13087408144)) (node (node (lf 79174300680324) (lf 963865983540887598) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015777091751) (lf 7969876246530466807864) (lf 105015777091751) (lf 105015777091751)) (lf 1925293) (lf 1080963973643681827)) (node (node (lf 118208171548823) (lf 117654187327564) (lf 118208171548823) (lf 118208171548823)) (lf 11806492703664705568816) (lf 16510681272) (lf 9371720687753653223440)) (node (node (lf 3691372583) (lf 135249326424076) (lf 3691372583) (lf 3691372583)) (lf 128107668906121) (lf 3522875) (lf 7896071238244798824472))) (node (node (node (lf 11074183301) (lf 819749696624312364) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688721) (lf 135253889826896) (lf 62125695688721) (lf 62125695688721)) (lf 1585337444088922192) (lf 13087473688)) (node (node (lf 96217938911367) (lf 864791190456238134) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 1071971069114302544) (lf 12953526455) (lf 12953526455)) (lf 140203773452463) (lf 1144024269602144328)) (node (node (lf 31337759301641) (lf 107760730464324) (lf 31337759301641) (lf 31337759301641)) (lf 5167947781) (lf 140204243271870) (lf 8855301925681393827856)) (node (node (lf 7046750217) (lf 114358739402766) (lf 7046750217) (lf 7046750217)) (lf 53331750395977) (lf 3391821) (lf 8855401009271242670104))) (node (node (node (lf 11208351879) (lf 963864884029259820) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766673) (lf 8560118002699601379364) (lf 106114751766673) (lf 106114751766673)) (lf 7852597349) (lf 963857187447791646)) (node (node (lf 114910844559503) (lf 1144014369366736950) (lf 114910844559503) (lf 114910844559503)) (lf 12752142506) (lf 132507192074449) (lf 17047249022)) (node (node (lf 972861642219094152) (lf 8560027915313891016712) (lf 972861642219094152) (lf 972861642219094152)) (lf 44535120453701) (lf 3244303) (lf 7084261376612771282968)) (node (node (lf 8633859947400709554314) (lf 101165136543766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973254165) (lf 3539291) (lf 783713201681711134)))) (node (node (node (node (lf 1138821) (lf 8855337962174994251806) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 127555160834096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510288983) (lf 3359103)) (node (node (lf 1006739467) (lf 7379562416274619760686) (lf 1006739467) (lf 1006739467)) (node (lf 12349489316) (lf 972868787567788070) (lf 12349489316) (lf 12349489316)) (lf 16040911015) (lf 13087653934)) (node (node (lf 47830836387863) (lf 1144019866924875840) (lf 47830836387863) (lf 47830836387863)) (lf 12819292319) (lf 17114783959) (lf 6715326490739862650896)) (node (node (lf 417827) (lf 1044909888931430408) (lf 417827) (lf 417827)) (lf 128107132035271) (lf 3375405) (lf 8855220865286147522584))) (node (node (node (lf 2483101701) (lf 6715398563727063498796) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651726) (lf 127556503011396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1558312547588390986) (lf 1080971122617221136)) (node (node (lf 94567664820356) (lf 11677728814) (lf 94567664820356) (lf 94567664820356)) (node (lf 7010591510958326464662) (lf 891820486949388356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876141) (lf 107215269232704)) (node (node (lf 100615985488007) (lf 139646433230924) (lf 100615985488007) (lf 100615985488007)) (lf 106115624272048) (lf 1040507) (lf 95667175669776)) (node (node (lf 1035923583015338118) (lf 7674638245168773726220) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8560262138234951729288) (lf 3440961) (lf 109961363914776))) (node (node (node (lf 1543577607) (lf 864785691555921964) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446957) (lf 14496563288) (lf 62126769446957) (lf 62126769446957)) (lf 106994141370981130044981282) (lf 1080947480969371672)) (node (node (lf 783713206245908614) (lf 12214435894) (lf 783713206245908614) (lf 783713206245908614)) (lf 1515673) (lf 1144046262788374702) (lf 13087014988)) (node (node (lf 48929945329673) (lf 90169080578056) (lf 48929945329673) (lf 48929945329673)) (lf 1026930679425286276) (lf 70926084087873) (lf 8855337954478412857360)) (node (node (lf 3825508361) (lf 82473304375316) (lf 3825508361) (lf 3825508361)) (lf 62127843418129) (lf 3178833) (lf 6420241643651337650206))) (node (node (node (lf 13356032135) (lf 117659287601196) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880044) (lf 7969885242734605287460) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6778560549) (lf 1144001175226966046)) (node (node (lf 7674638247921714299016) (lf 7896107289032050409536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1564735) (lf 16174948529) (lf 1144031961552699459)) (node (node (lf 972878684850651272) (lf 7674593206973476683784) (lf 972878684850651272) (lf 972878684850651272)) (lf 48933703852103) (lf 3408153) (lf 8855148807692109463576)) (node (node (lf 11068316686594672508940) (lf 10067378198) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1761367) (lf 3440993) (lf 8855220868584682405918)))) (node (node (node (node (lf 1138823) (lf 1080950779504328734) (lf 1138823) (lf 1138823)) (node (lf 97318524510351) (lf 11812208688) (lf 97318524510351) (lf 97318524510351)) (lf 53332287348761) (lf 3539327)) (node (node (lf 5167521805) (lf 864786792409727022) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 1107976776389148710) (lf 31339772698647) (lf 31339772698647)) (lf 13282160193960349040712) (lf 1080971124630487086)) (node (node (lf 47830836371463) (lf 1080973869248512072) (lf 47830836371463) (lf 47830836371463)) (lf 17114325151) (lf 16577650871) (lf 9371657637358869921808)) (node (node (lf 1466531) (lf 90169349013516) (lf 1466531) (lf 1466531)) (lf 128107132035269) (lf 3522861) (lf 819738700165857304))) (node (node (node (lf 4630814725) (lf 7895990184446622285868) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 114362497499206) (lf 35737416622125) (lf 35737416622125)) (lf 8523604055) (lf 878296495538143256)) (node (node (lf 25840603750411) (lf 9371909855430677545006) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515577) (lf 8560262135479863541828) (lf 1515577) (lf 1515577)) (lf 69826572574767) (lf 963877535526600768)) (node (node (lf 7896026205551489900690) (lf 139652339056726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 565315) (lf 115457138711704186634747966) (lf 7084369458605781860368)) (node (node (lf 3825524773) (lf 8781587004781436207116) (lf 3825524773) (lf 3825524773)) (lf 42336231399437) (lf 3178821) (lf 963853888912982040))) (node (node (node (lf 4764852231) (lf 8855301941074556616748) (lf 4764852231) (lf 4764852231)) (node (lf 7583703057) (lf 15972958318) (lf 7583703057) (lf 7583703057)) (lf 1876163) (lf 878297595452440606)) (node (node (lf 44531361898509) (lf 1144014369366573110) (lf 44531361898509) (lf 44531361898509)) (lf 1007677) (lf 70926084202601) (lf 139651063988300)) (node (node (lf 10330573028832560971784) (lf 108860778528776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12027736550504451858498) (lf 3449251) (lf 1143993478645645328)) (node (node (lf 7046897713) (lf 9933062164) (lf 7046897713) (lf 7046897713)) (lf 12396716465226405969936) (lf 3359063) (lf 94568603549726))) (node (node (node (lf 4899086345) (lf 963864884700430380) (lf 4899086345) (lf 4899086345)) (node (lf 1080969475564863632) (lf 6789194543922755797030) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1876165) (lf 900827139401121836)) (node (node (lf 10134659219) (lf 963875879145537600) (lf 10134659219) (lf 10134659219)) (lf 8523358271) (lf 7986913395) (lf 1144046255204073539)) (node (node (lf 156134677839884) (lf 792708309798223880) (lf 156134677839884) (lf 156134677839884)) (lf 48933166964745) (lf 3440925) (lf 7084324427007554584600)) (node (node (lf 11879686315) (lf 114360215797796) (lf 11879686315) (lf 11879686315)) (lf 103367511432038939215151174) (lf 3539297) (lf 100066161770526)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 118759604551736) (lf 105015240155279) (lf 105015240155279)) (lf 53332287234073) (lf 864770297789153296)) (node (node (lf 5167751181) (lf 109962840309806) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 7969930285327948841008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1080992019110461640) (lf 900827140072210486)) (node (node (lf 100615582834835) (lf 14362001484) (lf 100615582834835) (lf 100615582834835)) (lf 11806208975238779568176) (lf 16577798329) (lf 7379472327789397770256)) (node (node (lf 15369347237) (lf 114358605185036) (lf 15369347237) (lf 15369347237)) (lf 128106595131529) (lf 3424567) (lf 8855256894083166552088))) (node (node (node (lf 13221568645) (lf 7084369473998944649260) (lf 13221568645) (lf 13221568645)) (node (lf 3288719377) (lf 13288603718) (lf 3288719377) (lf 3288719377)) (lf 70925010280529) (lf 900827138058944536)) (node (node (lf 96216999387275) (lf 7379562420672666271798) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362543129) (lf 936857582734803014) (lf 4362543129) (lf 4362543129)) (lf 140203907735783) (lf 109964249628744)) (node (node (lf 1253401) (lf 1080981565830070358) (lf 1253401) (lf 1253401)) (lf 1614019) (lf 17114775790) (lf 8855256889685120040976)) (node (node (lf 3288653833) (lf 972854493111320588) (lf 3288653833) (lf 3288653833)) (lf 1495239061920104460) (lf 3227975) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 7896107278036934131756) (lf 10134560903) (lf 10134560903)) (node (lf 132503030849709) (lf 6789149506826970382372) (lf 132503030849709) (lf 132503030849709)) (lf 1892547) (lf 878307491057238046)) (node (node (lf 44533509398541) (lf 139650191573046) (lf 44533509398541) (lf 44533509398541)) (lf 11585104751533025017898) (lf 62129454063665) (lf 1597536)) (node (node (lf 101715094446217) (lf 135249057988616) (lf 101715094446217) (lf 101715094446217)) (lf 1035937878814244998) (lf 3178761) (lf 139647641436176)) (node (node (lf 11745468587) (lf 8781397857995132813332) (lf 11745468587) (lf 11745468587)) (lf 16107839632) (lf 3539287) (lf 9371720695450234617886))) (node (node (node (lf 84122371432581) (lf 1144008871808598060) (lf 84122371432581) (lf 84122371432581)) (node (lf 1990835) (lf 7674674288259443916838) (lf 1990835) (lf 1990835)) (lf 7449927751) (lf 963864884029186092)) (node (node (lf 204821) (lf 117660629778496) (lf 204821) (lf 204821)) (lf 4228243487) (lf 2023543) (lf 7379382255796850196496)) (node (node (lf 105014031999119) (lf 8560117987306438590472) (lf 105014031999119) (lf 105014031999119)) (lf 44535120437257) (lf 3359007) (lf 8855211858086892765208)) (node (node (lf 11879686309) (lf 101166210285606) (lf 11879686309) (lf 11879686309)) (lf 135804250415255) (lf 3375473) (lf 9371765731446508404766))))) (node (node (node (node (node (lf 548883) (lf 8855301933377975222302) (lf 548883) (lf 548883)) (node (lf 61026184060971) (lf 108863462883376) (lf 61026184060971) (lf 61026184060971)) (lf 1108004270018969750) (lf 3187075)) (node (node (lf 900803498022609030) (lf 819750796135940142) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12013838485) (lf 882796795020214310) (lf 12013838485) (lf 12013838485)) (lf 15638257831) (lf 900827139535339566)) (node (node (lf 1237015) (lf 8855401031261475225664) (lf 1237015) (lf 1237015)) (lf 12953575583) (lf 16577880279) (lf 9371630615761105649680)) (node (node (lf 104464276177038) (lf 8560226073697495678984) (lf 104464276177038) (lf 104464276177038)) (lf 119310502125765) (lf 3522847) (lf 783709903146827800))) (node (node (node (lf 7158066364012550996100) (lf 1080950779504492574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 108864805060676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 119311374549144) (lf 963877532305375248)) (node (node (lf 774698310208405636) (lf 1080959575597350958) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107859607) (lf 9076680890955053170744) (lf 101717107859607) (lf 101717107859607)) (lf 1974501) (lf 1080963973643788342)) (node (node (lf 100615582834823) (lf 1080981565829988428) (lf 100615582834823) (lf 100615582834823)) (lf 11806492703664571351088) (lf 16510550200) (lf 6715398548333900709904)) (node (node (lf 100617059360903) (lf 9396289548) (lf 100617059360903) (lf 100617059360903)) (lf 8560262142083443769540) (lf 3350935) (lf 864774697781821464))) (node (node (node (lf 13221666949) (lf 8855256905078282829868) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 13959692368) (lf 4362477613) (lf 4362477613)) (lf 1585337444088873040) (lf 963853888912908312)) (node (node (lf 711647915559436422) (lf 8855301946572114755638) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416639129) (lf 1071975467160813656) (lf 12416639129) (lf 12416639129)) (lf 1144046262788374758) (lf 622659)) (node (node (lf 48929945346057) (lf 108860242092102) (lf 48929945346057) (lf 48929945346057)) (lf 97926681079912863791333380) (lf 70927023743073) (lf 9371810759746200797200)) (node (node (lf 3825606693) (lf 118756785979406) (lf 3825606693) (lf 3825606693)) (lf 44535388905489) (lf 3440973) (lf 9371909843336049639448))) (node (node (node (lf 13355835527) (lf 94564443062316) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 7305793448880598712356) (lf 132504104607917) (lf 132504104607917)) (lf 7047258149) (lf 963877533244899358)) (node (node (lf 97316510998665) (lf 9372026953419035902006) (lf 97316510998665) (lf 97316510998665)) (lf 4362575917) (lf 132507192074417) (lf 117660831187030)) (node (node (lf 972878684850667668) (lf 738665114269679624) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933166964805) (lf 3408145) (lf 711652309108768792)) (node (node (lf 1417261) (lf 108861718052886) (lf 1417261) (lf 1417261)) (lf 7852466197) (lf 3318163) (lf 95668115193886)))) (node (node (node (node (lf 1204357) (lf 9371846796239801221150) (lf 1204357) (lf 1204357)) (node (lf 91277957880799342247591950) (lf 130853695766576) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 5973401673) (lf 3383707)) (node (node (lf 1155085) (lf 864786791067549742) (lf 1155085) (lf 1155085)) (node (lf 12349489300) (lf 8781695105466144456742) (lf 12349489300) (lf 12349489300)) (lf 16577781959) (lf 963865983540641827)) (node (node (lf 47832447000599) (lf 9372026958916594040896) (lf 47832447000599) (lf 47832447000599)) (lf 17114325175) (lf 17114783927) (lf 7084261372214724771856)) (node (node (lf 1351843) (lf 78074720927756) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 3391789) (lf 9371729699350954491928))) (node (node (node (lf 4630585349) (lf 7084333445201925619756) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959783715618958) (lf 13154287684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510338135) (lf 1144021517400522768)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 7969930296323065118788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131957100675244) (lf 12885450816)) (node (node (lf 118209782210711) (lf 1144046255204073548) (lf 118209782210711) (lf 118209782210711)) (lf 12953567416) (lf 2089087) (lf 7895990169053459496976)) (node (node (lf 1035927981061849222) (lf 7674674273965792755724) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8560262142083443769480) (lf 3506497) (lf 8855337958876459368472))) (node (node (node (lf 2617319431) (lf 105564659515436) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 135255500439656) (lf 62125695672337) (lf 62125695672337)) (lf 1892581) (lf 1080971123154092056)) (node (node (lf 1187857) (lf 963870381587398710) (lf 1187857) (lf 1187857)) (lf 12953526425) (lf 1144046262788341934) (lf 131948912148547)) (node (node (lf 48932092846101) (lf 96766150443016) (lf 48932092846101) (lf 48932092846101)) (lf 1026930679425286276) (lf 3227907) (lf 9371846788543219826704)) (node (node (lf 7046897701) (lf 101165002326036) (lf 7046897701) (lf 7046897701)) (lf 62128917192777) (lf 3211601) (lf 6715389548831227346974))) (node (node (node (lf 7305658333200028598407) (lf 11543511084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080961229026328720) (lf 891802894763343908) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1908965) (lf 1144021518340046878)) (node (node (lf 936845489248256140) (lf 900825485033406528) (lf 936845489248256140) (lf 936845489248256140)) (lf 4362592311) (lf 132506789224625) (lf 1144031966183538774)) (node (node (lf 19059081228) (lf 8560036922513145774088) (lf 19059081228) (lf 19059081228)) (lf 57729796874311) (lf 3424537) (lf 9371657641756916432920)) (node (node (lf 11068316684945203691532) (lf 792716006379618326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426915254343) (lf 3473761) (lf 9371729702649489375262)))) (node (node (node (node (lf 1204359) (lf 1144001175227039774) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 107764488110136) (lf 105015240155303) (lf 105015240155303)) (lf 6510288969) (lf 684626312694005776)) (node (node (lf 42334217707533) (lf 8855301942174068244526) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508503) (lf 7969876242132420296752) (lf 65424767508503) (lf 65424767508503)) (lf 16175145191) (lf 1144021519413788718)) (node (node (lf 47832447049751) (lf 1144024264971223112) (lf 47832447049751) (lf 47832447049751)) (lf 9371810785588483047582) (lf 140204310192311) (lf 6420241635954756255760)) (node (node (lf 1351717) (lf 91268860657676) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 3359023) (lf 100065759117336))) (node (node (node (lf 9463472261) (lf 783720899605282860) (lf 9463472261) (lf 9463472261)) (node (lf 26941189365777) (lf 118760544075846) (lf 26941189365777) (lf 26941189365777)) (lf 6376054815) (lf 878301993096364056)) (node (node (lf 25840603750407) (lf 1080959575597514798) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362543159) (lf 972885280242204740) (lf 4362543159) (lf 4362543159)) (lf 69826438324271) (lf 107215269396544)) (node (node (lf 7896026202252887867526) (lf 16107044960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 581699) (lf 115457138711704186634616894) (lf 7379517363785671557136)) (node (node (lf 2617548809) (lf 936825696092291084) (lf 2617548809) (lf 2617548809)) (lf 44535388872717) (lf 3195205) (lf 83569326784536))) (node (node (node (lf 4764917767) (lf 9371810775139363586092) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446929) (lf 16509747316) (lf 62126769446929) (lf 62126769446929)) (lf 1876131) (lf 819741998096760862)) (node (node (lf 44531361898505) (lf 117659958689846) (lf 44531361898505) (lf 44531361898505)) (lf 516147) (lf 62129856913489) (lf 14362001475)) (node (node (lf 84122774184073) (lf 114358336749576) (lf 84122774184073) (lf 84122774184073)) (lf 12027664485213765386246) (lf 3482023) (lf 117657408552976)) (node (node (lf 7046832137) (lf 135249863294996) (lf 7046832137) (lf 7046832137)) (lf 132505178546321) (lf 3408215) (lf 7895981169550786134046))) (node (node (node (lf 4899151881) (lf 8855401020266358947884) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 7969786164642314584102) (lf 1466419) (lf 1466419)) (lf 1876133) (lf 94563100811308)) (node (node (lf 97866602414227) (lf 105559559340096) (lf 97866602414227) (lf 97866602414227)) (lf 4228309039) (lf 16577880243) (lf 6346364587667236257808)) (node (node (lf 1288081172555022350) (lf 7231952413996934955016) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 57729259986953) (lf 3473693) (lf 774702703892070424)) (node (node (lf 11611234469) (lf 127554355527716) (lf 11611234469) (lf 11611234469)) (lf 103366625961301253300994070) (lf 3309923) (lf 7896026205547059920926)))) (node (node (node (node (lf 1335435) (lf 139648580960286) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 127555697705016) (lf 131403519221903) (lf 131403519221903)) (lf 14564384969) (lf 878307490117713936)) (node (node (lf 95117487743115) (lf 7896107279136445759534) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104703966975552176150) (lf 936845488106897456) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1958123) (lf 13087719478)) (node (node (lf 118207768879251) (lf 786508) (lf 118207768879251) (lf 118207768879251)) (lf 96718788228421268288241712) (lf 16577667257) (lf 774698305845559312)) (node (node (lf 15369281669) (lf 118756651761676) (lf 15369281669) (lf 15369281669)) (lf 128107668971721) (lf 3359035) (lf 9371765728147973521432))) (node (node (node (lf 10000375941) (lf 819749695282135084) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 118761215164496) (lf 7583703087) (lf 7583703087)) (lf 12987084341976450662480) (lf 83567984533528)) (node (node (lf 87420906365063) (lf 864791189114060854) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526455) (lf 972886379753832518) (lf 12953526455) (lf 12953526455)) (lf 132507192058031) (lf 13423370312)) (node (node (lf 13745439023113) (lf 9372026971011221946454) (lf 13745439023113) (lf 13745439023113)) (lf 1630403) (lf 140204243271870) (lf 9371765723749927010320)) (node (node (lf 7046832167) (lf 972854493916626956) (lf 7046832167) (lf 7046832167)) (lf 1495237412451287052) (lf 3293511) (lf 10201333784))) (node (node (node (lf 11208302727) (lf 900814489917128748) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783057) (lf 8560036937906308562980) (lf 106114751783057) (lf 106114751783057)) (lf 1990891) (lf 900827138461597726)) (node (node (lf 10035389090457605750796) (lf 8855401025763917086774) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1564851) (lf 13577380161132323012656) (lf 16107044931)) (node (node (lf 119307280490633) (lf 9127854088) (lf 119307280490633) (lf 119307280490633)) (lf 8486466154191170060422) (lf 3211529) (lf 9372026932528314974224)) (node (node (lf 11611234443) (lf 8781442893991406600212) (lf 11611234443) (lf 11611234443)) (lf 131955422724240) (lf 3359067) (lf 6715398556030482104350))) (node (node (node (lf 110511187435657) (lf 9372026947921477763116) (lf 110511187435657) (lf 110511187435657)) (node (lf 12282388627) (lf 8560118003799113007142) (lf 12282388627) (lf 12282388627)) (lf 6912794663) (lf 94564442800163)) (node (node (lf 172037) (lf 12885688384) (lf 172037) (lf 172037)) (lf 8523341871) (lf 69826975260759) (lf 684626313297985552)) (node (node (lf 104464276177038) (lf 7674728314962298044424) (lf 104464276177038) (lf 104464276177038)) (lf 57730333745221) (lf 3408159) (lf 9371720692151699734552)) (node (node (lf 11879686285) (lf 114360350015526) (lf 11879686285) (lf 11879686285)) (lf 135804116066455) (lf 3482023) (lf 864777994974527518))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371810767442782191646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 114361021104176) (lf 61026184060943) (lf 61026184060943)) (lf 135254360244374) (lf 3219847)) (node (node (lf 900803498022609028) (lf 8855256906177794457646) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416491669) (lf 891803994274971686) (lf 12416491669) (lf 12416491669)) (lf 16577847527) (lf 95662612267043)) (node (node (lf 17044108140563) (lf 9371909865326282195008) (lf 17044108140563) (lf 17044108140563)) (lf 17114341567) (lf 16577880247) (lf 6346391609265000529936)) (node (node (lf 303139) (lf 936823497874341896) (lf 303139) (lf 303139)) (lf 128106595147973) (lf 3178789) (lf 95667712540696))) (node (node (node (lf 872488965) (lf 1144001175227203614) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651750) (lf 114362363281476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 778315) (lf 1080943082922598416)) (node (node (lf 94567664820362) (lf 1144009971320061998) (lf 94567664820362) (lf 94567664820362)) (node (lf 135802102669479) (lf 7969930289725995352120) (lf 135802102669479) (lf 135802102669479)) (lf 16175112365) (lf 1144021519950659638)) (node (node (lf 118209782161559) (lf 1144031961552699468) (lf 118209782161559) (lf 118209782161559)) (lf 106115691389105) (lf 135255501242552) (lf 7084333429808762830864)) (node (node (lf 819750800901554310) (lf 7674593209172499939340) (lf 819750800901554310) (lf 819750800901554310)) (lf 7969930299079227113608) (lf 3375425) (lf 8855301930079440338968))) (node (node (node (lf 13221798021) (lf 9371765739143089799212) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 127557845188696) (lf 3288702993) (lf 3288702993)) (lf 843877) (lf 963877532842246168)) (node (node (lf 783705509597364358) (lf 9371810780636921724982) (lf 783705509597364358) (lf 783705509597364358)) (lf 12953526425) (lf 9372026984762366017710) (lf 1597516)) (node (node (lf 48932092846103) (lf 118755846742104) (lf 48932092846103) (lf 48932092846103)) (lf 125357748953282) (lf 70927023743041) (lf 900799095412162576)) (node (node (lf 3288637449) (lf 135249460641806) (lf 3288637449) (lf 3288637449)) (lf 62128917192781) (lf 3457357) (lf 1080947480969609240))) (node (node (node (lf 11208417415) (lf 1080958476085723180) (lf 11208417415) (lf 11208417415)) (node (lf 132503030833297) (lf 7969876235535350530084) (lf 132503030833297) (lf 132503030833297)) (lf 7852564549) (lf 1080950779504255006)) (node (node (lf 114910844559497) (lf 900825483691229248) (lf 114910844559497) (lf 114910844559497)) (lf 532541) (lf 16175145169) (lf 1080981565829988419)) (node (node (lf 7969822186296669536392) (lf 6789149491433807593480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 57729259987013) (lf 3457297) (lf 86871619387416)) (node (node (lf 26941055131661) (lf 118757322850326) (lf 26941055131661) (lf 26941055131661)) (lf 7852302357) (lf 3375457) (lf 7895990176750040891422)))) (node (node (node (node (lf 1335429) (lf 10603823134) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122137102) (lf 11812110384) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5973401625) (lf 3408255)) (node (node (lf 3020005387) (lf 105564793733166) (lf 3020005387) (lf 3020005387)) (node (lf 11946721428) (lf 1044926381605847078) (lf 11946721428) (lf 11946721428)) (lf 16577781927) (lf 95663954444323)) (node (node (lf 30238650327059) (lf 13422395464) (lf 30238650327059) (lf 30238650327059)) (lf 12819226783) (lf 16577781975) (lf 711647911062257680)) (node (node (lf 1368227) (lf 666609719254876172) (lf 1368227) (lf 1368227)) (lf 119310502125705) (lf 3457325) (lf 7084369463003828371480))) (node (node (node (lf 2483134469) (lf 783720898263105580) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 135253084520516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8523620447) (lf 878288798956634136)) (node (node (lf 17043571204107) (lf 139649654702126) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076626847213796245654) (lf 8560226106682844512324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1957999) (lf 13087801408)) (node (node (lf 6715326495144419672198) (lf 14362083414) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953567408) (lf 70927023792239) (lf 8855220860888101011472)) (node (node (lf 8486322024707295297670) (lf 828739305840508940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535388921925) (lf 3522881) (lf 9371846792941266337816))) (node (node (node (lf 4764803079) (lf 7896071249239915102252) (lf 4764803079) (lf 4764803079)) (node (lf 4362477585) (lf 15570305128) (lf 4362477585) (lf 4362477585)) (lf 1925349) (lf 1143997876692082712)) (node (node (lf 9346855575561) (lf 100062001201206) (lf 9346855575561) (lf 9346855575561)) (lf 516157) (lf 1144045712696983726) (lf 131954482479180)) (node (node (lf 48932092846089) (lf 101164197019656) (lf 48932092846089) (lf 48932092846089)) (lf 125357547602052) (lf 3260675) (lf 9664299024)) (node (node (lf 7046733833) (lf 107762072190996) (lf 7046733833) (lf 7046733833)) (lf 53331750363153) (lf 3391829) (lf 7084324430306089467934))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (node (lf 8855301943827497320592) (lf 972867688056160292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15638241477) (lf 819749693805658147)) (node (node (lf 936845489248256136) (lf 9371846814931498893376) (lf 936845489248256136) (lf 936845489248256136)) (lf 4362592303) (lf 1085498367650955440) (lf 131952334995552)) (node (node (lf 19059408916) (lf 8781397851398063046664) (lf 19059408916) (lf 19059408916)) (lf 44535120453641) (lf 3375389) (lf 6420241640352802766872)) (node (node (lf 11068316686594672459788) (lf 96768029491236) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 48934106488855) (lf 3490145) (lf 7084369466302363254814)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 108863999754296) (lf 97318524477583) (lf 97318524477583)) (lf 6510288921) (lf 774698305241579536)) (node (node (lf 3020005381) (lf 9371810776238875213870) (lf 3020005381) (lf 3020005381)) (node (lf 65424633258023) (lf 882802292578353200) (lf 65424633258023) (lf 65424633258023)) (lf 15638257865) (lf 864791188510081078)) (node (node (lf 84023517546404981246148614) (lf 131954818023496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1581121) (lf 9372058511608756486326) (lf 6715389541134645952528)) (node (node (lf 10773348923200854310916) (lf 96766418878476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906181) (lf 3457327) (lf 7896026202248525037592))) (node (node (node (lf 10000343173) (lf 8855220876281263800364) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 127556637229126) (lf 62125695688749) (lf 62125695688749)) (lf 8523603999) (lf 864774695835664408)) (node (node (lf 9961448974183116652550) (lf 1144009971320225838) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558553) (lf 107760730406980) (lf 35737953558553) (lf 35737953558553)) (lf 140203907735787) (lf 1080969471201927232)) (node (node (lf 7896026205551489900678) (lf 17046683744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 614467) (lf 115457138711704186097745982) (lf 819734302119346192)) (node (node (lf 7046750245) (lf 9076734909961325903884) (lf 7046750245) (lf 7046750245)) (lf 1495239061920104516) (lf 3162439) (lf 1080947480969445400))) (node (node (node (lf 4765048839) (lf 900814488574951468) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783085) (lf 1048692) (lf 106114751783085) (lf 106114751783085)) (lf 1925351) (lf 878301993499017246)) (node (node (lf 44533509398543) (lf 12214599734) (lf 44533509398543) (lf 44533509398543)) (lf 516139) (lf 70926084202577) (lf 14362894422)) (node (node (lf 101715094462601) (lf 118756383326216) (lf 101715094462601) (lf 101715094462601)) (lf 12027736542807803314182) (lf 3514795) (lf 9664462864)) (node (node (lf 7046897673) (lf 9933160468) (lf 7046897673) (lf 7046897673)) (lf 16107839688) (lf 3424599) (lf 774706003769131038))) (node (node (node (lf 79791760533807327459983364) (lf 9371909854331165917228) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499315) (lf 792724802472640550) (lf 1499315) (lf 1499315)) (lf 15369543845) (lf 107213927055404)) (node (node (lf 1220629) (lf 1080969471202000960) (lf 1220629) (lf 1220629)) (lf 4228309023) (lf 16510771378) (lf 6420151563962208682000)) (node (node (lf 1288081174635470870) (lf 7305739390291907379208) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 48933703852101) (lf 3490077) (lf 94568200896536)) (node (node (lf 11611234445) (lf 135250937036836) (lf 11611234445) (lf 11611234445)) (lf 103367511432038939215151126) (lf 3309929) (lf 819742000042917918)))) (node (node (node (node (lf 1597579) (lf 963857188119035934) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 12348981304) (lf 131403384971431) (lf 131403384971431)) (lf 119311441666201) (lf 79169937760272)) (node (node (lf 95117487743109) (lf 9371846805035894243374) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407757334) (lf 8560262124484747264048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925291) (lf 963877534855512118)) (node (node (lf 87421443301511) (lf 16107044940) (lf 87421443301511) (lf 87421443301511)) (lf 11806492703664705601592) (lf 15638143161) (lf 94567664025616)) (node (node (lf 1026915284114751620) (lf 127552744914956) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311039013001) (lf 3391803) (lf 864774696439644184))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622097) (lf 127557308317776) (lf 35737416622097) (lf 35737416622097)) (lf 1585320401457315920) (lf 107212584878104)) (node (node (lf 96217938927759) (lf 105565330604086) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 8560262142076933308496) (lf 12416639129) (lf 12416639129)) (lf 140203907735727) (lf 963880277192015939)) (node (node (lf 31337759301653) (lf 1144046255204073568) (lf 31337759301653) (lf 31337759301653)) (lf 5167980613) (lf 17114775742) (lf 864770298393133072)) (node (node (lf 3825524745) (lf 82472901722126) (lf 3825524745) (lf 3825524745)) (lf 1495239061920055308) (lf 3342663) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 9371846803936382615596) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 8781397866791225835556) (lf 132504104607919) (lf 132504104607919)) (lf 1925315) (lf 10603749406)) (node (node (lf 10035389090457605734408) (lf 9371909859828724056118) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1564843) (lf 16175194345) (lf 16107724912)) (node (node (lf 119309428007049) (lf 6125057697579801018376) (lf 119309428007049) (lf 119309428007049)) (lf 1035945575395639430) (lf 3260681) (lf 6346391613663047041048)) (node (node (lf 15772000427) (lf 792714906867990548) (lf 15772000427) (lf 15772000427)) (lf 712787) (lf 3391835) (lf 7084333437505344225310))) (node (node (node (lf 684626317392527492) (lf 7084369475098456277038) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308953267) (lf 8781478932684030279718) (lf 16308953267) (lf 16308953267)) (lf 16040927463) (lf 1080958476085649452)) (node (node (lf 10268876947) (lf 131954281152576) (lf 10268876947) (lf 10268876947)) (lf 8523341855) (lf 69826975162455) (lf 83572547584016)) (node (node (lf 10671538318) (lf 882780302345797640) (lf 10671538318) (lf 10671538318)) (lf 48933166948361) (lf 3440927) (lf 6715398552731947221016)) (node (node (lf 11611185293) (lf 135251071254566) (lf 11611185293) (lf 11611185293)) (lf 135254427492550) (lf 3277173) (lf 105563719991326))))))
set_option maxRecDepth 524288 in
private def p20627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c1518b02864f07c4171421b84360c9c57f4027804e033c23dc04908f62df62db807682b30e8c01c81588bbb17442ee46098c12020208ec27706120ab207ac11d01e92dee08d8b3882af016c0ab808296f311c40cf4b7782aa01fa1acc3ef06d60d625b2c48508e22d5e5a58b0d0446067a59ac2330de92ba6276849a95c707e40cf4acd80b6055c03f4a6b80760e6c04045cd856605922e5c30b05590d5e02a8b64806300c41da835687a711042cf85e886af0f4c2e685cb0b6a2c941ab4a6580a611ec10385ba8c1b09dc1444609884601fa302c3d1126104de0fe81368bfb15c4565446388c6124a2a6c313030502de2a680b68beb00ec2fa456380ba02022a6c5630a9917c602e85f08bcb017c2f245f588de0d32223c3b506890d5e1a2844706ad17c610c848b161917be2f78a6b06c6299a2f7c37706d629921aec49106b91796241835c834f019c0d345e385d22b322f0c06315c5065e01a8604830f061c0cb4359866a0d622d8c30f15d114ce29585328a7314ac29c45358a5614d2298c52b0a6114de29585368b0b16c42c245798b6215e22efc5f10bdd15462f285508b7b17942de45c78bfa171a2b3c5fd0acd167e304859e8a9f18242a745c38c12170a2d0c60d0b4116663068598889717d4225442b8bc610aa2eec5e1085516862ee842a8b3f177c21542db8b420b6a2a7c59f05b5001e2a780068a9b153400345518aa2001a23dc05308f5015e02b8b3486930cec1a4456d860615b2239c33b08e50d1e19d834683c706440f141a9831e06a20cfc18d033d0d3e19d834e86bb0cf41ae4b0980ce2c225a2c06316ad14561868514835f01ac0d7434b86760d2a0d5c02508b606aa0d3c18f026602fc0d34ae381c20202302c0e500fd15de0708b4484470c24571421f8aee0b6c2f885a0835b01740c786050916087c11181ac96eb057401b8b6e835b06b4150c2a105c52dce09a801b018d2dc6243849d08c12dbe02e808296db063c0d681ab05420842153c18f054d173e30485ce96d72bac18d4b65866a2d925b4c47906ad2d9e2438b5096cb0fbc1ac42a7891e0a9a5aec15b16b92d8e241835b867a017c1ad4b11885e2c425a4c46f165517e60ae8b5c8b3b11bc5a445698c1a167416d455f8ad217e42af45bf860e0cba2b0c56100ed1696236849d09be12b22b0c5610b4a16fc1aac33506a92bce0c78af296c3144c1574b5f82aa020a5aec03701050d3619d834c96b70d5c2ddc0b70ac616ea5acc28305c52d5e10b8b0488f711ec1ab4b558a0611825a9c38709350a9e15381ac96a312742644b4f89be11fc2644b4986762d225a6c5710af92d260228b48961312145844b4b831e06b25a4c39706992d1e10c8b04968b057c0424b43862606025a0c5b50b712ca622e84c68c0f11742674601867a0e2459442b180d6181a0acc15900b6020a157c2af05ba0ac22b1c6010ac52cfe0068009025d2c1e2fc856895e701ac57949f5861a14fa09bc03500fe004c0524133826e005409949598a1a2c1a4a5c94b12b227d40e58a1c92b3073c0eb89f0929725644a781cd129527461788431163527364e689d1143604fc4f349cd967e27340a389ca967f05340a089e28b1f17f42c745938b62164a59ec3090555113e226844f098d2cee2a2876c962f0f441e5891c8c070c0c58b45a385b616c42d1459b8c06166a59cc19103ba009259bc3030651005e00b8460966b11f41abc33506ad2cce19a805706b117fe2fc85fe966309dc1714b2f808a040a596c18f09161182302c48b00ba06aa2dbc5b70c0a156a2e8c6030ba12cae19d8399165300ec1a64b2785ce0c7a1a2c33306890d4e19a8352964b18142db4b2381e6040a055c3130a81029e053800b01552c861e480dc95bf0c2c56f4b1b9636110228ac5150a7d2c7e17b810902ed2c762218b1b86422c662f785f10b592c5e0ed825704552c5618385408aa70fdc043c5530afd0216043800901090d26022834886bf01a41af4b138a0614fa588c4430a6e2c3e56a85e68adb095c19443fd8c0615b21afc33d07fa12341af45438622150a1a3c46f068d2c360c781aa9613063c5844b0b831e12440d54b09854a06b2583c30d0a792c160c78485035509fe13f82e29607063c0d34b0186760634023802488e711cc1a34afd870e2bf21a5c477008e0d2a57fc4ed04e12bf62418af68423085410882e295ef0cf41ad4607867a2bda2acc585088615642f9457b8c0e15ea57dc4af04552be623a84ac95ef12441ad4af581e604ba303c60d0bcd06be0c78491035d16d630385b495e712440d645fb8bce174e30685d28bb315c42f4458d8c1216322ebc5f10bb1154e2a985d689bb17ec26e460b88b2117426245fb8c1618342fd4af1858e0ca2117c2e1045d2bbe0c8819305c52bb60db89f68aab15542b380dc95d716a42b8c6090ae12ba6061818295cf0f7c1fb4ae585022b82571c27715c3076c1714adf82420602266cad10645132e26584570999032e05889c08193032400980ca8b5f15642d745978bfa165a2cac60d0b292b760bc8adb8b4e2b66306857a95af18442c1c5f10b052b56306860a95a70c84568c60b0c1a169a567c2ef05ce08cc19080910b5a05c42abc5570aed2b3604881710acb0374192c5710c121592191c325059e0c8a565c2e702dd2b2621882f102ed2b1e15b82ed0645) (ReplayFast.packedGroup 6 0x3dc0558c1f0626060c243850315de02b423086ef0d960b9c2b2816e896f128c2558291051a06340fd82dd0a7e0b545e486910d4231ec645429f815612dc14f4c4d8796248a5b5c8b516d624ec412857d189932de6498b54988b15c465b4b6b8ae232ea58bc2e7125631145b54a1987b62c5c50c492985ce238449482ed16d72dac5aa4cbd87960f6c50c4cbb97a621e22b2c3cb01261592632c0cd0192319448e8093131932e6173831a996f0b9c5aa8bd310c932d61738b5499672d5448e4cb183c20b8a657caf3080932b61e2833f077d2b5e56b8176972b30d45ca81769957108c0b34ca98ae20924653c5a9064132960c98c7c95f72f0457d8c0e99470c44055821d03050a5e0318b0c83bf077c171419b83360a2a105c2970415328618980ad0305327e171828903322ce22aac5550b01327606489c099370bec0bc4c9984f22b8220fc41f02d1320e0618c82992f06640808290989b02c417d8c4c992b2f3c635c58f0ae9005e05584bb096e0a7c00b8c6a99272bac1904c9183b631ca647c1350301323611f82551169322e0d18a72991304340a84c8780ce2c32642c2b511ad320e060802488ab115422982e103c20a34145804301fe0092640c4230a5131fe13d84f68de30a2c1468043033d1bbe37786f108c131e61888c788a87142c2a14c7d84f2009263dc2b50d4131e65708aef04f61182639c22718e608aa63bc2f105da1fda63ac23f049220d201fc03f16f131b61778c6c96e70b2c5b94c7380c62d2a638c1a3047627e214ecbaf053931be24c84ee98db0bb44424c6b803e031a634c27b05c5319e19d833d07492dce5b980c91382319645580b11031318e0c0818300c2031a193c281064d2dce1898c1f0302060c285806116e5318600d813498bf03644ae4c5d87b6291262dc94d13f2316602e8b0295cb076c572820098af0b641054c5584de284a629c255049221e2628c28105c5313e2618460989b10d40bc4c4b8ae22d52624c30b05c5311e0828164988b0bbc17688b70446238a571c03f15c5310e08a843502ed310615d83228a23141c2888460987f01bc06f45cb84ee172a5f4c09517d112e625c84bd08c12c8617d8b2080630d8c0184b118a562c4226ec54709b92ec617e8bb0984f0c146134c21885a3082602c23f18092fce21a8bf2970711bc5c1435980aa0d62223c02f088d30f61748bee986b10dc61a4b9b85f22e6a5a9c48316a517d61cd85f486bb01ac1ae4b71860e2c545b8853e98770bfc56c8ad5086e30d40bb84fb020a100a61cc3c7088530de5b58bee986b0bfc29a4b9b88662e6a619c43715b22b540bb82950a6930c62a4842f088130be28682ac985b10b42204553897e02aa299c55302ed0a5e56a8533052e15a2615c2b5064530a621a810b02ed309e131832e8c0710c4295854508862c442f384af15b2180c0568178984b1104611cb0f0a6930862058ae689bb0bcc259824109b9307e189853e983b048418582aa98370c145d34c198a1614925aac09302e114f618884bf0a790b562848b54853f0c4c055853f09762d5214ec29f05aa0a7200bc019002d305e16082cb0265304e01f8c12982b011c2384c1388ea07fc0cf4c11858a2d2a5dec03908e12ba6274846d095911c60fd8bbc814311c4574403d807a0282607c43702f1303656d831e961701ac5854c0b87661682604c46d0935301e28583fe969f12745a747158e2a301438c82370e85301611982410e411c5638a872f04961c9a312c40b0c49300e04d871494cb022c0688a6496b7014c5ad4b2d893a2cb2600c33b067a0eaa5ffc49d0a812ff60cc820097f7121424d4bf989ce126a2afc55f022d2fde21882d097eb0bc418f4bf3821605d25f8c491171b01ac5c64bef813605c20c8c191031e08925f6c42f0a56167a5f5c4a5094211825f4c24700e2037a5f3c30b025a06025f2c42d085e241a5f1c30b024205f25f0c12302fd2f7e091818097bb0c2c095817c97b72f4c5ecc5d908812f5e5e98bd58bb2110a168c17903df15ec22041e983de0b440f44bd385d202440b84aaf885e10c44034985955e26141b48ab892ef0d8c1bd897697a3023405680ec979f0b941198bce875f10a41d783e885bf0c44116c50b0a7d08a611682df04512f3e0ec81ea979b12fc5e5c3110a812f2624781a8978f0c1c1944bc580c62c0a5e1c4b317830bfc21b8536977f0c1c1964bbd88ea067a578c30315e12ca622c8b2895f702b457d4bbb85920cb25dcc06716052ede181825f065d2bc612e8af0976b076411b81ea967b069459e4bb385e614d204fc2650b7d027604f809c976312cc29b409d813a00925d7c59b0afd2eb624581a8975712fc188822700c608aa5d4cad50a6d2e9e166832c973b095c5ce4ba5859a0cc25d1c06915e9137626e85368fc30bf417f87e097430b241984b9f84ba2e76181832e9737140429a4b99817e08aa2ebc5d70c2115ae2b8856a972f0b0c1984b95820a13ec1564b9386020b0c1964b21812a02c411a81791642159c2c04b9188e22e3e01c819e8bcb0e442f2458b8ad2162c0f544e389c6126a5a9c46f16a52e3623b804716ad2e2e2ea83f2971311dc023834e970b11bc1c98b84970f011c5b24b8580820d32235c06b15f9111e2358446970713b41c9849a970309dc1564b7f80ce2d9257fcb6d089a067c14081f10422)) (q (ReplayFast.packedGroup 6 0x32e24a4c4d9133203344f78c4f1292262c4c84c53806631241234c4f90061e9408488c298930ab461fc30317752b965728016807b32c401e4c338982313a607c00902052f761468043051500f601e828c979f0be4619856e975f10dc17f81768ac70bfc6194035806a158a5cac2ff181d176e2bc85da96e7033405388651331136626c88c305721e9258bc2ad06060cb2572c2ad15a30c0c5d34a1998a621441268908848f093c1238850941f12bc0568228850712541414539975e0a6a095c5010a7104a6095812900492826500806704490a6617c8437186a0a640bb4879848e094c43c4a01845608942458b4a93f700cc06680a690cb0244049886493df01c43d249ed85ca0c822bfc57f02a30ff40a8496d95a22e6a4b3c43705fe2b6456a8b9492bf10cc497494d84ee312221ac435081e2f72494c28b08ea1bc2156c8ab055a1ed61748091046a0764348cbd30b1f31ac0f5420b85fa1654105456b88461264294412d825a0612299c2f505fa238a156c03310d90a5e14b82ac8797259c4af81cd12d90ca62ba858f03d10c9608281508647159c06f4283891e148a138caeb063d08761ef811b886a14ca019cc8b019a046c1598033046212a4138822305960c94494821d01ee0a0c5708311162e151c19185fd0b51087608d8c8b006612a40fd82cb051e09e4118832505ce08742d485710f6908760668c8b0066046c2548271044608c415982cb064a24a4191831b0a8e31dc10e8b16864b1e9448488f500e203ec1e58093129e096e19280de83ef15ac0a9403383ee27b408d82b3191612a4111832904b624a40198691162d00ce50784ab062200cc57246918a8e284a194c24f04a624220fbcc8b13da327c12d84a902360acc06682c11252284c2a38b73162d00ce0f281f703fe01044f78a0308d200cc0c385890bfe13e427983e114221474504425b819a1e9447a8071012625344cb8329006a2f3a08dcc8b02361a444f68a0113f6088c12d8231019a286449447b585ce05bc5aa80fb0f6927ee3488c8b023627b44fd8a01844613645004b3d84ee0c241714a018f4a088c62d49fb84b624240668cbd11e927b66458017802e23f2348c11b1916033425482708c930b9c144c0fb02dd06860db89fa8237046c11180cd02360684144864919161a4426c824f14011a463d28c75118519260ed89ed00b2017411242899916005c25488f5019a242412983cb07b6281a0d0c11b05ba0c3c18481a1051213643488a008513322c06687a511860a2440141a182360c24188830f05d60b7464580171186242c4018437051a23d407b809302da15bc2ba8ad90ace05dc08281151206322c00b809309521084484816904a60f2c61f4125824a2cf208dcc8b193e31c408d8a01002e19240d08aef04ee077c0cd828b051a14440cc8b23055931c66458c9f05ba28040d08c7109560a2c14684a3031a06640818b2300460054288852316ca0aba638cc8b193e28040d0830b019a005c4498803016232720d0c1a1002e13620d0cc9f1126230c0d08c70993f093c11d889299170b246454a0b8502282a020c34f1712010410044c588b6117c2624c8d8022008c0814c8b86620cb463dc2dd03f60a2a4a7c09302d90a2603881090572278c144894e98f306e44b44c5b8572230a622c50518fd2f761ef853293db0ca44f64b7b884210124c0c367130127b65fe807e93bf277c09e89ec961b2b643654a0b83ea0b8a4fcc18100c2060a35acad517350ca601a807e8237046c19488930d6a033411d8a01034209dc17189f9055a123c586806317ba2704058880293f328040d0827700ce2c342428a0b039a075c4f7894d03322dec14441a1834206a462d848503ae282a08dc32911260ca435a80cd047631c450089f9118606fc13b82ab129a016c144811b188916c62d88970852f123c14b4c7580e20ae44a74ad7886a0bfc5cd811515ad0a2602d828900fd3196540897103962982144c199051131161718c9f02022ce25ffc05d16952f3e00980a296d7143460f4b6792e6316453b4ae788662ec24c5cb3f1599192615d86488f33103c57346cb886e2c7a0d7cbc9035e2c0c03384048b6325940db898a8acb0bb415b831e851300dc14444d985760ad43cc421d862216c40c08183026a08742a14017849e0b2c26c801705e61b2c2b282e716cd1b2e26c86cb002e13641798c450b52321465c4b67864227d662285a8929713ec61a46ef812632b2365c2770d43129437844d989b21a4612a84a91269136600b84a909b215962a3893489b3005c17382f3064216a42b88cb2898712cc2658a0c890f132c5294017802e24dc1658bcb097e130426184870b4a12b4294847502ba252a261cbcb0982130c25586db18f1005e165801704ee0a3414580f709a622dc173823f02de15d42c7892b01262f3c43d81ff03f6265a269c50d13e9005e636801711c622dc11f82e712562d542b885a9003b0ad418d40178596033400e8c75002e09bc25b8a1309a616942948a0b084610841ee8b6b09b2281a269cc7514260b2c24381010a8214ec50682dd0a160a2c5b584d316f2282a25bc0ab16ce307a243c291051a11d416e8bff0959005e066801d014e12946328c1f0626060c2818aef002d007616580cd192e12ac25484a3191a12dc2438c6503fe028c145801d003e0b7416a853e890f) (q (ReplayFast.packedGroup 6 0xcf419d8499084601f41d54abd88620bdc6564abb89320e9255ac30f03052ac600c801101052aae1b0845b08a62fe45224981867a0cec51883631475153e1c08980831706240c5854e95430cf46034a2d867a1994603866c93cb15cc2e883e88dd30bcc18f462588161ba420b83d10c8e01f431242a38d8e0f1c36f42a185460a824e4c44d08ae12b24e2c05d16b90fbe4e289c3087627221f6c3ed13ca0fc451c43ed87de0fb44f449d3945a273c1f089d2945b0f941f18a2c95330f1c4874a9787860f3448f449389aa124a53ac15f010525ee02d8b76871b0e34073897a8063014c0698030834f0a940d34a6f8932319a2fdc5fb087d29a6073808493132464259891689c711fc27149878a1e0ffa4c1c05316d1258e02e896292ff15245d949758a9230c458c827282a303ec0a8828892e70994197497189662c424b2c2f108622c7228cc3070a7d0d6e02d803716bd07e61b0846d0902146424d81f906b600ec4b28af309ce25c24b2ccdb03f20d6c01d851b008e25924b8c97112e62af41b78ac092e70dcc1c18aba92e326244c3836b1305259663281bf036625921adc1f9001212041b0851906b62bdc5378abb15560ddc55e435b83f211b424083610936336c28c84ed06b600e44b88af314d207144b9497183f20d6c236848106c2126c27680390a32002466d897114ea29a24b9caa115320d9454b497189022bda1adc48106c207e40048519166625c457b897283f311b42408361093614641ad81f912fe13b466e851b12e225cc5798ab112ea2a5a558c37f151606ec550497395560dfc55e497188da120424d84ed19b6260c4b982b1037225c24bfcab112fe26241bb898695632ad41c1837f15612ad655a837b158133761b0834d16672ccc4c4836915692cce1b2837312fd0d6e28c81f906b6292c542c365146129be5378ab506c62b02537c35106d6335a534ca6914dd29d60d981c5150a29d21adc48106c20d6c51d41f988da0d841a6403f83f200fa23ec47d1665336e28d8a2299b30ddc1b58aaa99af2ac41b28aba9927324c5654cd5881630b25dac42f176a2eca542ca8706ca2a124b5c1b312d5334e218854508862c3c61a4cd199a21d2c1e1875099a30f3c1e489128f8f31f419547ad8f8e10543d64c23885e308a3a3c3cd07a21d1a667c0e706612bce1ae851315e5303e00a8c0e999b05b4536c5d9087d29a6536836514d1332e08482f703dd332612589ec998f018c5824cc585fa2dca4afc42f12bd00d607280348c070bfc3014c3785d230da63cc2e718f1194e17e8652975310bc5d4844099870bcc17782ed111133061748170997f1fbc5cd8806997b105420586c08d371b0434d86c315ae19720d5c18f035532ee61e883a98f309c40b840f581fe03d24bacc7914f206ec4ba4c7983a231e265bc42f086210b44114cb3885e10c43894b2785e22c9a396c72d0e1132c643f889715ae224264dc0b1193532b64b08442994310c42b7857115b217a40bc80d7088531ae20a8c6a993f10bc58e4c9d85ce2c72645c2e902dd2ed65da86109847308c2214ba99752179a63ec2dd051531de1798b1098eb0b8413b8c7298e31e14567877498d7105c37d4c6185ce05c262dc75307861d3262bc34b06920a4238ec71d0e7d314e47c80930e89313e20b840b0f453096391873104661d125c7c2e9048a30da5b9c42f184928fe08281ee92ab255451f81cf13e529f63fe8a63987a1f3a52ec475171d03d613c80f493e30bc4190472d8e4a084c3964033806627c2473c3c911cd03b605480ec94b715c461e497b80be258e01c808092c315ec0bb41ef886207bc0bb43cb92c625ec4b081b7039e0f2a4bdc96303ae07041e5496192c2070c52d496392c625ec0d981cb079525ee53e81b512f5258e5318a5d037e258a5a6cb4d16e5312608589e68e3b1ca4119871c98872244109887e983b08d44484bef95de31f41714bb58bbe110a5b9c7cf0fbe08d43864b4d969a1f2c11f8706969b08cc1248708962f10c41788afb888615ec0bc4ae5856a1f7250ecc0d02f122661e783c911310b4621882f105a1286611f82490edd0fce21683f28027004c630424795aa2b640ed82590612091a4fdcb4d042527d661e8aeb13d90ca604d83291879219617982f1104d165e04d88648a731b2c2c08597096608f40d18c5705fe042429c86ca8037006c4f7c31316d608b409a412b85f204aa107c309041d275e07d89d68c0f0bdc17f88e288b3116430349238126248a4cfcad915aa091a095c433025526561738cb6818f031c0c2499385da0bcc47148798aea159c43c494987b6266a096c30b025921e665080dc90cb2ed46358bee8d432b6c109415182a215ca14bcbe302420a5c60e427d84fa0b8a107cad915aa259c1708246841b083c16b820c855b144c0938b6116162dea139c2ed063d091e17f8afa84270bdc62141a1987615ba01ec25f166d00ce0d08a1c802f005c16080cd00660ab400b8277061200f41098879162e09ca109c017006609dc16086a0802f27bc4fd8033019a005c50c8272802f27bc4fd82ad12920c3c01988650306005c123899709d2084c10b899f05c6265414081b71325005e019801713de13645b94017802e27be156894913230c3c5dd498b969a30f2139c86504e6265a4a4c9fb18922b94019886518a613644a48c7713ea) (ReplayFast.packedGroup 6 0x13164ac861c881b13144be8699085e03b426786a90a9210341348c8d05920a3416e832a8c77105c31d440d8d5610342048639137612a404d86708d5303b44c246539782194c29b44cf81da1a64257895908b6117c2628033099e2bc4357436386c61aa24acc54918ed03b6262897d13962734363869d08b6117c01984cf017e0c3c4ac8699095e03b435782f3175127364e686c78d8e0f0c35e49cd92b21a644be84c5095e1a7433082ff1751272e31183c90d8d0ea619e801900220cec53784990c120ea24dfc305065d2616522897d898a00cc37186a112b20f042578c770d5d256626280330d421abc3a3c5490dc51aee04986b3882e26ea350c4c50066117c22d84cf176e131234fc0bf15691a762048a6e8d33131401986e28cef0bc4664464d88be114c256464785de0c82262c4c9098918d6049899a8c5f1b6c37286350a8a1b3c317862a8c6b18b436986510c5f03ec4a7459785d2165a29ec42f086219b2264c12f0db50da61b4862a861b02fc2a6412f825e0c4c116812f16d604bc189850d004600646474131821627aa097c50d144a00cc011801902620b04097853d09920c3464680fb1395132632686390c5e18d4323854b04a21a8461541318a1a132409882dd191a0a3229ec33d0a16101a264c0330a1a117c2298c8d095a07ec148430d8cee1a7c0858656826304c4019845f08b613242a041318a1a008c00c822d02620c34512803308be114c5588c8d095a0a8c0ed8a01015a1a744e68409087e179c56c86990a791a7632686390c5e152c58b4699963e1a7417886988d3b2c7c614869e8cb71b7c1e886228a9f0b9c4b2453d8cb600cc334854b0a1a18bc64689d68a1b00cc36f80cb0a1a2a842a786b30a96094429e869d0ae216a42f48c2b0c4a1a7c5b58a288d3b0cec56583e507c62ada2a7c6af081614f6286854b1495143621180cb00660a8c1eb8a450d5e152c36f43ab86761aec51840cb860e2e9a063ccd1078e1d1a062c33d0676031c4c2836706ea25f2019c0c5154200cc06586d6806700cc52340cb885a031401980cb0cc20bc41d584110c460f3c21f85e715b22a9c10984bf12b21a721d5c3ab0022007c05186230d8e102c049899c8757108c35e40c7867a0cec554854f1571031601980cb018e0eac33080c7003e00640628a95004604c43218623157626fc058868b097e14f44ac851d0d3a0adc4f143ab952a00cc0638023003204c433086430dae104c6244033867a0cec019808315461af2019c3ab004600644f783ab0c86032c1d58a95084a126422d845300320044254819f1582143428e8b4b057600ca560c3ab152a109406582e70932102429182b315812bce14480fb03ed2b063308abb02a10eae1d58aa1197a1af436386d7078610b421f85e90ae230f42548678954310845504abf8b8e17b24f7c9ef16852aee36b810b0c85293e1888a4e95672c6418f4aab94b617a2153c2e7082e10fc2ec828884530c4c11640cb819608a435740ed84d2004400f897301d908a61838aaa8197188c52386af0cc22ac4065825f04ca1a2c33c8b210d8d032e00f8019018a08a4345823b019508a625f853d04520a9c5e340c78046006400f8553062627bc0634a47803e291a558c4310cc115ee2bd843e955b04340a84aab84d20cba553c17901621a2a551c3d51575048618581211701100619e842108012a7e24c8c0082a7106403a815295370cfc4e74a95845a0c4c19e802300321454285812f080d2a261348ba0950b13ec5c04a8387b62902533c2770519293e25f822a861b09dc1868c2e948f154c1898c62946f01f40b54a3595d605ba155c277057a0c041554a2d860a2eea35dc33d14762aac1b38a4e8ce71aec04d86728c7f03ec31f4a2b85fa2ea2512c2c9177d18960418a25067a0cec220844307820e9c65e833d06760f0455d8624945310bc218842d145928963608cbd1859285e1e48442942b04145644a0584e60c7c17986a6940710bc4bf49bb81f633324a9c3e713751a4e587843c881b020c53786a886d7024c4d243698cd202c4349408381060dac1b483610032004455882cd0819254618281828803048c200440d999e0202041c0830d5d0dde1638b3682af09a45d2408381060da41b0833d0032004419d836b0102039c206815706ee25441b28a17063228124a8ca150632280a206c95312a1055e1b083690022055c041833d0a361014206495386fa0d9419e8a3692a30cf419d8a2b06e228921bbc083067a0cec5428a3a86d7020c1b5833d06ca0ddc519436b867a0cec0418a2706d628922f7c30f17bd0d8e19f86aa81070d84041836308a600440cf845b0952126a1b1c33b14520d8c1b38a4686c70cf451a4083867a28d4008801906c20da4040833b01060d8c4a880e7153e0d9c54a436386c2114c22d849b01062fe419d84e915360d8c54a408386c2116c22985ef17f2020a2f7c33b148e0d9c5144083802200641b483610106116c19e833b14ce0d8c2f7895303620b145a58a8294cf116c00c89f3036207145448c11154d254e53381c5154525464a88aad06ce2afa4a8c36d06c62aca372c6510a8a193233bc109021a1992206c415081a1b921bfc0930ced0da61b4837f06e60d9419d895086ff0da44a9833d06760dfc5124953867a254a4abc0930da50da619e833b145228d41b489568757)))) (q (q (ReplayFast.packedGroup 6 0x1b1e1798549193d02061e880808d871a740588554855b0b1415646c1881607ba35ec41118591abe28e82908d5710c458f427185ce09c432446a9972a283c5e046a788620c7c63c85a70b5a023456c85df02f2110c05683c101d51a8620b84408d3b10c464d469b821227aa34cc12716c11a562188437126d1a463df83c70f610e96230848908fe0e92345cc0d02ed1a1613b82bf051910a607d84c9067e15d42b985c70ba20ee421483e88d070bbc11989f48cf3042c20981ee82fb0c3c05f817c8ce7104c616467181221a42336c2e7012232a466046538a92194a332c1db0cc919a60ed80a504b2199611283ab0401198616581648cbb0b9c51a80a28cb72b64564465785e215fe2bf81768ca70bcc5b94435821610d2152c2a518b113d624084f508c1194629f8aef05a91936289812716f5122624e848908c1190e52189c701aa256a10cc43112c210fa0d4c48b04320a840d440118022329231fc01117dd04a600881288c77004461946398022320a14fc011053d0b5600882d48973004425c45118022144231ac01116e118be0088bea813b004404e462580222ce2230c01108c1009600880248c47142c29d45cd80862d920bdc06702f60aa457a453d890a2ffa29bc933115212cc498451b9312226a286c2f105ce05c42b88ca1194d132607d816c88b709541e88b1c880309141288866803f313c00f43ab802211d459643a7952e2a64489433d87862a6448b401f9206103c3d240118db60044286801e867703dc56541ab857e047206ec2b3041d03161288c2a803f0044200842301ba179c36d801f0dc61524062853d067a0cec22183c1074e29bc03e865a81bb037400f86e305e61b6c2a480c50a7a004419e8ad915aa280c29b84fb075605e4564810516f60b9c0d586c10d360fc41628b1b0462081c107868483571b6c00f833d00221b8c56a8a0309f62b641d58ac9020a2dec2a480c50a7a108c0d585e90be615c42d78acb014603dc2e6440181ba1af21d5cad50802031400880dd0cba108c00f86db0dc62b5456c853d0755100636d80c501ba19740088423003e1b8c2a4853d0c4a19942f4840b173615c428d865715960acc102c0f714cd037636d801f0dc6152406e40ed849227b2062c4c9003e1b6c3a386db0022100406281ab0bce2b5400f85e90ae217cc2d7862312fe13ec179853701462b2c15980f70242007c2d782f305ce0c8411880a3056614ac076845b051a09d416e82e10b46081436b8b9b18e61a0a311c01f00220b9c56582cb01ee0a3413b86a7056a281230ec1db0045180e05f8be28bfb09dc4b345bf8ba217122c0c0931291146e6188b19014510361e8844486c717f42f4412f817e0c3c052c1db04b208aa011c30f1731006616889d1040e2ea2008c0a506c2006401180110676040c097863901f60d8c4e7412f8046004408186db025e029419d851b0a921b4c2068a9a8a370374052440d81f61942052c6db014a007a1d5c33d12fe13ec2028105159219821b4c5e9054715c432441ab8882102431240a58d7a04bc3a380a5035617a42b886490c8506ae221844107821a7415140dd93020eaa051c2e70dd1007e35780198032007c1318ba50146198406e83690db6028c264853d0886179c56a81ab0a3610345d886e28a3703741b486db0146132429e84430bce2b640d58019003e098c3018651163e2e5c353440d95aa1a5430e865286d3006400f82630b7e007c00c86db0356151406e80a304c614f43368ba5172e194435384170af62c7a06ec51b05461b6a051c01f184e006200fc01f0c4502062a28970803f1b6c097808101ba146c36d801f0dca18bc2b884170bd2029421f40818a36196c36d401f81ba020432880230022007c051840d020603ec4c74081810206ae28d86de8103020430e851b01da2a0a040c0810031037660d801901ba020612b808081bb1a2c36d851b0cb6146c36d812f01ba19a417d853d06d205e42c085670d9e08ec04981aa81bb1b6c29e83d101ba19b4316c5450c59037612186db07a20bec05881790b02159c06e86350a8a255a31ac2fb016205e456c85e707a2110a229c30108a518ce2178bb08c5b0bf44b8461993fe294410489c68a3700641bfc265174102a61ea8c6e8107042455e408180322e5c076845b06063242019c42f142d006636d864d006602a430c808107820064008807f0106029421f85e90ae2146c319837f1375020e2048a9f010518ae20b84448c331b6c040864d0066029405483c10c3210fc2f485710a3619e230cc6db010219341ea80a90105146e1748c3d0c7e05ba267c269137d131612e8b9688bf0ba414440838812020c31d4453857a2e021d4c2ff1851097e2d881b5039e2a3a0d5c62b06d20372062c42f085a1bb2054c453059a2e9c16e86f0814b10bc37140818db60ea436386db0752020422f8453095a2ba405284cf01050296008801f015200cc07684530d8619cc4d589b3137214bc4db851b135a067c0e289f281030ea422f845300460064008801f095a18b4134825f08e2029404081ab13e6031433984c48753193431a83a886ff0dfc30c463584d21264316c0ed09dd1876259868a899f147c19840ed81da1b6a262c9a7036e26c2206c6d3012618b21d7c3df01f60ebc2d040ed895e25f434c80ed081a1a84262801f0022028c4ac86350d55) (ReplayFast.packedGroup 6 0x256c02389c70086290c321802b004e28bc1bd8049005a2c2c6438a3913d2050c2b04043808600a44ad8a21090a072c0e889f701422842023c02912b628840158cc6808700a44ad8a21008628e40158b0a80870d840138a2f0052256c0168a21090a0d440278043198e321c4f48143008e190c2b04047873a05a420287ba808700a44ad803f944200ae0e581d113ee28440218b79042a0a145704029831e017401b8b05040600a41ad80f30dda0d841c88025019a02ec51c8089138e014c2dd8354805301745828485023a2ffa013c02b12b6009c2fa8a4c804f00ac4ad8029072a290c01f8a39008e27dc01385bd0bee0724508846506c211e402c89ff0be2124c5284059808e2bb2013c04713ee00ac4ad8029072a290c1cc8a4906c200fc51c8479004e0d5c1b689e9138e1bb407081c91421011e52a802906c200fc51c84790056256c1cc8a49008e27a41ab85bd0bee0e54521846309b63054508404788ee00ac4ad802906c200fc51c8479004e0114079805b02aa2c04044804713fe01fc0cf80cd0c4a0a1417182a902f631644e3820316b5011e01381c1050e288201fc02b12b60e24014402b804e011c526802b13ee0a1c5108045007e27a45bf8064807f009c0238a4d0b3a292401589f7050e28840a7806f020a05a40df89ff0b9a018c01f804d83a22842015c047149a00ac51c846b00c100ae0158027008e29342ce8a4900de0dcc0e381b5039628444ff8a21168a121458489c7170627a4321814500b201a2023c1cf171227da014c349004f009c52680291442011c0e6806c808f00a451081bb004e29341cc897c805306ec0268a11004e29344ea80d913fe086c4ad8327005227dc023847717e22bfc571819f1472018c03389a303e20dd44e389e90352033c09e8382864f03644ff81bb0436256c01381cf1499086e01d839902be2dba06cc027149a2bb4023804d01b107160e7895a837727540d3ca4907ca295206bc2b113fd03565de8a10809b009c526804d01aa28e423c80d707d606ec5248371038a0e5452184db034e0d4a0ddc04d037627dc23b8b2a8293074c19340d7837627dc23b804d1656035402681bb13ee011c0a489c7004e07141ca8a43149a136c51c8a4906e211e406b89e906b2069e2de85f708c6295206bca4d01ae2b3429340d781ae074c51040d780fa069c06b41c5837601b206ac04d037603544fb404d809a256a0ddc027039229320a4c027149a05240e489f6829311dc023804d12b6052402e8bf116ae28e42458a5106960d84532814b9826268a0a4c027149a035e0de89fe81ab11dc300404d804e07545264027804e28440268a39070e11ac4ff81b100db0d2c4fb404d804e28440268a43072617d41a5895b038e27da026c04d138e014c0138a1108de275406b806d01aa00ec1a640d593aa009c508804d138e014c06b806d12b60dbc0dd89ff01aa147c0e88a2081ab013401383c101de256c50889c701ae2754524814b038e1bec4fb8163008e2dfa036c35106c20e6c1cb895b149200a40dd814b13fe01dc2ad8b2506aa0fb40338b09170e28840e289f6804f009c0368b4912b501b64ea804d004e01b45218397138e00a406a8a59043628e41b7814908fe1214528861909ae1d2444d8261122d05261cb846f0a3e126c51084e502920e0e23d8a508437120c28f8a21037e072c4ff8b8d13ed01b628f8a211692256c5c1848500cb06fc4ff40279312292402689d50052052c03289c708de01b42768b850726138c5a989a314a228e41b9802680db271c0378a430c860e0c4c28069809201dc2ad8b2500ae11ec4ff8b4714a101964ea8a49029600a402689c7009201bc03289e900d2019c51c89ff06e601b43218b7d00ad01b62378b850726138c4d1802714a101964ea8a49029600a4026806f020a058c524803f13ee0164030c1b513fd01664e3804900de12140358b8314720fb432183730ac100fe0378a49138e00fc4d180cf00b201b420283ed090a1c045c180e880b30e1c1a5404d93aa086c004806100b2019403189e912b628e44ff813d0052260c4fb81bb14222de44c78a490cd20dcc02685b708f9263e1cb834a864f29d4510421b931e27dc02389a701b311c4508404d807e268c02681bf00ee288406680d9064e086c52149a7931e27dc4d3895b170e06ec4ff49a787360d2a4c7c98313fe2d1450881c7131317d44ad497f92fe28824c1c1b11422260c0da895a930b2bf451c4149829e0524524859d13a9260e02c80e114d5260628f8a2092ff147c524497d83ae256a4bdca4912e3244c5174961944207344abcbbd13ed0f8e1f189d492270f8452a466980c201941f641f98572054a0d2c52503f214a2006c00d001204d20c8c259061206440d2427f81ee05ca0d2c30903b608940d2827f04fa027213fc30903b609fc33447a585ce2c6a3a3c2dd0d330b2c146463385ce169c2d48ad90ae22b240a0816e874f0cf41d344f58a8a18ca0c9c19309e90b1616286988ddb00dc4bd46e987462dd21b6c36d130514e617a8538841714ac10546e585ba31d2076c2f101d91b6e183822c831b2acc2204021972a081c5e0400f801e00840c9818d0db5133612084cd17851b8e57689fe8dbf0b9c17884310a9e0c840698adc8db70a2c14782cb02051b5e2178bd48da7152433646c381261b0a367c2e71925)) (q (ReplayFast.packedGroup 6 0x35c21d81b9082e0edc0e1863c81af1b6419b8339085e14ac5f685e9087e050c07d84a901ae18f433a815717a6188206bc6d9187a0f2431881570c2d021e02580870db21ae4295842f0352038435881550292035c28086968293050c07b80fb0d0a18da070c0e1028603ec0e1863681c31b640e181a68097021c0a486d9037a021c356830702f606dc1648b13009611d436484ab05220f1c33d80f7013603820dbc0870db206b63568307035905ee04381bd0db21ab4183817b035b2e9c0c7417b8db206dc356817b035a1b6419c83350bf60fca0dbc3c70d8905ee36c842d086205ec32c86db0cc502de0db86f2810f1b642a58549016e021c0df86f30c9e070e2108c45059601240e0c50f0a4906fe36c854b037b06ec36e40878db2152c2a48339066a06f437386f3085a102c26986a50d9a021c3338c1f015613ec24e83f300a617542558571187a19fa0dec6d90a9206dc0ddc4a50942194402982dd09ee14ec25d804883731b640c786d90816105435f82cb0ad506de25486810da20ccc19b809b187a15d42e383bc8367143c2828042816f1b6420b80b6836327245a8408b85de022a0d6c4fb0a31063e20b818e835315242a286b6834f105c31b4197882e193c36d818f881619120bdc313045a1b520afc2cb0521056e20586ea82b3102c331415588161ac20a7c33306720fa20a5c339066e10c41e941498db61ab20a2c54b081902f605e80b90049021e19c8335010d050e1998339066e035209ec33306720cdc4a183d2826f0b0453341298a920c7a079c35f147503861998339066e038206bc339066a035a072c263172d03861dc85bf07d1021e08a8213010e0fd206cc3f11869035e0358b8a81ab17741f440d3856e09c2067c5130ca902de199833901f6279432440a184aa265204ec339066e10ac2c28176811708fc4ca408986720cdc21585850af205e40698170810322b4058881a80432b6456a802080ff024c64d80b104861552036c2410a96153a035c3370672167a034c8390a9220b2032c2e50d8d0116022896880c70b74117406187a22f5a007c00f0911017e00783a480b7003c0944059801e18ea02bc00f0c710156007829e80a7003c16a404f801e12e2026c00f0a21012e00786348093003c3174047801e0272021c00f08c100960078024807f0aec5c7403992de073c5464035963e2b6c5634031859624a2015c09b192a30f2014c25f0b6229840e18a70804f0bf4040400b80a2022c05b4009804e28bc0148a4d00120d841b38379070228e4521895b00162844158838d0dc5002e0148a4d004e28bc004838112b60d9c51c805f06fa29241b08042801300ac0148a4d004e0024528800b12b600c426a8a43073e25ea005c03513fe00a452681d503ae073c508800b144100c601a89ff005600a45268027145e017401c89f7039207345088a2112f60e3c1cf815f1472290c0cb89a3088e00c42d989c7164a085c5b482a500aa27a201cc03513fe01740048a51005229345de8c1308ea00e452e8a1113462d5c0fa81d30922288451c8a0b0542299462c8221138d00d60148a4d038606dc0de895b01aa27da004c029149a00fc508800913fe070c0db895712b5002601f8a110052293401a80090be207144fb403f805229340ea81bd03a6256c4ff81ad144100d60148a4d144225844be402b80522934015895b03aa075c0e181cf142228844ff800b93ee00260fd8471001600241408b6d0422115c0f182a1160500ae01f8a39005627fc0148a4d004e28bc02589f7039207345088a210be200d452889a3008e29240af857714d20122023c02b13fe00a4526804b13ee073451089c5008d012e01f8a39005627fc02e8029149a009c01c804b1422074c0a48a21149227144e9404b92c600e40148a4d004e28bc2f880350bc2039c52889a30093271c52184d50061010e0e48149007227da01fc0d7005700ac4fb8029149a06f406a402b805206dc5264029804e28bc01489ff0086256c025802b13ee06c4508803f13aa01240ad804d16ba0214534805f01ca290c51c89a300ae2d04223404d805227fc01589f703622844021895b007e2754024815b0096009c51783a10722290c51c80570b7216d422389a301ca04da024c02b009227da01fc02913fe00ac4fb803f03662882015c02b0086256c0268a4902b227a41d18b91009600a44ff828702ba2884157808505261e4415d81b91176098c508404d804e25c2025c04312b6009c5178361009629241b28b631471012e01489ff0a3e2884021895b009627dc0dc80d48097147c024ca21005206cc4ff4047804e0f8c5174043808e010c510802913fe009c51781b513ee0a1c1f1404792fe010e0148064807f147c0d3402d80d62d92014c0290057275452a802707ce28ba014c02907d600ac4ad86e9006e179452483ed02aa2c8a015c03f1486009c517806f005a0dec01589e90096010c4fb82870b9a28840318a550286190c23380770aba16d41a283b50295010e0e58043144100ae5848a21090a00ac643403f80521214023895b00920e741c5803f14910126023895b090a0124524804f13ee0a1c050804d1441013e0e589808093011c4ad802907d60d74242803f87da2c2401f8c86808f00a41f586e907421794524835b07d900a60148043804e28bc28f8913149100a62428a210052) (q (ReplayFast.packedGroup 6 0xbbc3924285967e2c8a050c0a10952093e1ed822f1489085639a83c30e6d028610a80a101a20b9c14282df04460a4c127832085270bcc17687fa842b12a405080d105ce0854149825b06420bcc17687ed09a61f72149c0a1050b16a42b88cb501a2203a140c2f305de22ba050c4a90141078e12a86c681432f9c11482e7014210bc17981e308b617a4625891e8143248449c88db05da028212fc0fb0f71096e11f8646816302c4447422f8eb20f1c3a7422188622bea10dc3d91489085e11f82550f15085612a823f0fd508461e883c911ed07fe17985e70be6158c2d7812883ef0f441e4891e83eb0f3c1e4891483e314140db41ed8966247a0f1c42f0066110c1e8891e83af0f3c47341ab849e30aa093c127035507561e48920839f0f243d841b9882e292a0d6cbc50305069e1e488f082f70b1c5dd8c7b1749056e0d1829a82ab12fc2a1414b8842198209ec07115e501fe254807e81d310c42ac869c80ff03cc5ce875501e605540e78cb7027a03a40bd815b059a069c03f81b91166052c18084430bfa179a0d3c1ad034d06e609e817b037201fc459814b1106334c55e8295135e07f40ff87c682b703cc3aa8b9302b5073e0aa80f30eaa04f460d81cf172e08c412b81b903aa075c217862d0d661e220ebc7c500e2096c26441cf81e6306c0aa8755173a04f40dc817b039e07563e1893d085e1aca0e7c1cf0a8a00cc31685e90f1215c426441cf8f8a237c07d841700e2132415c81f682ab1d5409e83db038a03cc3aa8b9d02aa072606489c2838b071425b41b9924604f4049817b837224920adc017196e04f4074815b15b2179c21f844302f615140cbc4170f8905ee20b87c282b71a740ad8788829722c42a288b2827b05ec302893a81e703cc49741178a9224ca079c1cf022e1d5447d85490392029c0c780f303aa065c3aa40f3822e073c47d85490296073c47d854912661d5447d81c901e604f40c7887918c107565e6893283a712ac02941d1882a0cfc21f8abf077d073e08b87550952071a0e6ca4509d6284a0e4c4a9022d071e053818f1349045e08b892e835306a44828545120d03a60748822822f045c0de88fa838b12ac05581c5183d045e3aa860518b9001e08b8b07000d07162818058837f0b941e88095038a30e421383bb0b9216bc2c981be838b0b942f485f30b1a16bc0dfc1bf05ae33220dfc09503d506f62a58930823b0b0408e41b9914618b4493406780ce05220dbc4ab0946010a0d4c54b0a9224f20d3c8b1124a069c41040f381e606a20d6c23b04a622c20d4c833047e213a0d3c3c90d8506762ec8cb4832f03240aa898c82eb095c1bb416982d205d20aac155102d063e049809110c505ee1e88c4c80170bcc17688de8003000400540078002001a0bac001089505a6000855082b7326c58f888282b3024c1e284190851055605888a88297154c4994065849201920a4cc99044604d20a1c4cb0a6e294a00dc31313f22d0c5e6801b18c50506179866c827b0f2448d40d18a1a1b7c06880db162d03ce1248c1c81d31f9c0138820819f09dc14b40cb95aa252a04ec28b032a07b2044c2f304822b4c5d8407784820bbc58e406b85fe14ac56c8ad5053215a2025caab1871001617f8c79179e3182000c0cf00021b82001c19d052100060008b430006307a000c0010cbd000e025833501e5000636c804b027a012c19a8a3b00960ccc51886d90862052420484730712000416782e7013a1ab40828003058e05a2001c0cf032e1b62000c47307121b64218804b029201ac2f4844307820cdc19c842b0af216bc2c2817102de023400082f10112052a000c6d908620cdc19c8149085615e40b8808d02de11cc1c48361009601ac2f484430782161406583eb00021b64218804b029201ac2f484430196317c0a14001819a03a436c8431009600140018001015a05e40ba895d05ee05042af80768287050c36d861a829703dc20486d90862012c178831f1592052c0bc82b3029a041411880ad02ce03ac30a414b809627c20a1c0cf0dc1032e0258941019605540a186d9031e10c40258339066e10ac2d7814b05e20c7c1908251056a06e434286a482971b640a181ad0295032e0a186d90296032c0c7415582861b640a5818f02b2032e17380cb02a9056607b86d90862012c19c833702de15bc4a085a08297033c0ad86d88293012c4a041438db2012c09ec14b0862012c36c8335027a25144a3838508e5033e0a18149183605ec19c83370db22fb4307804b0a5610bc1e984fb186a14d40ac82f9019d05ee0a18149059a1b6419c8337009614ac21783d3029f102429241498c821b640258339066e14ac217841707a5050e35686d9085e012c19c833717da14ac1e984090b52183c17382f314060c7c27d80d78566149205bc4950091021e17382f3056a0c7a025c04b010e15d42bc85c701ae02dc36886d906660cdc1e383b681c3098c5d240b78096021c2bc80b701af1b6419c83370a5610bc2154087810e012c36c8333066e035c16486d1187a1a0425484ab09461bcc1e383b70b8a170c2e885e901c21024205852503661baa070c6d9087e053c21880fb0cd6306c32740d7810e1b641998339066e14ac21785450b42170406b86cd187a0edc1e4867f087618a41318143174a03ec32540d78db20cdc19c842f0a5616842e080870666) (ReplayFast.packedGroup 6 0x254209fc13f06c50db615b8150834f069c3a0436183ea316a12ac549176904a617981288113151c044424d8a8e1332117c24d019a0952050cb29014107de0fb822e85270c04598425785e20a4a03fc08500fd031e2b681db0606095c063405f893a017a1afc2f10d150d3615c8538863f0ba433842a999b2335a01ac35f05520c7c1d3834d006a15240dd8920806b0d7c154831f074e0d34450890f0f62106c1b0880f08620bbc01a892100320b94254886086c30d7c1148921085e1ec41b6834c806b203c3d884a90a2a2184465823300690d7e154831f074e0d341e1835f0a9206ec48c435f869a0aa41e1831f11361eac20b835f101210c41b0844086bf0aa41e1831f0f56105c1a6822912320d661b48c30863f0d6418f834d05520d7c21c843b0a92152c3d8838912410d7e1ac831f069a22843d8880f083a0ddc1be851512420aec266435985520f1c18f834d083a0d6421c843b0a920d7c1c4838d12710e2620e850b0a2a0e2440d88d9056e042407d865686bf1a440dd87c086b3107415483c7063e0d341cd8359071a0a0440d8939115a0b9c00c863306bd0e6e20e83c70a1614541ac83890733206c46c8397882e332a1cac54903ab07543ad431f863e0d34114841d072a15242a5838d12590e56114841d11422484173842f01120dde1c6891e863f08a415483c7069a0c7c2a488af127212a41bb431f883a0f1c1ac838d115a0b9c18f85a9072715c414443598d221e1c254835884e70adc139439191e20f0c474434d91e20aa41e1834d11d20e3e20e838d89320dca1c5cc3d10990dce62285210a1e01221abc3c711fd0d36154834191fe0f1c47842a986820d5c2a482a9069a0dcc3f6838d0f190dce1a083570a960aa41a68373071a1f921b9c1bb0f150d5e1548341069a22343c087df08620dcc44b8545112a105c21f85e90ae20d5a1b9c51510fe0bdc0848365882e0862154c341069a0aa42a5854906ca0e2c1b9841707150dce1b2837310390e2e2a487c086cb0d941c5838d882e0dce2188372871706ec3df4389893214821b2c1bb10350aa647883410f420aa41b289010a8a10c447f838386a212a44264381882e10fa1b3cc3d10a90d9615487a105f6145420b8219021222fa154c34d06821e843fe82a9155e201c2a28805082e10fc2f4857106850aa61a687fd0f4203ec20b86230a1631140dd88050b2e1f3c255837b169e003c21f8523080e17ac15982a886bb0944620434186ce0d041ae836486cf0d044474357987a0d5a1a5c2e7159604fc5fa434186820d9c1ae834d069610c422183618be616bc1af434b86c220721a0c38106820d341ae8aaf0886179c01081cd06950d0e2548a6286830d74480416986860d040b44381869a1ffa1b3c35d06ce1e821bec431048200d4465435d86fa0e04218835d07061e1a1c3c099070b03c40004383870210c422185f30b5e0df41b8838309521dda1c1c37d070201b43df4381869a1f941be834d037614543b3881b0fe6090456385ad0bbe18aa083c431088617a42b885e715b213241448099059e08840bb810700010df628a834d06f61e8422185e715b222fc58f87fe86f710c43ff437584661dea18fc2ef063e0c8415b824117ce23621afc23918810d361a6822906be1524457834d06be15241148921069a0d7c114854906ea0dde015887086eb152c2a484a912710dce1b4843e86e30bbc1b9435f84520d341b888a106be24841bb886086bf0bbc1af437184520d341b8837506c90de661e876e86eb0dd41ac437785ca08cc36343758d060d844384373846627b21b8c229069a0a041b2835f89520d7a1b7c42f06db0da435043678f820b9c11c86c686cb1e1c4578361885e0d721afc35b06ba10bc49c824101f61b3a1aec36908850d6e3df862d0f810d66341877684e70b9c139434d91e20d344474357895220b21a6c7a1069a08a42548901109a0d56217835181361aca1a6c229069723fc1a4c62d12010d1e47b854511f10d163ac872b09661d6a126c84d046a093444a432d896623fa161c6c70eb5095612a8c05049220da050c44f001d02160508b9d01090a6614c8704810b02141bf80a0810b028436d8085058500ee01d834e859b12cc51542c3845e1cac3ad862d0eb108263ae83c70ea5080624e847f09be131a0d7cb1f1111031e6288200810b02845ce80a1035e10742558345066209940428bfb068a12ac1044085835e10740508421068a0cc413280c707ba02140fd81b48413128c0d98522835f02840d78345066106be0508265065a03241ed81f7035e14a4104849703e307c4292420984ca1b6c265852907b612ac1a3849b090628f45208a2714660d9428d41af83ee1b6c26582c3059a06bc4fe8a3d07de290410484170f0d06d64f9834912f206d453d4349839625aa196c0a1060a0cb41a2c2c901410ce62b18a1a866f10c42bd869c866b10543c1433388062e8c1ff41c987a20f2445240a1895202840e482d58e82152c3ac41c9814207240fb83db05aa0c9e47f83258a8a240216ac22905be02c20e4c0a10a92152c49c80a10a960f6c0fb822905be02040e442a987fa0c92050c4a901410a961e3862c849f105c3d340a1849e02841088c5c816303244e180b10ffd0a8601d83ac824f09dc28983090582049c5c0829f851a2f7459142998e72332c389429785da))))) (q (q (q (ReplayFast.packedGroup 6 0x15242a5875c824f021401a80a707ca311402481270a1e00241f784bd134214bc0ea43ef988a012428780090862266c27384e106e62684204852f046a10fa1f2c09b075b1c642a48722873b30fc01a43818e461514390420f841e0d2e16f8034841f083c01f81f7007e083c62e424f95aa2b645d786a9020a32ba107c03f010a029c107836b134a026c383420f807e00d4218820f0882110c5db8147034d083e01f8085014e00d42f385e90be62b6456a85710b5e2edc4d283a1186a2ebc27d8105069610c42f38ad9163e17a42b8811d197505360a685490a9620a20a6c8050a8a201a01fc035029a0b7c180803f0ffe152440e403f806a0b7c107824f06a20bc42a4854b007e21f21a8c2df08620e0442a890d078e0d421c0c4310a8a214c61e856f15b22c7c5d7838d1189093e16f824f06fb15242a58938849f0b7c218837d049e0f1c1c0424f849e0d5c21f437d8862179c56c8b1f06fa088c463437d8a8a2e5446280ad0321083e01a84a9041e152421882df06fa15bc56c8b1f1592236c1c6c1050739083e01a84a9041e0984218838c873b144c08e438d988a12940248417009e125421f83c109dd083e21882df0bce17a456c8571163e32ec1b38513175e041408e414d860200d40a6820f071a0e741b483ac873b298c2ec839c871b00d4180814d041e05541d18035060205341078155071a1a840aa85e90be615c42d7835b072f0aec051438d94c62abc2b885e90d41083e218820f072e0e340a38440871b179c2f485f315b215c42d7838c872f10c41cb83d5987223fa1cbc4310bce17a456c8571163e32ec18485e90ae2179c61e82770582259c28a8854841f10c435085e70bd217cc56c85710b5e0e3421885e715b22c7c2f4857102aa09841b38cbb0582083a0a6c035095205341cb83ad85be0e8c61c881a873b20141bd8c38872f0da40a683010ffd05362548301006a10c41cb8c39088223fc0a3c2e7029a18cc5fa856f028e196a1cbc5e70bd217cc56c85710b5e0e3421885e715b22c7c11188be829b2b2c1738633029a2fd21c6c34b15910df661e864910a90d965db803486032e7c01a42358bce17a456c8571163e0c02063c08d018d06be1e3881a80bf10bc3498530806b00d436d805e81c70f1c1e4872e80bf038c02f8035035e229c2a28397114906be071805f006a0f541b2878d11720f1c11a841703f2026c41c8263184e06bc3f643658a8a22b211ac2350e610cf661e83c314d906be218843f0bce2b645cb81ae81c700d436d80e2846b0f2404981f98d660e3426440e383f20f54071833d010a08d419a831f83b20c7a19ec1f901c61d6a19ac08510e1038e1be80e303f22482071c0350db60f540fc8035066a0cf451680e2867b0b246228263036e0cbc28782dd0a460a7c2418406866b0f540fc8035066a1f0417d836502122e4c46d4335878e24e214ecc3d0136163a0fcc05f0a8a07e41ea891e84db1b2c2be857108bd07e61ea81f9010a00d41368ba083f307e420e803507aa017c51685450f7e151440d83bb09f6144c46c83e503460ae4084829c83f3017c2a2803507aa0e74217852d09960f5c19e843f0bce17a42f58ad90ae20ff40fc8305066a060452083fb0a5e00220fcc7bf075a098c5cb83e510161fe407d81f887cb1b2c46c43e387860f2438d43d5872e00d21e9c3c90dfd0e5e62282c917420124274850f0a4507b635085d908bd017e02f87b100be00d41e981ed010a017c20b842f0e9e2f6c43041ed83da017c1e9803483db017c450805f072e07b42968486872f00d402f8269099e2e5c3d8880f072e232a1e9c6db12410f3e042871e874710bc40e439b81ca20e219ac3d71479017e01a805f07360e8c19a83c9151231aa1dec4a9065e0e7e16482dd12510cd601a83a308120df402f839f066a0bf461184fb07770b2429243a3806a0e6c02f837d07460f041e183c90e92133c1348b9707761ebc4068ccb11910eee13484cf0fc22ea425784ef092a311402443a3806a0df402f839b0746021405384450bd215c41de43a3899e09a41dd83a30f810f16254835a877709a45cb84cf088a17a42b885e715b212a4217810707761b2c1a8883e877b0f641dc809313710eee61e87d2866b105c19a439f882e10543d7439d882e1eb21cdc05f067a017c1ccc3d714890c0661e8846857b18b446c8301057a0e6a1c6c575084e171c1dd435b987a1f6a1a7c3c904110a8621784430bd215c40dc862d00961f2a0dccc3d0fb1038e3ed85971051017e1be803501c60f2420e82a100be06e437f42a183721a42083cc3d0eed038e1be8035083a038c1c6805f06b603341508b93069e041c3f2434f8c5a0e62150c39f0739017e24c83d504d202a4252845900be003c150834e873b22bc1ce8938873f098c254835b082e0e8a071c035083a0df4071838d810a0e341cf43b9987a1c7a1dbc3a113490e960498c028743024c04d8722873f029c26583db158626e41cf842f088617a41db857107410e7e457839f07490ede2f485710c5a0eb661e886e873f0e7c04a887c846b08d4121887c874b1c8c2cb875c874720746658b9711b5038e18280e2874330f4418439f89660e762cb8870873711142f389390bfa206a083c689020d0e264448ccb0fd90d6e1ad878686fb1b6c01a40e381c629121bbc3c707921c0a071c32f01c6) (ReplayFast.packedGroup 6 0x16c5c04021814a008451689008043019c0528021145a104c21684410bce2b545cd88bf085a104c22085e715aa23fc27a888f017e012c0c8884c80cf00d449980a5004200d421780a9120a0f1c025862d109e224412c830f017e05f40ed8067044902a60528021006a10bc0548931078e30e431685e90ae222a409e825d060a076c0f640a9885e24c41e3862d009613140728832814b008401a8cb7014a09242098441018e179c2f4880701522b642b88bf319960d9c0568191118d031e65b82670266031c3fd8235821a27aa063c413088217a42b88679007e08d41678389018e05c2133ccb7082611042f4857104ce03941ad4267807e099c02584c50735099e26288b8849332dc49e8907104630e402585e710ee2b641318b1f172e237a0a1cb1f1181029601a8021014a050c01a8cb7082606140d7843d0bce2b545cd82bd04922e7c3ee4249830a06bc26280e50541050e01a8b9f028507b605f8a0902f906365cd88be814b23ec0c287fe804300d40108bb7014a051e47d86730bd215c41c540a5828e02fc18781db031a02920a3c4a9028e19cc2f385e915b215c453183a906cd051e5f28146831b129c634804e830b0bfc33c4021806a00842678185120e19cc2f4857109520d9a0c2c021099e061433984130bce17a456a8571173630f4254883b105a3314160827709f60a7c2e541858042133c5f284a9028f1a842f48571027b30f44354021996e00840548147027a19cc20985e9071215c401f83c4827b105c09e40a9900e225c01f89068043008405486730bce17a456c8ad50ae20ea45cd8c3d09521f32054c021026602a4400869b118102a613481850fce0bf420b8ba916e612bc27d80a9084a0eea0c2c6a10bce17a456c85710d9630f425488408043051c01086730bce17a456c857107520d0a010c1471002224435085e70bd200842b88a13187a099c427414784d22e5a09ec8df1996208a01fc2fb0cf100d601f80350f6103be17982ed11a500d601f80ef03da0b9c01a81470a920b7c3a98417057604f20a3c03f03da04fc407818d04522482096c42f0d4103be01f803501de0b7c0a3854905ce105c324856f15b2092440a830f017e04b40c288d3020a0db2124c431163e2b241c688d2828f00d407782df007e0e741a388f9095210bc425841708be15c42f4843f071e0e42077c035028e02fc09681ed007e063416f80ee831b0dbc0f6414783da00fc407813f85ce10c417881470882063409f81ee83db0e7401f88f081df037446940ed91f2212c21781ec812b1d445e9886680cb1dd45eb86fc807f00d40328095078e0f2401f80ef05be03b41f7874282ab0f1c1ab81278a9224e2077c03f012a019401a815501da0e540d3403f812a00fc01a869f06ca07da04ac065007e03bc04a81270452083e107854b0a8a1ea2107c7c90a921e9a093c06501de025436d87bf0a8a1f0204ac06501de049c0768085006a0f6c16f83f1014e266c04a83e48357096405280470c1619920c1cc3d0aea159c5f44127806a00fc34f808501de019436d8127041e10bc35d412787020d543ad40ef806a055407787c101de0d9403285490f4103be01a803f01da0d9407781270356055418789010306092405685e2835705543ad412780ca0d942178549070503be1b280ed010a00d40aa887101da0214032803502aa0eb4217835080cb019407683d3007e08a403280ed010a03ba083c24b018903be3e086d7020d01960328229007d019603280ed03aa049c01f80ed00ca0d2c5f382e507921ce415b841712e9019609380ed076e019419a80ef066a0b943ae824b058503be12481bf127101961db812701da10bc17984430be616bc07781ab05ca01946648129056e1cea0d5c0ef024e10bc22185f30b5e03b41e781ab010a20fa1dbc0ed148a0e3c1ec412781da049c0fb83b701da021405381270b010ede0768085041e021421784430bd215c41dc412781da00d40938bb7034d0d2e1e483ce824f03b40428035014e049c1a5842f076d0d2e5558442841f0e840fc4127810a2edc42640ef97ce00fa076c03f0d3e00d206ec2ed01a5031617289f505ae0a7201fc0c5007e1d9a062c34b007e1f04062803f006a15242a280dd187e1e9a06ec0c50a9200fc1b287a0818b00fc06e8127018a0ddc21884430be616bc04286ff0eee03b43d040c5824e0374218803f006a03bc3d487c9078e30e458b85f3015a16bc33b877d032203143ce40ef807e037407785f30b5e0bfc093820f07e61ddc66487a087e717cc2d782ff0ef61e9c12289ec860330f43bd420f807e037407785e70be616bc0938035048e1e843ca85630145049e06e803f06020ddc06e830118b903be21886910885037601f836501ba02141e98431088617a42b88c3d0dea03443b940dd86ca00fc3e08035007e049c1e080dd095203bc2b7810681df098456c8ad50d522e545e080ad095e03bc29e84ee81bb00fc25480dd0eed049e2548431007e110c09385e882b30b9c0ff40dd85fe00d413081070f42026c63c80dd0add049e2b88106807f00d416f8127041e00fc042839d014e0fcc04983f5082e05644ce841d10190fd610785490ffd0fce38985490e19049e01a82df024d0fc61f888550a9621f21f8c5490a8a214a093c12708620d461e486ba824f083c01f8085006a0e74093835107df)) (q (ReplayFast.packedGroup 6 0x37409f80c70012034c45e40dd827e031c0048035119a03744794083827e031c00480350266042c041413f944a002a085c9eb01db043408587f0818f134c005408391e604fc408400b801224840058009010603b40638009006a246c465841305f214045b940c78012002c04180c701db15241a340c7818e104c041800902860c2c13b82c100b603b414f8a850ca5050e09b80f7030a19cc1b187fc818f00240634083945a002c00480351726050c04185451026234417f818c810700240c2867301061fc20a1c42f102224944668545163e2b642f386a082370f4438740c7806a246a005c00b001200d40638549124e104c17384a9026202ec4694117895204c2063c0350012002c06384130ce617a42b88acb06b2097a063c36f124d002e063842d0016002451688f9095204c442588bd028e117a06ac737012220f2063c00b001200d451688f280170024005809f0ff9002e00584130012042c2548131013e22f41ef88f905ee140408d409f895204ba005c035001223cc4088b93119a1aac2be85710952117c4314009806a002c00480c701aa152c08b8c1f09f6050c5b58649085a15bc2e9809f11b10556443802b1089050e00580350012031c0de41178012031c005854b006a035449881f909a6104c0d788d905ce042c1b640d5862e06a4216831702aa0a9a063c1bb095200d40058009022e104c2a480c70ae60ff409888db01f60adc64440c7987a21c205dc2b71559002611a803500120f1c0fc88fa801302ec11a8009006a2414429842d0826050a05dc235006a031c1e38c4f017623ea063c2350252002401a890500ce104c216890d0a560f7c07d80c70bd210fc0f684c9076a0ec406a4143987a15c42f48142846b28b40944143868210fa094c0090252289401a8143100a08d44004143801200d447f83c70862050c2098264828710c4627843f0bce2b642698142846b0f1c0fcc413017710b405d4129806a002c0048417196e08d41e381f9025205344148b9304ce0f7c063810d0a0217541fb4129806a002c0048417046a0f1c0fc826902522432134c03500160f1c0fc810b082e32dc0948b9311ca08be07d82f704d107e620b8cb7035208bc49e8b9305fe07e407d810904d30ae42bf4235996e08d405dc0bb087d099e3fc85450ff50996085843f043217a41678392846b32dc0d48b93087e179c56c81f90d5608be4108545104507e646e854511bd07761e48336801306ec004418d8a0210d2004c4a9006a00245168be503ba04c448084130a56031c2ea85e9087e063461e81ed8ade15cc2e883ae831b063441d41dd806a002451688fa831b14040868c20801312a401a8cb7025e240447d8131026600243f78a63028f1404086856f027b174c3cc40098826042c1d489e70afa15c465d85010012147415c89e282630b0413b8928825f0e7c5dd41298752031c2be40a98a02027e0868798803709143ec4013845e1c52005c01b0026002c01a809f16d6034c173886b187a15c42d4856511a9027e09f80d3102d006e01a800b002604a4033813f102d004e005809f00260f240668c5d019a006a04fc01307920334054842d082610fc2f48571013e04bc5318013019a02a420983c9085a10fc2f485710cf20b3c5aa412f80260f2425480cd18b9027e04f80cd014e0daa04fc0cd00160f2404f8c5c8027004c01a812f028d04b6109883a8253104c2168441017717a42e785710252179a01fc2f50279004e096812f001600d401f80f30e66104c665870d06262d0c4fc80130292318a01fc00b007e019e18980478956128c328403f801600d4099803f008e019c11a81310fdd011e12c83111932076c5278bab0176011c5fe863e80cf019c1e38904807f04cc47d8235007d04be512800a807f21fc01f87ee825b134c005412987be0a2426480fb031903960f08b3c80430c3c0f6400b81ca008401a81290016034e216841306d21102005c00b01a6237a094c933085a104c0e3844080b709dc18582e303ba077c02d40e580420394010812f0252104c61885e90ae2194c280812d187a20fa0a7c2e1051904b613b84130ca613ec1608bdd05162de42914129825e008401a81f9025216b42ef812c825309941728129056630f42b7857115aa17a45018c3109f6053a132c273108108ee07b8136825f008401a81f90476104c32985010e72104c3298501186212a42f985af05e62ea4257818504ca0d743fc812f110d099620986530a0230c425485e715aa13d446c423b8eaa12a4217823b0b5a177c124cc39126108ee11d83c712b218b4257824904b2187409f80a3056e1fd2124c273110508ee13988dc83f307e401041c7838e17a20fcc3970b52071e2b88183867604da072c19d0065008601080e51201056e01388fe80e304dc45f402180420394038413d8572056a038c035027a01c41d083c9030610b435941838792060c43b4071827a0f2403f842d082610fc2f6856706fe2e74049807101be094c11d88b8827b00d43aa8673085a104c2f385e90ae2173c61e8723027a08240fc83df01f60a240c6c3e905a6302a09ec41304ca04f41828972827b2e5c14c40e5804202a42178413088217a4063c5cf0ae2104c1ef80fb09922fb41d983e8815300d43aa807f038d02962f38ad50319020e35a85e680cf200404188c080b70b040cd8bdd009a) (q (ReplayFast.packedGroup 6 0xf2c20e83f904020f5c0da819514f229fc4bb851a805f012400a805b00a204ec6078b03095213640338099095603bc02081a3150229dc014c1fb03fa079454889a914c211a401781870b0e162459285ff09f2112427884f3036e2a4c66d851d091a00a45458a8701ce00ec154840f06a5028e5408c7d0359026646188e111c6151c04c40418082224a04cc8c3008331b41384015809200541318ba0802b0054028813b09b2012405184a9002a076c12c81530956010402884a3017a04ec10180cd0c0e0264461890b021203ec21b857f0812007c4e981b30665026609d809905ce04240a880f7050a05bc4f0856f161a047a0a8c10905ce274c0a84099919e238404c88e282a70714024411f84a224fa051c01500a204ec02484d90952057c05180bd9006209c05e85471049028e25480ef02761364303811f0146054a0afc13b094612ac26c805311ae14ec5a785210812057c40187e905ce1924575801c82bf04240a882e711f9054e4498909069a242a08fc8c3110a238412688e2802b0124111827700a204ec02482c1026e2f740cd829f0206128c00a804d0a462c1415740f585ce0222077c0ef04a208e445a40ef912608f448440bd9006219413840a385ce057a047c8b50a8e22da028c049095201243de80e10145013e5f080f50179001e17485a70b522b642b88b95175e31840b78051012e023c0034049823e2a2402780ef023e214409881bb10860b9c43d82b70c9215bc2e980a910e63114024849506e6102420e8af300ea2172077c11f013e013c08f81bb0262054c47a88cf01de05fa0a9c04f0332026c17481ab05f203ec0b9856f0ba602a4174809b023e03ec0b9857307fa129425081d3188a06cc02484950a461484159841d171e054c47641d383a6240a054c433015106ae09888d6809f047c3de8157123a013c47e4199823e06ec098892b11c6026c174819901f605cc2b78ad90356133c485899303a70adc5c741ab837604c447188270d2a2c7a0ccc11f037624ac3de8157009e242a0bfc2b705ca117c2b885a9048a0c6a08fc93502fe28b408f4195834622aa0c1c8b70346238a0bfc17f0276028c5dd82dd006105fe4368819023e2e7c0bf81830f7a06641368194833322dc2cb892a832b066446741839726047a0bfc11f060e0cbc4e4825d16a22c5208fc8fd023e24720afc31b054616a20a5c0fd0001051e07b814a800f03e4003411f926a21b418b80a304960b9414e82d7057607b2067c2bf0616033a078c07d083d013e05187bd01e209841658031094a0b74170827b0092013c1418226813b09d416c809c81e322ac3de80a3037604c449b811f10860b2c0e1856b10e6217462b8501067e0ad442181a301e1047e3de80a305ce06ec49b852b05de08cc0ec809b059607ac2c5859104ea155c13f828c81e32a945e48a788147028c48e402184b2076c01040d788461492051c8fd01ae1ef449a81470a5a03c408f815f0146088c0d540a385ce0acc12c81db0a8e0bcc05181d282bf14b408f88190406033404c40f1828e057c078817f00b632120bfc2e70a8e14ac3f481ab055a04dc40f80f715ce10cc1ef860f0ae2167c0b983b109b9057e128854705e603c4173831d0b4e206456f88d7115616642ca84b30346082c10682d9015a0a6c082817e81e303340784147926a0bcc2a3814704a2060c173815f063a0acc10b8c8482bf0b9c12885470b4e16a456a822d02be17bc4af892f11ae14045d9415f8b1a15c43eb809b03d205cc0ca80f702bd08b62b886030fae026c11d81728307051c10180cd0305085e13b8b3d0de2049422a414784d609442a3852d0986051a0f8c24513e9028e2d385a9133e15c411a409985ce151c179852b014616a40c5809883a7094419041838a8e041c17382f30cfa094419080990b520ad42b881831085032e065824e81e309442a382f3086e0b9c19080890b4e16a43478ad90ae22ebc0bc8c61070e2b2a04cc43705ce0bcc0518c7906be19742d3809901e22b640008178828f051c41a40d781ae23f2010c603004106ae15a87f681af24d410b80d7126d05f621081c0823f05f418780bf0232047c0d541c1838207c206bc0d7038b0c440e940d789a607143de881918da090c116850b08420b7406b4217926a085c117830d126d08be10b893705be134c117881881ff03fc080802483a72f2c29f84c103a5035e17388ab0482097c2b885a901ae0c6a12fcacb01ee1a62121c92f11ae084c2be8571008e0b2c11acacb05ba03dc146422f90da24bc0c288d6842f21b42cb88aa83f3108462282cb038206da0f6c24b186d066642185971109063625181b703a613da0c2c9fb1879051e0a38893020e22d20a3c5970d0624220a1c199004904fe09f83750f4d04fe12082370ee504f63bf85010f11007617782390039043606389a48217076c184827c81db03b43c082170ded03b612082430df1031e049809b0de902ee041800b001200d409f80c701ba104c26980ed0626307c27d810b0a960b9c05d88d0821722f40868047109630842ed845e81db0024041813f018e00d400584d301ba104c076810b0a960b9c1b688d08217002401a808301ba104c00584d301da10b445e822f0ff90376479854b1249034e39b83d111a1031e0dd800a8107020c00580dd085a031c0868c1f09f619cc09e85e6818f) (ReplayFast.packedGroup 6 0x8e44386771055000e51680230006223a027c42d008301045e940238092008a012c3010f6d008e0018023004a306c480804f013a033c26588bf11f623fc28085450966102c02f8ac5079a108c474409d920212a417e852b0596213417481d90ad623c4474839101360272012c0231836000c012890102b61d02012c0030049027619f83bf0b8217242b485930139016e0eb840b087e17a42b885c317a6212c3778848804b12a43a087b51099008e0018a2d00161e8200ec501078e0952001c01d0046034c02d80c5062615345a189f90172046407f8025000612da062c0cf1986038c05488a90816335421687a50bce2b5412880c481c7038c2a488ae81c70b2c2b58a5708e628c407180e70ae202fa073c3e71595038e451833f113902fe2f48cd480b7034c05d87850f1210b402d878d062606ec3c5854b0096011c3b7405b8f1210b42a482f3017e1e2c1e3804b18461dbc02d813c817f15243c480bf185a17a42b884a906f1034e0278034818b22e45cd8886817f105c20587888153152c2a488b88147028c1248924814710b44984055987a1de200ec01d0093019c0dd81b10155000e02a82cb0005007601180a306fa028c00e8049009e0bbc173893904820c842d685df124224cc2168c3880930bbc04180350f721f143e483c7085a0b9c1208b1c803b028c024801d05de0b2c11c82e7085e1b3c36387a501ee0e9c2048a36803b10bc173808900b6020c01a879b003a1f0a051c4a900930c5c05180a9017e152c2a48048817f02fc173804f018a21f44348877078e10b403b40c58d060dc4493804d0b5902fe21782e70112013c437842f05ce022417782331636102c49840a981521524438802b124102a605182cb14ae15ac62b8a310152218419f885881530bbc11983e70d9d028e18b80a30a9202a405ec00b041d02a605d80288147020c051407b856a2392027c421009e0404027812300f6058a051c7770d061ec2050cbd51969022e1378013142500de1e883c90f6d008e011807f006e022c254805b00ce1ca414b872507de1cc407180508117008c01b84a900b6019c17383ef00fe10b4045807701120822045c3ef00fe1cec3ae801d9736184c2d7801c806f008c03f8037085a12a402d80670392330c01f8cc3110e22e42808549184500de03f842d05de00fc01b407588161e9201bc07f0952016c0338037085a24b41e48cb5008315c42f48074806f0b9c11f85490d8e022c12d896d01a5008e0118317006e134400980410e560b2c177854b05ce1b3c19080f70b4e16a4148828d15aa15c413d84f518c202640558c1f0a12127423a804281330e843a94041806e008c02083d1062e1344009826f0a96026417386c7014102661658098814320e4140866c813302ac54e85a519020f72020c2ef0a960c5c01f866d004e10b4079822910e100de0118317008200dc39781310376070c14b87250e6203cc280854908162dca01bc041004600dc390802b0ea100de17382cb062e04c40dd81c30ad603cc01b8549075a00ac3a9403785de0c5c01b8233184a1c7438b83e300a31404611404180460104028408f8a920502028c317011e03cc216803b106e2f4c2b885e9039201d201dc42d05960c5c09881bb0ad6226401d854900d2229c44f809103a100ee661842d05ce19b458e8051007620aa047c1c304522f9c41b88b919861b4a020c041004501d6205843e809b177c66a40418082029c2a482cb047e0c5c02680f3085a0c7c02881bb04de219c049899680a321f4434856b07920e840e8885e809b152418b81c3045201261f88045805624b2020c31701160b9c567825b0b5a177c02080f30d7a21bc165856b10ad01060e1886e807f152c173845a80772e6c280860f04aa15c406d8c6080730b2c18582770242066c0ef804c806f10b42058b1a804700dc3c380370046134401c803b0dfa0ddc31680670e0900ee01c8067006e008c01387c08073008c2688317006e03b42a58c54806f008c2a58082804702ec3df8023005f1524014c1bb09521e343be802b0f71008e01486f709521bd401180c50df900a62548a19039a0f246384023847e2cd200ac049002a00a40ed8259004602fc1878c69044a122c0db4029802a01246138049002a014409d84a900b603bc26c8067013200bc014803b007200dc07d89d9008a2eb448589090966277201bc0490952005403380290072016c028813b09b2026401d802f01de07ec147827505ba06040828bb9006d00e60478892806f0264299803f0b3616ac65c890b121212cc07d84cb13b500a6017805100920054254805b02761364033809901de01040d1802916ce29dc5dc89de805312ac02d81fb01460a3c01482dd035900be0288049002a12a402d813b09b2019c04c80ef01ee303c581802f007600dc5398287007201164c980bc806f0124254801500b6019c028813b09b20264017803b181e2c0c07b80ef03e607ec01b8b5905d602f401cc8f51216242401c84b3112500e6485813b181e128c25584a90152240c62281b3036e028420e88ed00ea0cfc2fc8039008a2c8a050c5210906261a01cc403080e147c050803914bd02a605485d7025502f61738a35063500ee0c181a31126151c45a4037809207ec254801500ce016c028813b181e2c0c26c8099051631f413c818102062cbc09a80370382)))) (q (q (ReplayFast.packedGroup 6 0x9dc16084750515016e0418035026627ac08a879301a61e3a02ac7650ec61dac083875e804b00943d14047806a015407340118eca30f43af400d801a12a4007800d173a0194187804701790036007869f006a003c08d80c30182019405d811f001a083c651805a801b0c3c09884a5030200345918011033e0a3a02dc11f001e046c05d80c7006a030c032820f07b6016a08fc991001d046e55a800e821b020c01a80e70f8601a4083877880cb003c34f8037806e12a40078bb7006a03cc216808300c900de041803718b904063b88b9b0ef9019606380a7021a0192063c1cf0dfd00de1bb80370df9016e007830f1686281c0a480a71336031c200879e80a70b24080400f801e0b245dd833105ba31f45ee8470805f11442268516801f003c05d8053005e016a07ac4a902621e7c3b9898b01e9014e05d87a0804b1e3c56b87a8801f009400c842d07d6000c05d805b041e12ac06784d309461a4460b805318fe14ec00783ed087e179c56c80f50a961efa07ac76304261e3a02dc0030026006405d87a10ece102c02d4025803210b40098003004a03d417d80bb081604fc10787a5041e1e9c16687a881eb10b405d876d0ec603d43b541198f262b5c3dc4025803210b41f580130006134c05d813302320bec08d817713d615f42b880250a961e7c2cb8772823704543c987710b2e1e6a08cc7650ec600ac3af40198006006404d811900fe098c5d2831701ce04a43dd4119825e0062087c0b90e9904265ec8c3c82070a942cb872281e3041407841018662098c09740fd8ea215143a940fb8862326c2be857117a6025401388688137006401a82c702fa04ba016c81d0966206a00cc013000600b404d88fb01f603f408082cb05de12a40dd856b005621dc42d82e70a920062080c0090f7503f6254802b0fa903ee04d891a81cf02ec3d940c5859612a42b5884f018a23aa06ec0830f65026e0168081838600d2022c4150fa1010e1b887d2805b004c001808101ce00b40d4890501ba00ac43a80cf059602ec3e1402d806a03ec17d8421059631140fc802d007614a44e4831507e211b402181d9093e0b8c13a809b0a92011204dc8f7121a026c29582e9043e05c207dc2cb00760532073c54b11f600d416585450a9607e401d88550b2e0d1a040c08101ce24c2077c0830f85039e0408013000603bc07980fb01fa0b2c12082fb08620b9c03686cf0f4a0c841e383cd01ee10242d380e7122103f604187b3078e01b207dc8f300d20f1c16585970c5a213c067890681df200440880d705960f1c12082ef0b2e32743ea80cf196d035e041876881932b646238ac88103004c00180d711fe206c01a84210596020403f82ef047203b2040c81b006a0b2c01d84210101006620a801881030bbc04080c901db0b9c367854f064203dc1d385a701cf01f456c8a1502cd0326119886e8103301413784cb0192270450680810689035e009800301ae039c2188035059600ec173806d01120f1c49040e9888630e408d40e781c600d4165824105de00ec1d18c9c81c70f1c40740d780260d0401a82cb00760d22054c3d101d101a604187a280b70bec21882390f4900a6014824104661f62014c805046e1f3a009c0290026008e0bd812e802700a4001801300460b2c25480cf00b602a444a8545112d016e034888f0596033c25480d7115a14ac17382f10862033407185e70bd22b642b8818b159205e402d8aca81c730e445040d79172229c069c3c704a2153a067c04709560b74251818d00a6148c23f853a80d312a43ef87eb0fc60b9c1e380690fda02fe12886c680d30b2c2698ae51445008e00180290fca008c009405b98c203f41c2402388620b2c011805b037615ac03480bf0a92033a05fc88d018a222a02dc2cb00b6152c0548837114a134c01d8c3d02aa27ec458405b859620b444a888d0a8a30f444b856f09a600ec56c8c42804710c41658023038604c40dd856b1962016c0678ad7017e20ac52d8880819f20e4453889f018b026c05cc3c303a1016e45188b3106600144414023819a04ec447805b004602e401680c5106e229444388b9000b026c002402d88420b2c13b864d0a260b145ee828b005a149a062c2e708620314417882b107207fc61c40c585e219dc08385a70d0e229c04e888080470bc466a81c7004502e617888b3116220cc34686770b4e0274003408f856a2c9a02dc2f10596134c01d805b0047102c66a81ef0be60454011405b916220cc08388a28077108460c4013802600a400184a9007601fc21682cb00b612ac251808f0a9622b2047c727112a223410885450126074444b888b00a6035a02dc07f085a031402d82f1081609443d2405b80fe1c9c4468cd50126179c2f48ad90ae202e411d816c807701fc3ef87090952102c17387e30fd62d542ec8144802700a4001808f0862004c06782cb037615ac01d87270a921cc201dc1c301e6134401d805a819f029c4d283a5111a03443944013802609bc0538997074a20bc0488728811f1f7c3848b4d0f96023c3f681bb0fd61f8c2a581be818b2254068872e817301fc10980850e5a034443f409d88622b642b18ac902f231e432e810f0295008e2d78022805300a404e80bb0172027c3c540b9859215145df878c8053027405d87810a961524014878a813b020c3c34023804621fa02fc1151579) (q (ReplayFast.packedGroup 6 0x1a658b8965040e256202dc8a10112248202ac0d9175d014665d88bc808b0e2c478404387a20b9c0f14029973623ea012c5230b4a14ea000c0010032102c0978029004a000400c842d0006004c22085e90be615c42d7837114f900a60008013004a000c0218a250f9e0bbc00c842d037600a403a4043804a000400c800300261f6c02287cf19aa17cc2d78042808b011401280010032000c009800502ae1f6420582cc808b0094000800300a201143ed81bb011501160008013004a000c02887cf05de2d3438380050596006421680270fb215ac02287a480a3009400080030e0e014451287da80a3009400282cb000200640018013004e1f642058cc509f60182012c0010032004c097802508160bec21681ef088204542f485f30ae216bc1b88c8b01ee01c2012c0010032102c000801305f60014165801903de045401281bb00c204c427d8cc5108d00960008019085a11042f485710bce2b6400982fb03de0454097805109a604dc07b8acb10a60b34012405187d620f442280d300b500f6292852908da169458a803d09d20ef201ec9c9095a117424f82930a2d00be52d8736802305ac0b08409147d003646382f7022a1b02003c5e715b2084c45f4001800201a400381bb0105001e00282cb001a10240008007038606942b5840b10b5001e0068001000e102c4354007800a02f42188001000e2134008802f107e0b9c101806b0b4e023a017c87d187221a2008c2f1000a10c42f385e915b215c40bb8acb020a051a006c4310002001400682cb038604c40dd806109f611042f38ad915aa30d443b8213108d003621880010022001422085e70bd217cc56c85710b5e0b2c04180bd001a0b9c1688ac915960144056810501ee08c4146814f05ba267c1158225108e122c5ff821302ce108443b400d800a02f40418431088217a42e185e715b20004017803d1076211c422866f10822bc417f8b7317522ebc5ca81110e2e003441e84fd09fe12c408983d1015e05a41df403d85962b641098877109e158c57880a70eaa063c4d7402f800a02f404184310882179c000802f10aa20ec0028421059610c422083390bcd00be2108af1014e26f461d801b874221a2000c01b00220004002802f007a102416580610a52120426f84e90dca24a201ec011000a0b2c0e181bb00c232dc27d84410ca617a452d8814805f001401e802f0816070c400402f800a00f43fe837b0211006e0088001000a020c05e801b005d012e20588208037095c0258813003627d2025c107101d00be00080110106001c4028aaf00961ff2003cad1000900060008005000e0b2c0e181310376018427d802f094201542048529032624a202ac4310882194c2f385e915b215c461e88d30426249a003c005000200f4218800705fe0b2c0e1806109f62dcc20580c500a901862918c7f016d001e00081bb000a00f4003840b0386241a003c005007a031a000c0010106001405e82cb040604ec0308097081624e404e8006817b0b2c0238136800f0bc417286a3000e0914190409d8a56001416582f105ca01ac2b785a71982322c5fa832103ce03dc14682750b460b6c3098583186a0a54564406b81a20bc404e818900d5025e00282cb05ca10c422089d105a217a411880ad0ae2322c07b828d0522053c16e827b04560eac112406185e210c41258cc90f4a1b3c2d3840901ee0322000c0830862001400084090816018405e809715e223dc61e85710bd20f5205ec43117a62f5c2b783c9125a30ec49240978eba1d443aa81a1187901860028431009601843a78af111e10006174843117b611042f485711982322c61e809701f210c422085e715b217a41018005017a2bc4063852b05fe062c00040c7886211042f48571004902f63a9861f0001020e1888005059615042d2852908460e9c1cc406980221f4a02dc12d109d00f6163803c80ab102c479405184ae0c82000cbaf00022e52023c277024a039407f401f88620e8a008c69f000a0b2c008854d0186030407f82910aa602ac2608af8802300140088277057e04944a681e101fe0a32008c011000a0b2c02381f703aa069c179856b1446007c15a8214808f00141658c5d0ad6086a012c36711f1007e1e4866d10c10046002830f174d003604980d4800b003c00280bb008e00140078223000a12a4002800f002202ec00681c5006a0154028805b004a007c08a8ad7157a0f1c3e4405180aa1d943b5876d0ec61d841e382f300a1015601a8cb701ae1ecc034879701de1f140ac8c38806f00dc05d8005001e011e5ce84a9038a083a00fc0d30f3500460028b9d001d00160078055179a001402a80bb006a00340078bb70262004400f80f50a921ee43be81850f39007e3e285490f4500463b685490ec5001602a800f179a015405d8035001a003c5db80050eda1ea43e280bd05e207bc08a81310f3900160068055017600d4008800f176e007c09880350106016c2058779000a1e5a008c035001a32dc22085e90ae2179c56a80bb001e011c00882ff03de30d408284fb023a016c61e8100817b102c0cb408388161da2032cbb7001d01560078c3f00aa02ec3df80bb0a961e8202dc083006a046406e40558106003c0068c3f00aa016c3db87a70ef60bc40f8405b801a003c61f808300aa043402d827705821bc4007800d187e0434041805500b6) (ReplayFast.packedGroup 6 0x1c01087128033004c00c801f000e1a7456c85e719a9007e00f80070032002c3ae8ad70e76001415f862700260bec3a88cd508160f7c2f48cc514562fdc0f785cf09fa13fc25a80b5016604440b4820507d1007e00980070152001c00c80130862008400582090032004c17d8007081607bc08a873d020a0004036801f0556114c2478507036d00865d8804d0c21007e00587450e861cfc15287268017001c005401b857e039402382770c1a04940a1400b8002026c00240078016001c1be801f00160c9c003c00501360b2c0128503000e000c055854d0b4a016406180c10a5211d407f86ae800f001c00f801b0a96002c00282cb007603cc216809b004600b200dc01f003600840e2884c80430084005801f000600aa00dc00703ca029c0058021006a02444a4400b803e001c0dd84a90016152401b82cb038615ac079842d0052006c43480b910bd00a600381bb001615240178037059615ac1b0801f038600a2005c4a90376002c00f80310036212c0298855059610bc2b580b9109100c601781bb003e001c01b82cb038615ac0798be503ae0102017c1bb003e001c254808f00960b2c0e1856b01e610b4010854901320142010c01f0041008e0038431004600c401780450a96152401b892d05960f2465a803d012615d42b880bd0b8e17a41df843f00f60f8450f4045804600c400f8326807b004c02d8018806b007c10840318062008c00381f68063008c003802f006e00c42a5809b014e01144a44031800e00bc01b8023003e026c05383db13360244032402f8046007c01a4029809e03ca011c01f000e06ec0148023006e0b2c2b581d70a9207d2011c029087606ec00f8007022e00dc02481c3059603cc03084fb004500a60dd8431003e001c01780370952045c0e182cb014e03cc018801b1332266c27584e7132e14a418c8409005210fa018c431008100be0dd801f000e12a408b83ad0016012402582f7038603cc205802e80470bdc033401f813e28940188023145a007a018c09f000e07dc04f800700d200dc03881750592289405e803108420c0c1958231014e00f42a2892101260f6c4d6887101262f4c194857503960c8a01ec03d014e0f6c48f8093136a21bc5e985750b8e01aa01ec431087e17a42b885c3014e02544a7809312a60efa018c03104f62724164803d0a2e108c604852280e3001c0348037144a027c04b801302f60b2401e80fb08120772034c069000e2b4401b4069800e027c512803701fa10c404b801302f600dc164803d020610242118721067a1d2a033c115043900be218843f043217a408a802e80a712a4029401b800e0eb4032854900350196049884a80b7102c19b40538ee615243be4051821e1d4a025c0070df215243824049800e1cf42a48732808b024c0488866806b001c16a402b800e23fc1e883db01150086003874080130f441e48812800f014c0108009000e0df2010c009064e001e010800705be0062010c007001206f40104009810200ac0048549000e24ca004c02b000e00240e18be5018a23ca004c035001100ae5e6802a80131e8c00488f28057001c00c402191f6001e0038b9f005600842a5832480430084015812711fd00ae0028007062200840e28b1305962f2c2d280590a5211d42118291074e0f5c0ae8954800f014c007802b00420df4003402b800e152c0108013013621bc015891e805b012c40981af14da06e2003c02d0a8a2404269802100920fac3ff80b70682001a016c8ff004300840ab8064804300140dd802d0a9212a4165856b004100b62548005059615ac48c8411123210b4490833d10e10086216839108160082003c42d000e10fa014c5e70bd22b642b8821300a10086022843e803f002c59d876b0012204a006c00101c2016c00f802101620d04000802d038a00a411182cb117e00340788abc8053016c211801f0862008405883410886179c56a8001005a096412388bf019600a202dc001005a07140108901003e10c401080b10682110c2f38ad515b20004016825905fe308c3548baf048e13ec1588105117e2dec014402d8042016c016890080b7008400f800109520bfc0574021804200b604d800080430004010805b00fa007c211825905e2020c159843100ce110c25482f101da094401640678bce17a456c857115922b2c08280f700e1016e010801f0002076c12c843109520f5c1d38b17088602b42f481910ae23184565808d01ee03ac03c87471401008600f8097000212a4173806900b60bc40108231064216b42ef8cd5014500861d3842307820bc4033802080e301f4655406985ce02c4009806900da24e202dc3c700b5019e17882e708620acc50e8bd118f100b61d3807d05e2000412c8083056a088c46c402181da08e4009401f8002007c01087ff0162007c173800100420714407881b103a06bc05f401f8162007c03387ff005a10b400c402d85ce1f9440d80e300ed007e058800100e21ffc173801f0fca00b440e808912b206bc40940b7881623ea058c4a9000102be1a08b11065a223a04ec3c71845016e218805a80cf019c000409b8596033a023c2bf008d025e1f5809a801704ec005408f827602ea045c0cd0161020e17386a680ef152c03b40758a96116a038c02100050036006890680d70f841df40558c1e15f42f48055088101162f485710089))) (q (ReplayFast.packedGroup 4 0x10b4005873d11ca0f4405088d28023001c00080050006076c0068009061e00e4007842d02ea002c3a2890d07a2326447c8c53088617a42f685710ace253c07b82cb192e0a4402b825301be01bc03988ef0846059c2388a088013001c00084a90022001400d8013001e10b400c82f3003a00fc00488d90a02095200ec007000a003400d80190026003c385870f003a1c4200cc013000a003c003800d0002000c0ba801f0e19004600380050026003c56b801b11b20044002800f000e2b5c006804301a61cda008c005001e004c00c857105fe001c56b8001000605d4006801b010a008445e894f04220b2c07b8b1104420a3400884af015a09e4031805d0272001c0008005192e0034001828d00220594031805d0c11006e00280070002006c0014013800e00042548005001e10b4003800d0002000c0ba800b002620543898829100e06740744013800a003c003800d0002000c0ba800b0036008c009874480470014003800d001603443ae80d30ea5006e085801a80431ccc56b870c803f002c00387fd197e2c3c01940138016001c47c88c70792017a007c0070002003403f40038006004c003800d001d0066218800700a9004e00980070161004e00c881b0016007c00c8013004e207200fc007003e01fc000401f8032002c65987110e12) (q (ReplayFast.packedGroup 3 0x5a001c7570003001c00084a90016000c1798005001e001c173800d00122e6c280860f0c26308c2b885af18c2036c19040098016000c0068043000e0004002800900722362006c0030016001c002800f001a2e6c30985af010d003600280070002003400480390e71000e008800b000e00040028003001200e4007842d02ea084405284428023002c0038001000a000c00680090072003c0ba87430e660be4280809d0e7d002e008801305da0b9c002800f085a001c006800b003201d4496834f014100660058007000a004400982ed05ce003c216800d0eba08241288b1c802700440038001000a00340048039001e) (ReplayFast.packedGroup 0 0x50006000400a40058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20627 : (runProg 6 (evenMask 217) (s20627,get4 s20627 0) p20627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h84 h90 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u90 Z1533 90) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u90 Z2985 90) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s20627 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1142 u94 94),(R (R Z7423 u16 16) u80 80),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R (R Z2237 u105 105) u111 111),Z3854⟩,⟨⟨(R Z190 u84 84),(R Z5523 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z1335 90),(R Z7587 u128 128),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2603 113),Z4367⟩,⟨⟨(R u90 Z499 90),(R (R Z5731 u39 39) u103 103),(R u90 Z499 90),(R u90 Z499 90)⟩,(R u93 Z1580 93),Z3018,Z4745⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z6848,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z1834,Z3464,Z4968⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1191,(R (R Z7442 u16 16) u80 80),Z1191,Z1191⟩,(R u124 Z2278 124),(R Z4015 u102 102)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5551 u39 39) u102 102) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1388,(R Z7672 u128 128),Z1388,Z1388⟩,(R u126 (R u118 Z2762 118) 126),(R Z4496 u112 112)⟩,⟨⟨Z544,(R (R (R Z5795 u39 39) u102 102) u103 103),Z544,Z544⟩,(R Z1630 u16 16),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4809⟩,⟨⟨Z936,(R (R Z6942 u16 16) u80 80),Z936,Z936⟩,Z1863,Z3595,(R (R Z5004 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1210,(R (R Z7464 u16 16) u80 80),Z1210,Z1210⟩,(R (R Z2458 u16 16) u46 46),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z340,Z5657,Z340,Z340⟩,⟨(R u124 (R u90 Z1443 90) 124),(R Z7802 u128 128),(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,Z2828,Z4568⟩,⟨⟨Z569,(R (R (R Z6347 u16 16) u80 80) u128 128),Z569,Z569⟩,(R u42 Z1729 42),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨(R u20 Z998 20),(R (R Z7070 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,Z2030,Z3671,(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1237,(R Z7500 u128 128),Z1237,Z1237⟩,(R u113 Z2521 113),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z385,(R Z5698 u112 112),Z385,Z385⟩,(R u93 Z1493 93),(R u118 Z2869 118),(R (R Z4647 u39 39) u103 103)⟩,⟨⟨(R Z612 u80 80),Z6795,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1818,Z3359,Z4925⟩,⟨⟨(R u93 Z1082 93),(R (R Z7295 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u42 Z2150 42),Z3737,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5269 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z7427 u16 16) u80 80),Z1167,Z1167⟩,Z2242,Z3875⟩,⟨⟨Z194,Z5531,Z194,Z194⟩,⟨(R (R u90 Z1354 90) u94 94),Z7605,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u113 Z2613 113),(R (R Z4389 u39 39) u103 103)⟩,⟨⟨Z518,(R Z5743 u112 112),Z518,Z518⟩,(R u93 Z1590 93),(R u124 Z3030 124),Z4770⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6868 u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1848,Z3493,Z4973⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5309,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R (R Z7446 u16 16) u80 80),Z1197,Z1197⟩,(R u45 Z2306 45),Z4035⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5560 u39 39) u103 103),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1403,Z7733,Z1403,Z1403⟩,(R u126 (R u118 Z2775 118) 126),Z4516⟩,⟨⟨Z550,(R (R Z5807 u102 102) u112 112),Z550,Z550⟩,(R (R Z1653 u80 80) u94 94),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4817 u102 102)⟩,⟨⟨(R Z984 u84 84),(R Z6970 u128 128),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1867,Z3615,Z5011⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1215,(R (R Z7472 u16 16) u80 80),Z1215,Z1215⟩,(R u49 Z2496 49),(R Z4104 u112 112)⟩,⟨⟨(R Z350 u103 103),Z5671,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u124 (R u90 Z1452 90) 124),(R Z2836 u103 103),(R Z4599 u102 102)⟩,⟨⟨Z579,(R (R Z6716 u16 16) u80 80),Z579,Z579⟩,(R (R Z1760 u102 102) u106 106),Z3274,(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2045,Z3679,Z5053⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5480 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R Z7530 u128 128),Z1247,Z1247⟩,(R u49 Z2531 49),Z4240⟩,⟨⟨(R Z401 u80 80),(R (R Z5709 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u29 (R u14 Z1508 14) 29),(R u118 Z2879 118),Z4680⟩,⟨⟨(R Z616 u80 80),Z6808,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1822,Z3427,Z4931⟩,⟨⟨(R Z1118 u54 54),(R (R Z7305 u16 16) u80 80),(R Z1118 u54 54),(R Z1118 u54 54)⟩,(R (R u42 Z2158 42) u46 46),Z3759,(R Z5230 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5279 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z7432 u16 16) u80 80),Z1175,Z1175⟩,Z2247,Z3885⟩,⟨⟨(R u14 Z261 14),Z5536,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R u90 Z1359 90) u94 94) u122 122),(R (R Z7631 u122 122) u128 128),(R (R (R u90 Z1359 90) u94 94) u122 122),(R (R (R u90 Z1359 90) u94 94) u122 122)⟩,(R u113 Z2617 113),(R Z4404 u112 112)⟩,⟨⟨Z525,(R Z5755 u102 102),Z525,Z525⟩,(R u93 Z1594 93),(R u124 Z3034 124),Z4780⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6917 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1854,Z3533,Z4992⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5423 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1201,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1201,Z1201⟩,(R u45 Z2386 45),Z4063⟩,⟨⟨Z308,Z5573,Z308,Z308⟩,⟨Z1411,(R Z7747 u128 128),Z1411,Z1411⟩,Z2789,Z4531⟩,⟨⟨Z560,(R (R Z5824 u39 39) u103 103),Z560,Z560⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z3232,Z4825⟩,⟨⟨(R u20 Z990 20),Z7010,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1928,Z3620,(R (R (R Z5021 u39 39) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5459 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1219 20),(R (R Z7484 u16 16) u80 80),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u113 Z2508 113),Z4120⟩,⟨⟨Z356,(R Z5676 u102 102),Z356,Z356⟩,(R u29 Z1470 29),Z2840,(R Z4619 u102 102)⟩,⟨⟨(R Z588 u16 16),(R (R Z6783 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1765,Z3325,(R Z4872 u102 102)⟩,⟨⟨(R u20 Z1006 20),(R (R Z7195 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2050,Z3710,Z5212⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5487 u39 39) u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1252 u84 84),(R Z7556 u128 128),(R Z1252 u84 84),(R Z1252 u84 84)⟩,(R u113 Z2552 113),Z4328⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1556 29),Z2893,(R Z4696 u112 112)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z6817 u128 128),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,Z1826,Z3452,Z4954⟩,⟨⟨Z1122,(R (R Z7400 u16 16) u80 80),Z1122,Z1122⟩,Z2199,Z3763,(R Z5249 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5287 u39 39) u103 103) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R (R Z7436 u16 16) u80 80),Z1181,Z1181⟩,(R u42 Z2257 42),Z3992⟩,⟨⟨(R u14 Z265 14),(R Z5542 u102 102),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1376,(R Z7659 u128 128),Z1376,Z1376⟩,(R u124 Z2671 124),Z4472⟩,⟨⟨Z539,(R (R Z5767 u39 39) u103 103),Z539,Z539⟩,Z1624,(R u124 Z3086 124),Z4802⟩,⟨⟨(R u90 Z926 90),(R (R Z6935 u16 16) u80 80),(R u90 Z926 90),(R u90 Z926 90)⟩,Z1859,Z3572,(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1206 20),(R (R Z7459 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2443,Z4080⟩,⟨⟨Z328,Z5583,Z328,Z328⟩,⟨(R u20 Z1421 20),Z7770,(R u20 Z1421 20),(R u20 Z1421 20)⟩,Z2817,Z4551⟩,⟨⟨Z564,(R (R Z5834 u39 39) u103 103),Z564,Z564⟩,(R u49 (R u1 Z1679 1) 49),Z3237,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨(R u20 Z994 20),(R Z7015 u128 128),(R u20 Z994 20),(R u20 Z994 20)⟩,(R Z1946 u46 46),Z3644,(R Z5028 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5465 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1230,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1230,Z1230⟩,(R u113 Z2512 113),Z4211⟩,⟨⟨Z366,(R (R Z5683 u39 39) u103 103),Z366,Z366⟩,(R u29 Z1477 29),Z2857,(R (R (R Z4631 u39 39) u103 103) u112 112)⟩,⟨⟨Z600,(R (R Z6787 u16 16) u80 80),Z600,Z600⟩,Z1789,Z3339,(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R u29 Z1044 29),Z7215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z2078 u102 102) u103 103) u112 112),Z3722,Z5218⟩⟩,⟨⟨⟨Z172,(R Z5499 u112 112),Z172,Z172⟩,⟨(R u93 (R u90 Z1286 90) 93),Z7578,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u49 Z2578 49),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u42 (R u14 Z466 14) 42),(R Z5724 u102 102),(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,(R u29 Z1566 29),(R (R (R Z2968 u26 26) u60 60) u62 62),Z4740⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6831,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1830,Z3458,Z4960⟩,⟨⟨Z1133,(R (R Z7411 u16 16) u80 80),Z1133,Z1133⟩,Z2224,Z3823,Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5263 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z7424 u16 16) u80 80),Z1148,Z1148⟩,(R (R Z2238 u105 105) u111 111),Z3861⟩,⟨⟨(R Z191 u84 84),Z5526,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u90 Z1336 90),Z7590,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2604 113),Z4376⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5738 u112 112),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,(R u93 Z1581 93),(R u124 Z3026 124),Z4747⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z6855 u128 128),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z1836,Z3465,Z4969⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1192,Z1192⟩,(R u124 Z2288 124),(R (R Z4020 u39 39) u103 103)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5553 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1391,Z7690,Z1391,Z1391⟩,(R u126 (R u118 Z2769 118) 126),Z4497⟩,⟨⟨Z545,(R (R Z5802 u102 102) u112 112),Z545,Z545⟩,(R Z1631 u16 16),(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4812⟩,⟨⟨(R u20 Z941 20),(R (R Z6944 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1864,Z3596,Z5006⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5449 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1211,(R (R Z7466 u16 16) u80 80),Z1211,Z1211⟩,(R (R Z2459 u16 16) u46 46),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z343,(R Z5658 u112 112),Z343,Z343⟩,⟨(R u124 Z1446 124),(R Z7814 u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2831,Z4588⟩,⟨⟨Z573,(R Z6567 u128 128),Z573,Z573⟩,(R u42 Z1730 42),(R (R Z3263 u111 111) u125 125),Z4855⟩,⟨⟨(R u20 Z999 20),(R (R Z7074 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,Z2041,Z3672,Z5043⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5475 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1241,Z7516,Z1241,Z1241⟩,(R u49 Z2524 49),Z4231⟩,⟨⟨Z389,(R Z5701 u112 112),Z389,Z389⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z2872,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨(R Z613 u80 80),Z6800,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1819,Z3385,Z4926⟩,⟨⟨Z1091,(R (R Z7296 u16 16) u80 80),Z1091,Z1091⟩,(R u42 Z2151 42),Z3741,(R Z5226 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5273,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1170,(R (R Z7428 u16 16) u80 80),Z1170,Z1170⟩,(R u42 Z2243 42),Z3880⟩,⟨⟨(R u1 Z195 1),Z5532,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u90 Z1355 90) u94 94) u122 122),(R Z7617 u128 128),(R (R (R u90 Z1355 90) u94 94) u122 122),(R (R (R u90 Z1355 90) u94 94) u122 122)⟩,(R u113 Z2614 113),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z519,(R Z5746 u112 112),Z519,Z519⟩,(R u93 Z1591 93),(R u124 Z3031 124),Z4772⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6873 u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1850,Z3527,Z4975⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5419,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1198,(R (R Z7447 u16 16) u80 80),Z1198,Z1198⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z4036⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R Z5561 u39 39) u103 103) u112 112),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1407,(R Z7740 u128 128),Z1407,Z1407⟩,(R u126 (R u118 Z2778 118) 126),(R Z4520 u102 102)⟩,⟨⟨Z555,(R (R Z5810 u102 102) u112 112),Z555,Z555⟩,(R (R Z1654 u94 94) u128 128),(R u45 (R u29 Z3121 29) 45),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R Z985 u84 84),Z6974,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1868,Z3616,(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5455 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1216,(R (R (R Z7473 u16 16) u80 80) u128 128),Z1216,Z1216⟩,(R u49 Z2505 49),Z4107⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5672 u39 39) u102 102) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u124 (R u90 Z1455 90) 124),(R Z2837 u103 103),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z580,(R (R Z6779 u16 16) u80 80),Z580,Z580⟩,(R Z1761 u102 102),Z3284,Z4864⟩,⟨⟨(R u20 Z1003 20),(R (R Z7173 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2046,Z3689,Z5208⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5482 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1249 u84 84),Z7532,(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u49 Z2532 49),Z4251⟩,⟨⟨Z402,Z5711,Z402,Z402⟩,Z1553,(R u118 Z2882 118),Z4691⟩,⟨⟨(R Z617 u80 80),Z6810,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1823,Z3433,Z4933⟩,⟨⟨(R Z1119 u54 54),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z1119 u54 54),(R Z1119 u54 54)⟩,Z2189,Z3760,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5281 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R (R (R Z7433 u16 16) u80 80) u128 128),Z1177,Z1177⟩,Z2249,Z3886⟩,⟨⟨(R u14 Z262 14),(R Z5537 u112 112),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1368,(R Z7632 u128 128),Z1368,Z1368⟩,(R Z2649 u60 60),Z4408⟩,⟨⟨Z530,(R Z5757 u102 102),Z530,Z530⟩,(R u93 Z1595 93),(R u124 Z3035 124),Z4783⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1856,Z3534,(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,(R (R Z7453 u16 16) u80 80),Z1203,Z1203⟩,(R u45 Z2394 45),Z4064⟩,⟨⟨Z314,Z5576,Z314,Z314⟩,⟨Z1413,Z7748,Z1413,Z1413⟩,Z2796,Z4532⟩,⟨⟨Z561,(R (R Z5827 u39 39) u103 103),Z561,Z561⟩,(R u49 (R u1 Z1669 1) 49),Z3233,Z4838⟩,⟨⟨(R u20 Z991 20),Z7012,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1931,Z3632,(R Z5023 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1220 20),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u113 Z2509 113),Z4200⟩,⟨⟨Z357,(R Z5679 u102 102),Z357,Z357⟩,(R u29 Z1472 29),Z2845,(R Z4620 u102 102)⟩,⟨⟨(R Z591 u16 16),(R (R Z6784 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1786 u39 39),Z3333,(R Z4875 u102 102)⟩,⟨⟨(R u20 Z1007 20),(R (R (R Z7199 u16 16) u80 80) u122 122),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R Z2053 u39 39),Z3716,(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5494 u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1253 u84 84),Z7567,(R Z1253 u84 84),(R Z1253 u84 84)⟩,(R u118 (R u113 Z2554 113) 118),Z4332⟩,⟨⟨(R u65 Z434 65),(R Z5719 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1557 29),(R u49 Z2895 49),Z4719⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z6828 u128 128),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,Z1827,Z3454,Z4955⟩,⟨⟨(R u118 Z1125 118),(R (R Z7403 u16 16) u80 80),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2210,Z3764,(R (R Z5250 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5288 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R (R Z7437 u16 16) u80 80),Z1182,Z1182⟩,Z2260,Z4007⟩,⟨⟨(R u14 Z267 14),(R (R Z5543 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1381,Z7660,Z1381,Z1381⟩,(R Z2677 u84 84),Z4476⟩,⟨⟨Z541,(R (R (R Z5790 u39 39) u102 102) u103 103),Z541,Z541⟩,(R Z1627 u16 16),(R u124 Z3087 124),Z4803⟩,⟨⟨(R u90 Z927 90),(R (R Z6938 u16 16) u80 80),(R u90 Z927 90),(R u90 Z927 90)⟩,Z1860,Z3575,Z4998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1207 20),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2452,Z4084⟩,⟨⟨Z329,Z5653,Z329,Z329⟩,⟨(R u20 Z1430 20),(R Z7775 u128 128),(R u20 Z1430 20),(R u20 Z1430 20)⟩,Z2818,(R Z4556 u102 102)⟩,⟨⟨Z565,(R Z5853 u112 112),Z565,Z565⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z3258 u111 111) u125 125) u128 128),Z4845⟩,⟨⟨(R u20 Z995 20),(R Z7019 u122 122),(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R Z1948 u46 46) u54 54),Z3645,(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1231,Z7490,Z1231,Z1231⟩,(R u113 Z2513 113),Z4212⟩,⟨⟨Z369,(R (R Z5686 u39 39) u103 103),Z369,Z369⟩,(R u29 (R Z1483 u13 13) 29),Z2859,(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨Z605,(R (R Z6791 u16 16) u80 80),Z605,Z605⟩,(R Z1814 u103 103),Z3351,(R (R Z4882 u39 39) u103 103)⟩,⟨⟨(R u93 Z1070 93),Z7223,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2080 u102 102) u103 103) u112 112),Z3724,Z5221⟩⟩,⟨⟨⟨Z178,(R Z5502 u112 112),Z178,Z178⟩,⟨(R u93 (R u90 Z1287 90) 93),Z7580,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u49 Z2587 49),Z4347⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R (R Z5726 u39 39) u103 103),(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,(R u29 Z1567 29),Z2999,Z4741⟩,⟨⟨Z767,Z6833,Z767,Z767⟩,Z1831,Z3460,Z4962⟩,⟨⟨(R u118 Z1134 118),(R (R Z7412 u16 16) u80 80),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2225,Z3826,Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1152,(R (R Z7425 u16 16) u80 80),Z1152,Z1152⟩,(R Z2239 u105 105),Z3866⟩,⟨⟨(R Z192 u84 84),(R Z5527 u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u90 Z1341 90),(R Z7596 u128 128),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2605 113),Z4384⟩,⟨⟨Z512,Z5739,Z512,Z512⟩,(R u93 Z1582 93),(R u124 Z3028 124),Z4750⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z6857,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,Z1846,Z3467,(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5303 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R (R Z7444 u16 16) u80 80),Z1195,Z1195⟩,(R (R Z2290 u106 106) u112 112),Z4028⟩,⟨⟨(R Z296 u102 102),(R Z5555 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1394,Z7695,Z1394,Z1394⟩,(R u126 (R u118 Z2771 118) 126),Z4499⟩,⟨⟨Z546,(R Z5803 u102 102),Z546,Z546⟩,(R Z1632 u16 16),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4814⟩,⟨⟨Z979,(R (R (R Z6945 u16 16) u80 80) u128 128),Z979,Z979⟩,Z1865,Z3613,(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R Z2461 u16 16) u46 46),Z4099⟩,⟨⟨(R Z348 u103 103),Z5659,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u124 Z1449 124),(R Z7829 u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R Z2834 u103 103),(R (R (R Z4591 u39 39) u102 102) u103 103)⟩,⟨⟨Z574,(R Z6599 u128 128),Z574,Z574⟩,Z1735,Z3272,Z4858⟩,⟨⟨(R u20 Z1000 20),(R (R Z7075 u16 16) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z2043,Z3674,Z5046⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5476 u102 102) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,Z7522,Z1242,Z1242⟩,(R u49 Z2526 49),Z4232⟩,⟨⟨Z391,Z5704,Z391,Z391⟩,(R u29 Z1502 29),Z2873,(R Z4676 u112 112)⟩,⟨⟨(R Z614 u80 80),(R Z6805 u128 128),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1820,Z3393,(R Z4928 u102 102)⟩,⟨⟨Z1095,(R (R Z7298 u16 16) u80 80),Z1095,Z1095⟩,(R u42 Z2152 42),Z3756,(R (R Z5227 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5276,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R (R Z7430 u16 16) u80 80),Z1171,Z1171⟩,(R u42 Z2244 42),Z3881⟩,⟨⟨Z247,(R Z5533 u102 102),Z247,Z247⟩,⟨(R (R (R u90 Z1356 90) u94 94) u122 122),Z7619,(R (R (R u90 Z1356 90) u94 94) u122 122),(R (R (R u90 Z1356 90) u94 94) u122 122)⟩,(R u113 Z2615 113),Z4397⟩,⟨⟨Z522,Z5749,Z522,Z522⟩,(R u93 Z1592 93),(R u124 Z3032 124),Z4773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6886 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1851,Z3528,Z4978⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1199,(R (R (R Z7450 u16 16) u80 80) u122 122),Z1199,Z1199⟩,(R u45 Z2383 45),Z4048⟩,⟨⟨Z300,(R (R Z5562 u39 39) u103 103),Z300,Z300⟩,⟨Z1409,Z7741,Z1409,Z1409⟩,(R u118 (R Z2783 u102 102) 118),(R (R Z4523 u39 39) u103 103)⟩,⟨⟨Z557,(R Z5813 u102 102),Z557,Z557⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3211,Z4820⟩,⟨⟨(R Z986 u84 84),Z6984,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1869,Z3618,Z5017⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5456 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,(R (R Z7477 u16 16) u80 80),Z1217,Z1217⟩,(R u113 Z2506 113),Z4108⟩,⟨⟨Z353,(R Z5674 u102 102),Z353,Z353⟩,(R u124 Z1458 124),(R Z2838 u103 103),(R Z4607 u102 102)⟩,⟨⟨Z581,(R (R Z6781 u16 16) u80 80),Z581,Z581⟩,(R Z1762 u106 106),Z3321,Z4867⟩,⟨⟨(R u20 Z1004 20),(R (R Z7191 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2047,Z3690,Z5210⟩⟩,⟨⟨⟨Z139,(R (R (R Z5483 u39 39) u103 103) u112 112),Z139,Z139⟩,⟨(R Z1250 u84 84),(R Z7538 u128 128),(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R u118 (R u113 Z2549 113) 118),Z4252⟩,⟨⟨(R Z403 u80 80),(R Z5712 u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u29 Z1554 29),Z2885,Z4692⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z6812,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,Z1824,Z3434,Z4936⟩,⟨⟨(R Z1120 u54 54),(R Z7342 u128 128),(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z2197,Z3761,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5284 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R (R Z7434 u16 16) u80 80),Z1179,Z1179⟩,(R u42 Z2253 42),Z3975⟩,⟨⟨Z263,Z5538,Z263,Z263⟩,⟨Z1370,Z7645,Z1370,Z1370⟩,(R u124 Z2659 124),Z4420⟩,⟨⟨Z531,(R Z5760 u102 102),Z531,Z531⟩,Z1604,Z3044,Z4799⟩,⟨⟨Z883,(R (R Z6933 u16 16) u80 80),Z883,Z883⟩,Z1857,Z3536,(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5426 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1204,(R (R Z7454 u16 16) u80 80),Z1204,Z1204⟩,(R u45 Z2395 45),Z4076⟩,⟨⟨Z317,(R Z5577 u112 112),Z317,Z317⟩,⟨(R u20 Z1418 20),(R Z7753 u128 128),(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2802,(R Z4536 u112 112)⟩,⟨⟨Z562,(R (R (R Z5828 u39 39) u103 103) u112 112),Z562,Z562⟩,(R u49 (R u1 Z1675 1) 49),Z3234,Z4839⟩,⟨⟨(R u20 Z992 20),(R Z7013 u122 122),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1937,Z3633,(R (R Z5024 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5463,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1221,(R (R (R Z7486 u16 16) u80 80) u122 122),Z1221,Z1221⟩,(R u113 Z2510 113),Z4207⟩,⟨⟨Z360,(R (R Z5681 u39 39) u103 103),Z360,Z360⟩,(R u29 Z1473 29),Z2846,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨Z593,(R (R Z6785 u16 16) u80 80),Z593,Z593⟩,(R Z1787 u39 39),Z3335,(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R u20 Z1008 20),(R (R Z7200 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2075,Z3718,Z5216⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5495,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1254,Z7571,Z1254,Z1254⟩,(R u118 (R u113 Z2555 113) 118),(R Z4335 u102 102)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z5720 u102 102) u112 112),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,(R u29 Z1564 29),(R u113 Z2934 113),Z4736⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6829,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1828,Z3455,(R Z4957 u102 102)⟩,⟨⟨(R u118 Z1128 118),(R (R Z7405 u16 16) u80 80),(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2211,Z3773,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5291 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,(R (R Z7438 u16 16) u80 80),Z1184,Z1184⟩,(R u124 Z2276 124),Z4008⟩,⟨⟨Z276,Z5545,Z276,Z276⟩,⟨Z1384,(R Z7666 u128 128),Z1384,Z1384⟩,(R u118 (R u113 Z2708 113) 118),(R (R Z4484 u39 39) u103 103)⟩,⟨⟨Z542,(R (R (R (R Z5791 u39 39) u102 102) u103 103) u112 112),Z542,Z542⟩,Z1628,(R u124 Z3088 124),(R Z4804 u102 102)⟩,⟨⟨(R u90 Z929 90),(R (R Z6939 u16 16) u80 80),(R u90 Z929 90),(R u90 Z929 90)⟩,Z1861,Z3589,Z5001⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5445 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1208 20),(R (R Z7461 u16 16) u80 80),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R Z2456 u46 46),(R Z4087 u102 102)⟩,⟨⟨Z331,(R Z5654 u102 102),Z331,Z331⟩,⟨(R u90 Z1440 90),(R Z7781 u128 128),(R u90 Z1440 90),(R u90 Z1440 90)⟩,Z2820,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z567,Z5859,Z567,Z567⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z3259 u125 125) u128 128),Z4848⟩,⟨⟨(R u20 Z996 20),(R Z7021 u128 128),(R u20 Z996 20),(R u20 Z996 20)⟩,(R (R Z1949 u46 46) u54 54),Z3649,(R (R (R Z5031 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5468 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1235,Z7495,Z1235,Z1235⟩,(R u113 Z2515 113),Z4216⟩,⟨⟨(R Z377 u16 16),Z5694,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1489 93),(R Z2864 u54 54),(R (R Z4635 u39 39) u103 103)⟩,⟨⟨Z606,(R (R (R Z6792 u16 16) u80 80) u128 128),Z606,Z606⟩,Z1815,Z3352,Z4900⟩,⟨⟨(R u93 Z1076 93),Z7234,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R Z2082 u102 102) u112 112),Z3733,Z5223⟩⟩,⟨⟨⟨Z185,Z5505,Z185,Z185⟩,⟨(R u93 Z1292 93),Z7582,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2591 49),(R Z4349 u112 112)⟩,⟨⟨(R u42 (R u14 Z477 14) 42),(R (R (R Z5727 u39 39) u103 103) u112 112),(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,(R u29 Z1568 29),Z3011,(R Z4742 u102 102)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z6840,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1832,Z3462,Z4965⟩,⟨⟨(R u118 Z1137 118),(R (R Z7415 u16 16) u80 80),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2235,Z3830,(R Z5259 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5267,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R (R Z7426 u16 16) u80 80),Z1158,Z1158⟩,(R (R Z2241 u105 105) u111 111),Z3868⟩,⟨⟨(R Z193 u84 84),Z5528,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u90 Z1347 90),(R Z7604 u128 128),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2612 113),(R Z4385 u102 102)⟩,⟨⟨Z513,Z5742,Z513,Z513⟩,(R u93 Z1583 93),(R u124 Z3029 124),Z4769⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6862 u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1847,Z3488,(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5306 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1196,(R (R Z7445 u16 16) u80 80),Z1196,Z1196⟩,(R u45 Z2303 45),Z4033⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5558 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1395,Z7705,Z1395,Z1395⟩,(R u118 Z2773 118),Z4512⟩,⟨⟨Z548,(R Z5806 u102 102),Z548,Z548⟩,Z1637,(R u124 (R Z3102 u122 122) 124),Z4815⟩,⟨⟨(R Z983 u84 84),Z6963,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1866,Z3614,Z5008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5453,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1213 20),(R (R Z7468 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u49 Z2490 49),Z4100⟩,⟨⟨(R Z349 u103 103),Z5662,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u90 Z1451 90),Z2835,(R (R (R Z4592 u39 39) u102 102) u103 103)⟩,⟨⟨Z575,(R Z6651 u128 128),Z575,Z575⟩,(R (R Z1759 u102 102) u106 106),Z3273,(R Z4859 u102 102)⟩,⟨⟨(R u20 Z1001 20),(R (R Z7080 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z2044,Z3675,(R Z5047 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5477 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1243,Z7524,Z1243,Z1243⟩,(R u49 Z2530 49),Z4239⟩,⟨⟨Z398,(R Z5708 u102 102),Z398,Z398⟩,(R u29 (R u14 Z1503 14) 29),(R u118 Z2878 118),Z4679⟩,⟨⟨Z615,Z6807,Z615,Z615⟩,Z1821,Z3395,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z1098,(R (R Z7300 u16 16) u80 80),Z1098,Z1098⟩,(R u42 Z2156 42),Z3758,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1173,(R (R (R Z7431 u16 16) u80 80) u122 122),Z1173,Z1173⟩,(R u42 Z2246 42),Z3882⟩,⟨⟨(R u14 Z255 14),(R (R Z5534 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R (R u90 Z1358 90) u94 94) u122 122),(R Z7622 u128 128),(R (R (R u90 Z1358 90) u94 94) u122 122),(R (R (R u90 Z1358 90) u94 94) u122 122)⟩,(R u113 Z2616 113),(R Z4401 u112 112)⟩,⟨⟨Z524,(R (R (R Z5753 u39 39) u102 102) u103 103),Z524,Z524⟩,(R u93 Z1593 93),(R u124 Z3033 124),(R Z4775 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6916 u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1853,Z3531,Z4991⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5422 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R (R Z7451 u16 16) u80 80),Z1200,Z1200⟩,(R u45 Z2385 45),Z4056⟩,⟨⟨Z302,(R (R Z5565 u39 39) u103 103),Z302,Z302⟩,⟨Z1410,Z7742,Z1410,Z1410⟩,Z2787,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨Z559,(R (R (R Z5823 u39 39) u103 103) u112 112),Z559,Z559⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3216,Z4822⟩,⟨⟨Z988,(R Z6991 u128 128),Z988,Z988⟩,Z1925,Z3619,Z5020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5458,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1218 20),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u113 Z2507 113),Z4119⟩,⟨⟨Z354,(R (R Z5675 u102 102) u112 112),Z354,Z354⟩,(R u29 Z1468 29),(R Z2839 u103 103),(R Z4608 u102 102)⟩,⟨⟨Z585,(R (R Z6782 u16 16) u80 80),Z585,Z585⟩,(R (R Z1763 u102 102) u106 106),Z3323,(R (R (R Z4868 u39 39) u102 102) u103 103)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7192 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2048,Z3708,Z5211⟩⟩,⟨⟨⟨Z141,(R (R Z5484 u39 39) u103 103),Z141,Z141⟩,⟨Z1251,(R Z7551 u128 128),Z1251,Z1251⟩,(R u113 Z2551 113),Z4321⟩,⟨⟨(R Z404 u80 80),Z5716,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1555 29),(R Z2891 u128 128),(R Z4694 u112 112)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z6814,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,Z1825,Z3451,Z4952⟩,⟨⟨(R Z1121 u54 54),(R (R Z7399 u16 16) u80 80),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2198,Z3762,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5286 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R (R Z7435 u16 16) u80 80),Z1180,Z1180⟩,(R u42 Z2255 42),Z3991⟩,⟨⟨(R u14 Z264 14),Z5541,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1375,(R Z7651 u128 128),Z1375,Z1375⟩,(R u124 Z2662 124),Z4471⟩,⟨⟨Z536,(R (R Z5764 u39 39) u103 103),Z536,Z536⟩,Z1606,Z3051,Z4801⟩,⟨⟨(R Z908 u26 26),(R (R Z6934 u16 16) u80 80),(R Z908 u26 26),(R Z908 u26 26)⟩,Z1858,Z3540,Z4996⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5427,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,(R (R Z7455 u16 16) u80 80),Z1205,Z1205⟩,(R u45 Z2398 45),Z4079⟩,⟨⟨(R Z323 u39 39),(R Z5580 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1419,(R (R Z7767 u122 122) u128 128),Z1419,Z1419⟩,Z2815,Z4539⟩,⟨⟨Z563,(R (R (R Z5831 u39 39) u103 103) u112 112),Z563,Z563⟩,(R u49 (R u1 Z1678 1) 49),Z3235,(R Z4840 u102 102)⟩,⟨⟨(R u20 Z993 20),Z7014,(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R Z1945 u46 46) u54 54),Z3642,(R Z5025 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5464 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1229,(R (R (R (R Z7487 u16 16) u80 80) u122 122) u128 128),Z1229,Z1229⟩,(R u113 Z2511 113),Z4208⟩,⟨⟨Z363,(R (R (R Z5682 u39 39) u103 103) u112 112),Z363,Z363⟩,(R u29 Z1474 29),Z2848,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨Z599,(R (R Z6786 u16 16) u80 80),Z599,Z599⟩,(R Z1788 u39 39),Z3337,(R (R (R Z4878 u39 39) u103 103) u112 112)⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R (R (R Z2077 u102 102) u103 103) u112 112),Z3719,(R Z5217 u112 112)⟩⟩,⟨⟨⟨Z163,Z5498,Z163,Z163⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z7577 u128 128),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,(R u113 Z2558 113),(R Z4336 u102 102)⟩,⟨⟨Z459,(R Z5721 u102 102),Z459,Z459⟩,(R u29 Z1565 29),(R (R (R Z2942 u105 105) u122 122) u125 125),Z4737⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6830,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1829,Z3456,(R (R Z4958 u39 39) u103 103)⟩,⟨⟨(R u118 Z1131 118),(R (R Z7409 u16 16) u80 80),(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2212,Z3799,(R Z5253 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5298 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R (R (R Z7441 u16 16) u80 80) u122 122),Z1187,Z1187⟩,Z2277,(R Z4013 u102 102)⟩,⟨⟨Z285,Z5550,Z285,Z285⟩,⟨Z1385,Z7667,Z1385,Z1385⟩,(R u118 (R u113 Z2714 113) 118),Z4492⟩,⟨⟨Z543,(R (R (R Z5792 u39 39) u102 102) u103 103),Z543,Z543⟩,(R Z1629 u16 16),(R u124 Z3098 124),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨(R Z932 u84 84),(R (R Z6940 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1862,Z3591,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5446 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1209,(R (R Z7462 u16 16) u80 80),Z1209,Z1209⟩,(R (R Z2457 u16 16) u46 46),(R Z4088 u102 102)⟩,⟨⟨Z334,(R (R Z5655 u39 39) u103 103),Z334,Z334⟩,⟨(R u90 Z1442 90),Z7797,(R u90 Z1442 90),(R u90 Z1442 90)⟩,Z2822,Z4567⟩,⟨⟨Z568,(R Z5865 u112 112),Z568,Z568⟩,(R u42 Z1723 42),(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z4850 u102 102)⟩,⟨⟨(R u20 Z997 20),(R (R Z7053 u16 16) u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,(R (R Z1950 u46 46) u54 54),Z3651,(R (R Z5032 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,Z7497,Z1236,Z1236⟩,(R u113 Z2516 113),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R Z379 u16 16),Z5697,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1490 93),(R u118 Z2867 118),(R (R Z4636 u39 39) u103 103)⟩,⟨⟨Z611,Z6793,Z611,Z611⟩,(R Z1817 u103 103),Z3355,Z4922⟩,⟨⟨(R u93 Z1077 93),(R Z7237 u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 (R u42 Z2084 42) 45),Z3735,Z5224⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5521,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1293 93),Z7584,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2602 113),Z4355⟩,⟨⟨(R u90 Z488 90),(R (R Z5728 u39 39) u103 103),(R u90 Z488 90),(R u90 Z488 90)⟩,(R u29 Z1569 29),Z3016,(R (R Z4743 u39 39) u103 103)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z6847 u128 128),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z1833,Z3463,Z4967⟩,⟨⟨(R u118 Z1140 118),(R (R Z7421 u16 16) u80 80),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R (R Z2236 u105 105) u111 111),Z3847,(R (R Z5260 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20627 ok20627)
