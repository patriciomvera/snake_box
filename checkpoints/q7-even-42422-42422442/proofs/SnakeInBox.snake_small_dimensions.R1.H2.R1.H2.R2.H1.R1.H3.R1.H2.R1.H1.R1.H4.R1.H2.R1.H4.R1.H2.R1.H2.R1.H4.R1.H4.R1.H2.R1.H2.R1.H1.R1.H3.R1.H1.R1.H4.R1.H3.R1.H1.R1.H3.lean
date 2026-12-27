import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 1269907) (lf 7895918118056491204636) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 123158724870216) (lf 12819292319) (lf 12819292319)) (node (lf 7315742795) (lf 936823496263729160) (lf 7315742795) (lf 7315742795))) (node (node (lf 40134926016521) (lf 954868679756480547) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 6715398556030482104350) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614661) (lf 16845488142) (lf 114912455614661) (lf 114912455614661)) (node (lf 25502253116) (lf 108861718052886) (lf 25502253116) (lf 25502253116))) (node (node (lf 96217938911371) (lf 1143993478645350416) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (node (lf 16309199059) (lf 2056310) (lf 16309199059) (lf 16309199059)) (node (lf 3211559) (lf 129756331606096) (lf 3211559) (lf 3211559))) (node (node (lf 99516339658901) (lf 819738698689347608) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558569) (lf 8265105211006091182126) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832738461) (lf 138001997791302) (lf 14832738461) (lf 14832738461)) (lf 3490145))) (node (node (node (lf 1597587) (lf 86865915215902) (lf 1597587) (lf 1597587)) (node (lf 855771350710796430) (lf 7527055294175667142684) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 123159664394326) (lf 581699) (lf 581699)) (node (lf 69826438324271) (lf 6125057699778824273932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803497552822404) (lf 14362001475) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154468875) (lf 100066161770526) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 1130493676355878932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3195139) (lf 882787997316579350) (lf 3195139) (lf 3195139))) (node (node (lf 44531361882121) (lf 7084369458605781860368) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 963882476215304232) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 936839992360697894) (lf 1761367) (lf 1761367)) (node (lf 3178809) (lf 7305793448880598712356) (lf 3178809) (lf 3178809))) (node (node (lf 47830836387863) (lf 9371729699350954491928) (lf 47830836387863) (lf 47830836387863)) (node (lf 516123) (lf 9371846808334429126708) (lf 516123) (lf 516123)) (node (lf 1843409) (lf 1130534364192292972) (lf 1843409) (lf 1843409)) (lf 3178869))) (node (node (node (lf 13221568645) (lf 116561319460904) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 9371765730346996776988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 891797947497889800) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315529777) (lf 9530425358) (lf 7315529777) (lf 7315529777))) (node (node (lf 42333143932933) (lf 6715299469142098378768) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906349221) (lf 7822338308443889827870) (lf 15906349221) (lf 15906349221)) (node (lf 130306960629957) (lf 1130512368188047382) (lf 130306960629957) (lf 130306960629957)) (node (lf 3326217) (lf 11140530214) (lf 3326217) (lf 3326217))) (node (node (lf 792713258540826760) (lf 7822338300747308433424) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337364) (lf 7822230230848925761582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255833) (lf 138000521297968) (lf 15101255833) (lf 15101255833)) (node (lf 3227973) (lf 8707800048277673082928) (lf 3227973) (lf 3227973))) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 109963377180726) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 91268592222216) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 1008913530995081268) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 747682759690207244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826975260759) (lf 114359142055956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758472325) (lf 6420178585559972954128) (lf 13758472325) (lf 13758472325)) (node (lf 91277957943850287122169870) (lf 918829986595848232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 13154607172) (lf 6510223433) (lf 6510223433)) (node (lf 3375389) (lf 852024) (lf 3375389) (lf 3375389))) (node (node (lf 46731190509587) (lf 7526974227183351070744) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 8265006131814288850990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1130517868833275972) (lf 2056413) (lf 2056413)) (node (lf 3391829) (lf 891820486278299716) (lf 3391829) (lf 3391829))) (node (node (lf 31337759301641) (lf 123155503644696) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 112163071557696) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 792708304966385672) (lf 7449944167) (lf 7449944167)) (lf 918813493921341456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595318222876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279055281468424204) (lf 810733698323644444) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114325151) (lf 117661435084876) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 74774710386696) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 95668115193886) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 882790748645785614) (lf 114912455614601) (lf 114912455614601)) (node (lf 210015244632126) (lf 10067279894) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 783705509597364358) (lf 7379481334988652527632) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622097) (lf 900825483422728232) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 882795697320525860) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3457321) (lf 15838576744) (lf 3457321) (lf 3457321))) (node (node (lf 117110136316053) (lf 10200875032) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 7527091336166825705524) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 138002668781648) (lf 14967038111) (lf 14967038111)) (lf 3228003))) (node (node (node (lf 1409359877) (lf 878307491057238046) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 8264925057125391384604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 9371954912317672259668) (lf 1630403) (lf 1630403)) (node (lf 1144045712696983726) (lf 738667311682322444) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2885787659) (lf 15033983072) (lf 2885787659) (lf 2885787659)) (node (lf 1400971) (lf 7379562407478526738462) (lf 1400971) (lf 1400971)) (node (lf 44535388872717) (lf 936833944576983060) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293443) (lf 1071939182069088278) (lf 3293443) (lf 3293443))) (node (node (lf 10035389090457605750792) (lf 7822239221555506102288) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 15033172008) (lf 12148170899) (lf 12148170899)) (node (lf 1540278906820018198) (lf 1130533259983028262) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3391803) (lf 792724797640802342) (lf 3391803) (lf 3391803))) (node (node (lf 47830836371463) (lf 98966247473176) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 116560312827956) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349)) (lf 3342709))) (node (node (node (lf 11074183301) (lf 918841538044854318) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 7896071240443822080028) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 137997836943368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1657385142991847472) (lf 7305649321597894688782) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112709673787531) (lf 7822104113566684741648) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280492531852) (lf 116558836432926) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8117504253868195217548) (lf 137998776467478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383))) (node (node (lf 936845489248256136) (lf 117657408552976) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103366241173668) (lf 7379517380278345973806) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843413) (lf 96767426084912) (lf 1843413) (lf 1843413)) (node (lf 3162439) (lf 1062946276331290672) (lf 3162439) (lf 3162439))) (node (node (lf 118208171532423) (lf 109961363914776) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 7896125297933001785398) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 9371900838335818137628) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 891797947766325260) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826975162423) (lf 738671706507608084) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 17043571204107) (lf 7526983229984559317008) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221927) (lf 1008901980485435432) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632368042000) (lf 16845946950) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3490077) (lf 108864805060676) (lf 3490077) (lf 3490077))) (node (node (lf 46732801155093) (lf 9371648634557661675544) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 8265042160611307880494) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 1071964473856475204) (lf 2056415) (lf 2056415)) (node (lf 3424599) (lf 107760059220036) (lf 3424599) (lf 3424599))) (node (node (lf 1261038683667218452) (lf 8265105198911463276568) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 7986864231) (lf 891787497708126216) (lf 7986864231) (lf 7986864231)) (lf 954842291477438480)))) (node (node (node (node (lf 1597573) (lf 900827138327379996) (lf 1597573) (lf 1597573)) (node (lf 990895282651873428) (lf 918820090991149084) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 8265096220299510841420) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906726093) (lf 96766418878476) (lf 15906726093) (lf 15906726093))) (node (node (lf 84122371432583) (lf 13691805772) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 9371729702649489375262) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 1130517865209397262) (lf 13490495625) (lf 13490495625)) (node (lf 1148555359906676926) (lf 8781397859094644441110) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1187857) (lf 9371729694952907980816) (lf 1187857) (lf 1187857)) (node (lf 4362477609) (lf 918844280247222312) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 137999716089892) (lf 64327135043605) (lf 64327135043605)) (node (lf 3359023) (lf 15838658668) (lf 3359023) (lf 3359023))) (node (node (lf 6641530511650192507012) (lf 6641611576436974796824) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511025036863824265240) (lf 7527136372163099492404) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 23623114832) (lf 138002668879952) (lf 23623114832) (lf 23623114832)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 10603749406) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 8264952078723155656732) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1130485978969063432) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976937) (lf 90169483231246) (lf 7449976937) (lf 7449976937))) (node (node (lf 13624254603) (lf 1144030862041055299) (lf 13624254603) (lf 13624254603)) (node (lf 11879669925) (lf 7896071241543333707806) (lf 11879669925) (lf 11879669925)) (node (lf 12248998395249496195084) (lf 1130534358286712852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3416479) (lf 107763145932836) (lf 3416479) (lf 3416479))) (node (node (lf 114908697059469) (lf 7527136352371890192400) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 1008923970718318632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14967038151) (lf 138000520904752) (lf 14967038151) (lf 14967038151)) (node (lf 3408193) (lf 91266444886054) (lf 3408193) (lf 3408193))) (node (node (lf 87421443301523) (lf 7084369463003828371480) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 8265105214304626065460) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 81372987424776) (lf 1925351) (lf 1925351)) (lf 3277175))) (node (node (node (lf 1105927) (lf 864790088797028387) (lf 1105927) (lf 1105927)) (node (lf 25841275035655) (lf 7896107269240841109532) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630279) (lf 137997837041672) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 792711607662018574) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 6641530507245635469328) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8265096195010743402526) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 16845668388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3490065) (lf 108863462883376) (lf 3490065) (lf 3490065))) (node (node (lf 10134659219) (lf 9371900831738748370960) (lf 10134659219) (lf 10134659219)) (node (lf 103366241058964) (lf 7896026214343152943150) (lf 103366241058964) (lf 103366241058964)) (node (lf 1843401) (lf 16845176888) (lf 1843401) (lf 1843401)) (node (lf 3342663) (lf 107759119401016) (lf 3342663) (lf 3342663))) (node (node (lf 7895918115861830975622) (lf 9371846792941266337816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 139650191573046) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1008906383028650038) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 819741997224230942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 137998105378828) (lf 57729796874309) (lf 57729796874309)) (node (lf 13798732086116386390070) (lf 81370840236052) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 25840603750407) (lf 9371657637358869921808) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015105872015) (lf 900818886352863272) (lf 105015105872015) (lf 105015105872015)) (node (lf 123159329734856) (lf 1269864) (lf 123159329734856) (lf 123159329734856)) (node (lf 3440927) (lf 130855037943876) (lf 3440927) (lf 3440927))) (node (node (lf 83418980840614172431630340) (lf 6715326495137909162008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465887019174) (lf 8265060175009817395246) (lf 104465887019174) (lf 104465887019174)) (node (lf 1728667) (lf 138001863589956) (lf 1728667) (lf 1728667)) (node (lf 3440987) (lf 1071965570348154950) (lf 3440987) (lf 3440987))) (node (node (lf 10268893333) (lf 6420178592157042720796) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 8265096213702441074752) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631)) (lf 107212584583192)))) (node (node (node (node (lf 1597575) (lf 954870333855924252) (lf 1597575) (lf 1597575)) (node (lf 1288063580369010710) (lf 1144000075715117084) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953575601) (lf 9371954907919625748556) (lf 12953575601) (lf 12953575601)) (node (lf 8523735147) (lf 9396092940) (lf 8523735147) (lf 8523735147))) (node (node (lf 110511187435657) (lf 1008918479804039244) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 8264952079822667284510) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328511995280900106) (lf 9932333076) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1843393) (lf 82470351863830) (lf 1843393) (lf 1843393))) (node (node (lf 26939175854089) (lf 98965710602256) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702673) (lf 1008916274136809512) (lf 11879702673) (lf 11879702673)) (node (lf 1531287650685190164) (lf 882796796832153638) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3391797) (lf 747687705076613156) (lf 3391797) (lf 3391797))) (node (node (lf 7822230220957683957892) (lf 95667712540696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 8265006135112823734324) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 138004682096744) (lf 1843423) (lf 1843423)) (lf 3375473))) (node (node (node (lf 4630814725) (lf 98960543219752) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 7527091322972686172188) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1130500272620437512) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944113) (lf 114358739402766) (lf 7449944113) (lf 7449944113))) (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 11879620749) (lf 109961766567966) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 792718756635082774) (lf 121510062301381) (lf 121510062301381)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 97316510998665) (lf 9371810759746200797200) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864357) (lf 7084360467899201519662) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101255893) (lf 1130512369932877872) (lf 15101255893) (lf 15101255893)) (node (lf 3522881) (lf 936845484885475376) (lf 3522881) (lf 3522881))) (node (node (lf 100615985504407) (lf 8264961083723387158552) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 105565330604086) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 7231799291609604079624) (lf 1990891) (lf 1990891)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 7896125283639350624284) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 698140415009931276) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564565) (lf 96766955749396) (lf 7852564565) (lf 7852564565))) (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 9371954882630858309662) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 16845766704) (lf 44535388905489) (lf 44535388905489)) (node (lf 3162391) (lf 11812126768) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 6420169582758764707864) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 190221015138330) (lf 16845291576) (lf 190221015138330) (lf 190221015138330)) (node (lf 3457357) (lf 7785480248) (lf 3457357) (lf 3457357))) (node (node (lf 7896026205551422750854) (lf 8265060162915189489688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 9371909859828724056118) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 738665112659066888) (lf 15906676901) (lf 15906676901)) (lf 107212852977692))) (node (node (node (lf 13356032135) (lf 918841539252813888) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 10603528222) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101424440460528091144) (lf 85221547360268) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2089211) (lf 91269531746326) (lf 2089211) (lf 2089211))) (node (node (lf 96216999387275) (lf 864770297587630096) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 1144013269854748712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329702032) (lf 15973179502) (lf 123159329702032) (lf 123159329702032)) (node (lf 3195173) (lf 130855172161606) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626131) (lf 8264852997332330070040) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 123156980039726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 138001997692998) (lf 15101305037) (lf 15101305037)) (node (lf 3375457) (lf 114357128986704) (lf 3375457) (lf 3375457))) (node (node (lf 237595) (lf 7379409283991684235292) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 112163608428616) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 882780301674709000) (lf 15503777959) (lf 15503777959)) (lf 918817891967852568))))) (node (node (node (node (node (lf 90117) (lf 1008913529116033048) (lf 90117) (lf 90117)) (node (lf 1269899) (lf 8264852999531353325596) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 40134926082057) (lf 954870336271843392) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 7084333437505344225310) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 738675560569667598) (lf 13490512069) (lf 13490512069)) (node (lf 2089087) (lf 114359276273686) (lf 2089087) (lf 2089087))) (node (node (lf 96217938911367) (lf 6641611572038928285712) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 954863182198259752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 3260711) (lf 130855843250256) (lf 3260711) (lf 3260711))) (node (node (lf 117108525703317) (lf 864774695634141208) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 9371909855430677545006) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008927826794610844) (lf 108862053990470) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 810734798842003486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 95667980976156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 139652339056726) (lf 614467) (lf 614467)) (node (lf 140203773485231) (lf 738667308461096972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900803498022609030) (lf 14362894422) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7181033515) (lf 7896026205547059920926) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 137998641856532) (lf 1679437) (lf 1679437)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398541) (lf 7379517363785671557136) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 1008918473160097832) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1130517866820010022) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211577) (lf 882795693897973796) (lf 3211577) (lf 3211577))) (node (node (lf 47832447000599) (lf 6715425574329711493144) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 112162266251316) (lf 417835) (lf 417835)) (node (lf 942183) (lf 138004547928172) (lf 942183) (lf 942183)) (lf 3195253))) (node (node (node (lf 10000375941) (lf 123151745089571) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 7379562406379015110684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047094321) (lf 6125057700878335901710) (lf 7047094321) (lf 7047094321))) (node (node (lf 9887797105876965343236) (lf 7084234350616960499728) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906152589) (lf 7896125284738862252062) (lf 15906152589) (lf 15906152589)) (node (lf 121509793800333) (lf 936833944711200790) (lf 121509793800333) (lf 121509793800333)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765))) (node (node (lf 936828446616682632) (lf 8265060158517142978576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 7896017207143898185774) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761481) (lf 1130533260654116912) (lf 1761481) (lf 1761481)) (node (lf 3260741) (lf 8781587024572645507120) (lf 3260741) (lf 3260741))) (node (node (lf 118208171532435) (lf 7822284261949826400280) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 7896107283534492270646) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 96766150443016) (lf 7315726437) (lf 7315726437)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 878307492667850806) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 123155772080156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 792718755963994124) (lf 1646665) (lf 1646665)) (node (lf 69826975260727) (lf 9932963860) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13758603405) (lf 6715326490739862650896) (lf 13758603405) (lf 13758603405)) (node (lf 91277957943850287122137102) (lf 11677319208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750363153) (lf 16845930564) (lf 53331750363153) (lf 53331750363153)) (node (lf 3391773) (lf 15838576696) (lf 3391773) (lf 3391773))) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 9371810776238875213870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 107762542248004) (lf 1810587) (lf 1810587)) (node (lf 3424597) (lf 936856481612562500) (lf 3424597) (lf 3424597))) (node (node (lf 31337759285257) (lf 139648178307096) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 7674638242969750470664) (lf 7986815079) (lf 7986815079)) (lf 918841536031588368)))) (node (node (node (node (lf 1106053) (lf 878300893853155356) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 819740897712603164) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 78074720927756) (lf 893035) (lf 893035))) (node (node (lf 79791760605869319544422404) (lf 13423370312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7822203200455068467230) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512009) (lf 891797947900542990) (lf 13490512009) (lf 13490512009)) (node (lf 1720444884563640382) (lf 10067296278) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 783713206245908618) (lf 7527055287578597376016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362477615) (lf 918839882200645672) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 891802896575283236) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 15972810856) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626117) (lf 954846689523728408) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (node (lf 17114587295) (lf 1130533262801600592) (lf 17114587295) (lf 17114587295)) (lf 3260771))) (node (node (node (lf 2483101701) (lf 900806791725080606) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 9371729701549977747484) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9371954913417183887446) (lf 1663171) (lf 1663171)) (node (lf 131407344877742) (lf 82472901722126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2885804043) (lf 17046683715) (lf 2885804043) (lf 2885804043)) (node (lf 1925291) (lf 7527136360068471586846) (lf 1925291) (lf 1925291)) (node (lf 59928820162573) (lf 1130517865612050452) (lf 59928820162573) (lf 59928820162573)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163))) (node (node (lf 10035389090457605734408) (lf 8264961079325340647440) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 17046683688) (lf 16308936883) (lf 16308936883)) (node (lf 1540295949585891350) (lf 1071947981182058534) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3522875) (lf 7674638259462424887334) (lf 3522875) (lf 3522875))) (node (node (lf 47832447049751) (lf 7896017195049270280216) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (lf 3162487))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 8265006121918684200988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 1130533257969762312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1657384043480219696) (lf 738668411193950222) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10537246859) (lf 9371630615761105649680) (lf 10537246859) (lf 10537246859)) (node (lf 1062952877965000844) (lf 117658348077086) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707800064226900869260) (lf 1130534358420930582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3244303) (lf 11141038118) (lf 3244303) (lf 3244303))) (node (node (lf 936845489248239752) (lf 123154966773776) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103366241173652) (lf 7527091332868290822190) (lf 103366241173652) (lf 103366241173652)) (node (lf 1745097) (lf 138001863180344) (lf 1745097) (lf 1745097)) (node (lf 3211591) (lf 1071953475720249392) (lf 3211591) (lf 3211591))) (node (node (lf 118209782210711) (lf 7822320290746845429784) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 8265060179407863906358) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 819750800901554310) (lf 8265105201110486532124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826975031351) (lf 738671709728833556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17043571204103) (lf 86871082516496) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221903) (lf 1144009971319816232) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724066449) (lf 13959913552) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522845) (lf 114362363281476) (lf 3522845) (lf 3522845))) (node (node (lf 29139004465157) (lf 711652306692849688) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 1130534361507938372) (lf 1826971) (lf 1826971)) (node (lf 3490135) (lf 936857581124190278) (lf 3490135) (lf 3490135))) (node (node (lf 1261038683667218440) (lf 9371909843336049639448) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 936823494652919816) (lf 7449927751) (lf 7449927751)) (lf 1008913528579162128)))) (node (node (node (node (lf 1138823) (lf 918841536836894748) (lf 1138823) (lf 1138823)) (node (lf 990895282651873420) (lf 10469310492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702576) (lf 9371900864724097204300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676941) (lf 107761535320076) (lf 15906676941) (lf 15906676941))) (node (node (lf 110510650499207) (lf 954875284275494988) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061833) (lf 7084360459103108497438) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399305) (lf 85221681463310) (lf 14027399305) (lf 14027399305)) (node (lf 2089185) (lf 792716001547780118) (lf 2089185) (lf 2089185))) (node (node (lf 9346855575561) (lf 6715425569931664982032) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 13422362664) (lf 3288670225) (lf 3288670225)) (node (lf 1531287650685304900) (lf 792724804284579878) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3408175) (lf 15972876398) (lf 3408175) (lf 3408175))) (node (node (lf 7822122132367603810436) (lf 6715398552731947221016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511056563710483300376) (lf 105565196386356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2883681) (lf 114359612129360) (lf 2883681) (lf 2883681)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 13087522846) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 9371756723147742019612) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 10402988040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976913) (lf 91268994875406) (lf 7449976913) (lf 7449976913))) (node (node (lf 11476787339) (lf 1008923977362178134) (lf 11476787339) (lf 11476787339)) (node (lf 15906250923) (lf 8265006123018195828766) (lf 15906250923) (lf 15906250923)) (node (lf 114912724082885) (lf 137998642348052) (lf 114912724082885) (lf 114912724082885)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 97316511015049) (lf 105562780467216) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 1144031961552699432) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 882802294390292528) (lf 14967038103) (lf 14967038103)) (node (lf 3440961) (lf 91267250192422) (lf 3440961) (lf 3440961))) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 9371909858729212428340) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 82472499068936) (lf 1990887) (lf 1990887)) (lf 3309943))) (node (node (node (lf 1006706695) (lf 878307492533633076) (lf 1006706695) (lf 1006706695)) (node (lf 30239321546759) (lf 8265042150715703230492) (lf 30239321546759) (lf 30239321546759)) (node (lf 56630687883271) (lf 137997837058056) (lf 56630687883271) (lf 56630687883271)) (node (lf 137455262646450) (lf 82473304375316) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 9731940485) (lf 6715317483540607893520) (lf 9731940485) (lf 9731940485)) (node (lf 26941189316623) (lf 9371900839435329765406) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 11141341222) (lf 1712209) (lf 1712209)) (node (lf 3522833) (lf 114361021104176) (lf 3522833) (lf 3522833))) (node (node (lf 12013707411) (lf 9371954874934276915216) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 138004547862584) (lf 1843353) (lf 1843353)) (node (lf 3457353) (lf 936857579513495608) (lf 3457353) (lf 3457353))) (node (node (lf 7896026205551489900690) (lf 112160387203096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499741) (lf 8265096208204882935862) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 9127772168) (lf 7852564517) (lf 7852564517)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 1008913531129298998) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 864777994169024542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 13798732086116386258998) (lf 8781541973183208931348) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 9961376916589078724614) (lf 783705503087001616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 918833285130780712) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229187940496) (lf 2056296) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3490079) (lf 13154304068) (lf 3490079) (lf 3490079))) (node (node (lf 86321931657363) (lf 7084261376612771282968) (lf 86321931657363) (lf 86321931657363)) (node (lf 104465887019158) (lf 9371864819434403758126) (lf 104465887019158) (lf 104465887019158)) (node (lf 2056395) (lf 936857584546742342) (lf 2056395) (lf 2056395)) (node (lf 3490139) (lf 108859570847814) (lf 3490139) (lf 3490139))) (node (node (lf 10268893321) (lf 6641539521041959993372) (lf 10268893321) (lf 10268893321)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (lf 783709901133471768)))) (node (node (node (node (lf 1204363) (lf 1008913529384468508) (lf 1204363) (lf 1204363)) (node (lf 1288063580369010702) (lf 6641611578635998052380) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 106115624304816) (lf 117661971955796) (lf 106115624304816) (lf 106115624304816)) (node (lf 8523735143) (lf 129751768203276) (lf 8523735143) (lf 8523735143))) (node (node (lf 684626317392527492) (lf 1144026468625399884) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89462576903014139050622984) (lf 9371756724247253647390) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15772262603) (lf 10403086356) (lf 15772262603) (lf 15772262603)) (node (lf 17047486656) (lf 1071939182068695062) (lf 17047486656) (lf 17047486656))) (node (node (lf 44531361898505) (lf 7822230214356251344912) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783057) (lf 1144024264971190312) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916741) (lf 1130511269750145062) (lf 14295916741) (lf 14295916741)) (node (lf 3424565) (lf 882795691481956388) (lf 3424565) (lf 3424565))) (node (node (lf 7822230220957885309060) (lf 7822203197156533583896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499739) (lf 9371810779537410097204) (lf 499739) (lf 499739)) (node (lf 15101321425) (lf 16845275240) (lf 15101321425) (lf 15101321425)) (lf 3408241))) (node (node (node (lf 9463472261) (lf 1335336) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 137997836550152) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449747505) (lf 9530310670) (lf 7449747505) (lf 7449747505))) (node (node (lf 15944059559947) (lf 684626310882066448) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906250917) (lf 8265042151815214858270) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 882790749182656534) (lf 130306155323589) (lf 130306155323589)) (node (lf 3178761) (lf 11006804004) (lf 3178761) (lf 3178761))) (node (node (lf 114908697043081) (lf 7527172381168909221904) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864341) (lf 7379508373079091216430) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150857) (lf 936845489918836784) (lf 14430150857) (lf 14430150857)) (node (lf 3547567) (lf 96764003024944) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 9371765728147973521432) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 7822284278442500816950) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 7674521149379438624776) (lf 1925315) (lf 1925315)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 954870335466537012) (lf 1543626759) (lf 1543626759)) (node (lf 56628003266567) (lf 8265060165114212745244) (lf 56628003266567) (lf 56628003266567)) (node (lf 963880284776317062) (lf 1130485979237498892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564533) (lf 9932570644) (lf 7852564533) (lf 7852564533))) (node (node (lf 13758505101) (lf 7822122127965194256400) (lf 13758505101) (lf 13758505101)) (node (lf 91276186993368266130636814) (lf 810743593928343592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223437) (lf 1269816) (lf 6510223437) (lf 6510223437)) (node (lf 3277079) (lf 13153894456) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 6641530511643681980440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 105564793733166) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 891820488761327684) (lf 1827037) (lf 1827037)) (node (lf 3490125) (lf 7674737355146901635140) (lf 3490125) (lf 3490125))) (node (node (lf 1253401) (lf 9371864807339775852568) (lf 1253401) (lf 1253401)) (node (lf 1548469) (lf 9371954895824997842998) (lf 1548469) (lf 1548469)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845)) (lf 112163272884259))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 1008893184392364062) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754491495030974873608) (lf 698139315632504846) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 2056435) (lf 96767089967126) (lf 2056435) (lf 2056435))) (node (node (lf 87420906365063) (lf 900799095143464976) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 864791188308672552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008921229187940496) (lf 16846274670) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227941) (lf 13288505414) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 9371657641756916432920) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 139649654702126) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1130533262130511942) (lf 15101304989) (lf 15101304989)) (node (lf 3408225) (lf 8781713142954398154832) (lf 3408225) (lf 3408225))) (node (node (lf 253979) (lf 7526983236581629083676) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 7822338331533634011208) (lf 12953575583) (lf 12953575583)) (node (lf 7047028777) (lf 7674737322161552801800) (lf 7047028777) (lf 7047028777)) (lf 918841536568459288))))) (node (node (node (node (node (lf 548875) (lf 1143997876691820568) (lf 548875) (lf 548875)) (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9371900862525073948744) (lf 12819226783) (lf 12819226783)) (node (lf 16040943819) (lf 936823497203253256) (lf 16040943819) (lf 16040943819))) (node (node (lf 79790579942186610048679940) (lf 13422362659) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7379481342685233922078) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 747682759824424974) (lf 110514274869385) (lf 110514274869385)) (node (lf 210015244697710) (lf 10067181590) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6420178585566483398790) (lf 6715398548333900709904) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189333009) (lf 1008906378532012072) (lf 26941189333009) (lf 26941189333009)) (node (lf 16309215443) (lf 792723704772952100) (lf 16309215443) (lf 16309215443)) (node (lf 3309863) (lf 13959594064) (lf 3309863) (lf 3309863))) (node (node (lf 99516071190661) (lf 900803493189976088) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 9371954891426951331886) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321375) (lf 138001997807686) (lf 15101321375) (lf 15101321375)) (lf 3539297))) (node (node (node (lf 1089541) (lf 819741997224189982) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 7822203199355556839452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 139653010145376) (lf 680003) (lf 680003)) (node (lf 140203773452463) (lf 7231862344203410636812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900803498022609028) (lf 15033172003) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10994736874783047434250) (lf 8264961087021922041886) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551710733) (lf 882790749048438804) (lf 59928551710733) (lf 59928551710733)) (node (lf 3227907) (lf 891795196571336726) (lf 3227907) (lf 3227907))) (node (node (lf 44533509398537) (lf 7527091316375616405520) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 14227767336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 91269867831334) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277113) (lf 891802893152731172) (lf 3277113) (lf 3277113))) (node (node (lf 47830836371475) (lf 7084360455804573614104) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 7896125296833490157620) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 106994141370981130044981282) (lf 138004682145902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3228021))) (node (node (node (lf 11074117765) (lf 123151745310760) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 7527136358968959959068) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 936833943771676680) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657385143260479536) (lf 738668407972724750) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 86321394720907) (lf 7526956208386795044880) (lf 86321394720907) (lf 86321394720907)) (node (lf 846773498378748044) (lf 8265060166213724373022) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130305886822541) (lf 1130517865746268182) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195149) (lf 114360350015526) (lf 3195149) (lf 3195149))) (node (node (lf 7674638247921714299016) (lf 9371864802941729341456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996881045) (lf 9371756733043346669614) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761433) (lf 1071953478740197424) (lf 1761433) (lf 1761433)) (node (lf 3293509) (lf 936845487301591088) (lf 3293509) (lf 3293509))) (node (node (lf 118209782145171) (lf 8265006119719660945432) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 8265042165009354391606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 9127264264) (lf 7852597349) (lf 7852597349)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 900827140072210486) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 139648446742556) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 1130500272888872972) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428660084791) (lf 129752305074196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7526974222789667537028) (lf 7084261372214724771856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318524510351) (lf 954858784151683112) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 13288128539) (lf 5436416017) (lf 5436416017)) (node (lf 3440925) (lf 15972810808) (lf 3440925) (lf 3440925))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 7527172397661583638574) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 138001863475268) (lf 1827027) (lf 1827027)) (node (lf 3359063) (lf 936856482552086596) (lf 3359063) (lf 3359063))) (node (node (lf 10330428896601853558792) (lf 8265096191712208519192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 792708308187611144) (lf 7047274567) (lf 7047274567)) (lf 9664225296)))) (node (node (node (node (lf 1138821) (lf 878301993364799516) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 864776894657396764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 139651667968076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 893029) (lf 6051171644292049518604) (lf 893029) (lf 893029))) (node (node (lf 79791760605869320014209030) (lf 954873077803057219) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 7895990176750040891422) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 1130512367651176462) (lf 14027399365) (lf 14027399365)) (node (lf 17114718431) (lf 7231862349700968775702) (lf 17114718431) (lf 17114718431))) (node (node (lf 783713206245908614) (lf 95667175669776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288719377) (lf 12885426216) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 1130512369127571492) (lf 64327135158341) (lf 64327135158341)) (node (lf 3244331) (lf 966760) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670533) (lf 1008889885857480728) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953443865) (lf 8264961099116549947444) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 1071971070926241872) (lf 1843297) (lf 1843297)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 918821190502998046) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 7084360458003596869660) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1130480481410842632) (lf 1728707) (lf 1728707)) (node (lf 139654017663150) (lf 6051207674188580175886) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5033287691) (lf 1008922871206674499) (lf 5033287691) (lf 5033287691)) (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 137998642249748) (lf 59928551661581) (lf 59928551661581)) (node (lf 3326211) (lf 96768029491236) (lf 3326211) (lf 3326211))) (node (node (lf 79724190736521) (lf 9371765723749927010320) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949585793046) (lf 1130534359494672422) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3350935) (lf 792724800862027814) (lf 3350935) (lf 3350935))) (node (node (lf 47832446984199) (lf 8264952076524132401176) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163)) (lf 3211639))) (node (node (node (lf 13221798021) (lf 1008901980485435427) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 9371810766343270563868) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1071941932593037320) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986913395) (lf 792711603501269006) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 5829873768000938803216) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877562298508) (lf 123155906297886) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854109071898132620) (lf 11006148635) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3408145) (lf 11811618864) (lf 3408145) (lf 3408145))) (node (node (lf 1204243) (lf 139647641436176) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 100067235512366) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295834777) (lf 138001997414456) (lf 14295834777) (lf 14295834777)) (node (lf 3227975) (lf 8781713125362212110384) (lf 3227975) (lf 3227975))) (node (node (lf 118209782145159) (lf 7896107267041817853976) (lf 118209782145159) (lf 118209782145159)) (node (lf 532541) (lf 117659958689846) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 9127657480) (lf 7315693637) (lf 7315693637)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 954863182198366262) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652258) (lf 9371909845535072895004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 936833944040112140) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854778423) (lf 747678905762365460) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 25840603766799) (lf 7822131135164449013776) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 819754091852234792) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556881) (lf 16846028880) (lf 123709085556881) (lf 123709085556881)) (node (lf 3359007) (lf 13154189380) (lf 3359007) (lf 3359007))) (node (node (lf 46731190509573) (lf 6420178589958019465240) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 7822338317239982850094) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 107762542346308) (lf 1728715) (lf 1728715)) (node (lf 3359067) (lf 8781587036667273412678) (lf 3359067) (lf 3359067))) (node (node (lf 1261038683667202056) (lf 9371954879332323426328) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4228309023) (lf 123158187999296) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 74773770469384) (lf 7449927719) (lf 7449927719)) (lf 1143993478645309456)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 954848888546983964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 8265105227498765598796) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 130307833233612) (lf 108861046964236) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 84122371432581) (lf 963882483530252364) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 7527082316872943042590) (lf 57728186064937) (lf 57728186064937)) (node (lf 936859236700815496) (lf 1071941932995690510) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2089153) (lf 8781442895090918227990) (lf 2089153) (lf 2089153))) (node (node (lf 26939175854093) (lf 7084360451406527102992) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 954873077803057192) (lf 4362477585) (lf 4362477585)) (node (lf 1531270608053633044) (lf 1130500274633703462) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3457327) (lf 966772) (lf 3457327) (lf 3457327))) (node (node (lf 7822230220957885309074) (lf 7084333434206809341976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 7822284277342989189172) (lf 516157) (lf 516157)) (node (lf 23623114832) (lf 138004547862632) (lf 23623114832) (lf 23623114832)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 954849988058832926) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 7084369465202851627036) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 16845438984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976881) (lf 96766553096206) (lf 7449976881) (lf 7449976881))) (node (node (lf 13624270987) (lf 1144037461594194016) (lf 13624270987) (lf 13624270987)) (node (lf 15906201765) (lf 9371810767442782191646) (lf 15906201765) (lf 15906201765)) (node (lf 130305886871749) (lf 10403102742) (lf 130305886871749) (lf 130305886871749)) (node (lf 3482023) (lf 114360215797796) (lf 3482023) (lf 3482023))) (node (node (lf 114908697059465) (lf 7822284257551779889168) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 1144037459110920232) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430036119) (lf 1130511270421233712) (lf 14430036119) (lf 14430036119)) (node (lf 3473729) (lf 91267250585638) (lf 3473729) (lf 3473729))) (node (node (lf 118207768879251) (lf 7527091320773662916632) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 6124994647185017716744) (lf 1892547) (lf 1892547)) (lf 3342711))) (node (node (node (lf 1543577607) (lf 918841538447507508) (lf 1543577607) (lf 1543577607)) (node (lf 56628540153895) (lf 9371846795140289593372) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 698136016963354636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852679253) (lf 90169885884436) (lf 7852679253) (lf 7852679253))) (node (node (lf 112709673787525) (lf 7084252365015470014480) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 8265105202209998159902) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 16845684774) (lf 53331750395977) (lf 53331750395977)) (node (lf 3277077) (lf 11812012080) (lf 3277077) (lf 3277077))) (node (node (lf 14161191059) (lf 5829873772398985314328) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9371765740242601426990) (lf 31339772698647) (lf 31339772698647)) (node (lf 1646745) (lf 138004682096696) (lf 1646745) (lf 1646745)) (node (lf 3244363) (lf 108858631045176) (lf 3244363) (lf 3244363))) (node (node (lf 7896026202252887867526) (lf 7822338305145354944536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 9371900852629469298742) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 6125057697579801018376) (lf 6778560549) (lf 6778560549)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 900806791724859422) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1130534357749841932) (lf 57729259970569) (lf 57729259970569)) (node (lf 13798700558169410289718) (lf 8781587009179482718228) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9961448974183116652550) (lf 810727101253877776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 954862082686615592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 15838961772) (lf 114912656949392) (lf 114912656949392)) (node (lf 3522847) (lf 114362497499206) (lf 3522847) (lf 3522847))) (node (node (lf 99516071190675) (lf 7526983234382605828120) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617260679318) (lf 116559910174766) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663131) (lf 1130517868967493702) (lf 1663131) (lf 1663131)) (node (lf 3539291) (lf 1062963868517335120) (lf 3539291) (lf 3539291))) (node (node (lf 10268876937) (lf 6715326497336932417564) (lf 10268876937) (lf 10268876937)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 882780300735184904) (lf 16040911047) (lf 16040911047)) (lf 878300893584719896)))) (node (node (node (node (lf 1597579) (lf 1144000075715338268) (lf 1597579) (lf 1597579)) (node (lf 10551816850382935736334) (lf 6715398554930970476572) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 130851279847436) (lf 7449927727) (lf 7449927727))) (node (node (lf 7379382255801213173892) (lf 14227767363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 7084369466302363254814) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13758980235) (lf 16845537300) (lf 13758980235) (lf 13758980235)) (node (lf 3162371) (lf 7305793441184017317910) (lf 3162371) (lf 3162371))) (node (node (lf 44533509398543) (lf 8264952072126085890064) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 13690830888) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 891803996086911014) (lf 14295802005) (lf 14295802005)) (node (lf 3359031) (lf 891802890870915108) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 7895990173451506008088) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 7527172400960118521908) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 10402840680) (lf 1843421) (lf 1843421)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 548904) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599102173218) (lf 7822239228152575868956) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377215173) (lf 882790748243132424) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726417) (lf 129751902421006) (lf 7315726417) (lf 7315726417))) (node (node (lf 15944059559941) (lf 6420151563962208682000) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906349233) (lf 9371846796239801221150) (lf 15906349233) (lf 15906349233)) (node (lf 114912724033677) (lf 1130511268676403222) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211529) (lf 11006820388) (lf 3211529) (lf 3211529))) (node (node (lf 114910844559501) (lf 109960827043856) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987297813) (lf 7527082325669036064814) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761493) (lf 1130517867491098672) (lf 1761493) (lf 1761493)) (node (lf 3178821) (lf 96764942549040) (lf 3178821) (lf 3178821))) (node (node (lf 100615582834823) (lf 7379562404179991855128) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 7896071254737473241142) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 675614717875765256) (lf 1990819) (lf 1990819)) (lf 3375485))) (node (node (node (lf 2617368583) (lf 1008905279020367907) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 9371864809538799108124) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035937878814244998) (lf 10403020812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537246853) (lf 9371648630159615164432) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169894) (lf 819750793317302312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 2056248) (lf 53331750395921) (lf 53331750395921)) (node (lf 3408153) (lf 13288128568) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 6715317487938654404632) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7822284274044454305838) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (node (lf 3178833) (lf 891820485338775620) (lf 3178833) (lf 3178833))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 129757741613220) (lf 747672308692598792) (lf 129757741613220) (lf 129757741613220)) (lf 878287698908119056))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 1144001175226744862) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532530700077023240) (lf 698140415144149006) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2056427) (lf 10066788374) (lf 2056427) (lf 2056427))) (node (node (lf 96216999387271) (lf 9664004112) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 900819985864507432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 2056308) (lf 5839167571) (lf 5839167571)) (node (lf 3326245) (lf 13288521798) (lf 3326245) (lf 3326245))) (node (node (lf 117110136283283) (lf 783709901133512728) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 8265096203806836424750) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 1071965573368102982) (lf 14832804045) (lf 14832804045)) (node (lf 3440993) (lf 1071986461069115496) (lf 3440993) (lf 3440993))) (node (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 116561655005256) (lf 17114341567) (lf 17114341567)) (node (lf 13282128667113555558440) (lf 891787499989942280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 10201096216))))) (node (node (node (node (node (lf 548883) (lf 878288799225069596) (lf 548883) (lf 548883)) (node (lf 1279055281468424212) (lf 783712100156768284) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114325167) (lf 116561923440716) (lf 17114325167) (lf 17114325167)) (node (lf 9224444023324234301610) (lf 1071931485487693832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760533807327459983364) (lf 13423108168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 7527055295275178770462) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 792718756098211854) (lf 14027399367) (lf 14027399367)) (node (lf 210015244697662) (lf 130851950936086) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 711647915559436422) (lf 7084333429808762830864) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288719401) (lf 1144014369366392872) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 137999715598372) (lf 14430134419) (lf 14430134419)) (node (lf 3326247) (lf 13959610448) (lf 3326247) (lf 3326247))) (node (node (lf 117108257235077) (lf 918817891967893528) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542185) (lf 7084369478396991160372) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114587351) (lf 114359612014672) (lf 17114587351) (lf 17114587351)) (lf 3162467))) (node (node (node (lf 872488965) (lf 864777994370547742) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 7895990175650529263644) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 8265105231896812109908) (lf 1614019) (lf 1614019)) (node (lf 139654017663206) (lf 7305649320498383061004) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1006739467) (lf 15033172035) (lf 1006739467) (lf 1006739467)) (node (lf 1433771) (lf 9371765731446508404766) (lf 1433771) (lf 1433771)) (node (lf 59928820162629) (lf 1130512368053829652) (lf 59928820162629) (lf 59928820162629)) (node (lf 3260675) (lf 936831192845123606) (lf 3260675) (lf 3260675))) (node (node (lf 10035244958226898321416) (lf 100065222246416) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282405043) (lf 14362001448) (lf 12282405043) (lf 12282405043)) (node (lf 1540295949585891398) (lf 137999850209318) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3359035) (lf 90167738957860) (lf 3359035) (lf 3359035))) (node (node (lf 30238650327047) (lf 7527082313574408159256) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 8265060178308352278580) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 138004682162286) (lf 1892581) (lf 1892581)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 123158389325864) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 105563585773596) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 1130517864806744072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1657385143260282928) (lf 7231862345302922264590) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9731940491) (lf 83572547584016) (lf 9731940491) (lf 9731940491)) (node (lf 1062952877965000868) (lf 9371864810638310735902) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132676) (lf 85222218334230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3244301) (lf 11140923430) (lf 3244301) (lf 3244301))) (node (node (lf 936845489248256140) (lf 116557896908816) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 846776247694688404) (lf 7084369475098456277038) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101239497) (lf 1130534360165761072) (lf 15101239497) (lf 15101239497)) (node (lf 3342661) (lf 936845487435808816) (lf 3342661) (lf 3342661))) (node (node (lf 100615985488007) (lf 9371810764144247308312) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 9371846809433940754486) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 8265096193911231774748) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 882790748511567884) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826975162455) (lf 9933078548) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 963865983540641832) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223377) (lf 13288824902) (lf 6510223377) (lf 6510223377)) (node (lf 3473693) (lf 966712) (lf 3473693) (lf 3473693))) (node (node (lf 46731190542357) (lf 8264843990133075312664) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 109962840309806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 1130533261996294212) (lf 1827019) (lf 1827019)) (node (lf 3408215) (lf 1071964470836527172) (lf 3408215) (lf 3408215))) (node (node (lf 1261021641035644936) (lf 9371900836136794882072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 882780298319167496) (lf 7047274535) (lf 7047274535)) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 900805692213231644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 7896161338824648720460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 893005) (lf 90169349013516) (lf 893005) (lf 893005))) (node (node (lf 79791760605869320014209028) (lf 13690830915) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 8264925058224903012382) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 936833944174329870) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718399) (lf 7305649325995941199894) (lf 17114718399) (lf 17114718399))) (node (node (lf 783713206178758790) (lf 8264925050528321617936) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416572945) (lf 1008911876090232872) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158293) (lf 1071946881670430756) (lf 64327135158293) (lf 64327135158293)) (node (lf 3309867) (lf 130857722298476) (lf 3309867) (lf 3309867))) (node (node (lf 117110136348821) (lf 1143997876691861528) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511056563710617616424) (lf 9371765743541136310324) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 23623114832) (lf 1130534362313244752) (lf 23623114832) (lf 23623114832)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 918841536971112478) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 98966515908636) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1130481580922486792) (lf 1613893) (lf 1613893)) (node (lf 139654017630382) (lf 6493929531958414721038) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 7822284265248361283614) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531386436) (lf 1130533258775068692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 3350935) (lf 11006312484) (lf 3350935) (lf 3350935))) (node (node (lf 97316511015053) (lf 7379562399781945344016) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308953267) (lf 1144030862041055272) (lf 16308953267) (lf 16308953267)) (node (lf 14430134423) (lf 137999850324006) (lf 14430134423) (lf 14430134423)) (node (lf 3375425) (lf 8781442903887011250214) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546404981246148614) (lf 9371756720948718764056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 139650057355316) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 6493893499862860808200) (lf 1876131) (lf 1876131)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 1144009971319816227) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 1130534357481406472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7718199347) (lf 792711606722494478) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472331) (lf 6420169578360718196752) (lf 13758472331) (lf 13758472331)) (node (lf 1062952877964951692) (lf 139648580960286) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854107422429315212) (lf 11007123492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3457297) (lf 107763951239216) (lf 3457297) (lf 3457297))) (node (node (lf 1543675923) (lf 8265096187314162008080) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 7822239238048180518958) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1745049) (lf 138002668585016) (lf 1745049) (lf 1745049)) (node (lf 3293511) (lf 936856480001851448) (lf 3293511) (lf 3293511))) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 963877534855512118) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583015338118) (lf 783713199668396062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 85221547245580) (lf 57729259986953) (lf 57729259986953)) (node (lf 13798732086116386390102) (lf 792714902036152340) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 25840603750411) (lf 8264852992934283558928) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971431) (lf 864790088797028392) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085524113) (lf 851995) (lf 123709085524113) (lf 123709085524113)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159))) (node (node (lf 46732801187861) (lf 6641539518842936737816) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 7896125293534955274286) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 138001863573572) (lf 2056403) (lf 2056403)) (node (lf 3391835) (lf 936857582063714374) (lf 3391835) (lf 3391835))) (node (node (lf 84122774184073) (lf 711654505716105244) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 74774709993480) (lf 7986798663) (lf 7986798663)) (lf 878287699444989976)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 1008892084880736284) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 9371909871923351961676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999))) (node (node (lf 110510650499205) (lf 1008918477656555596) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 98966650126366) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1130534357884059662) (lf 1663051) (lf 1663051)) (node (lf 17114603713) (lf 936831191234314262) (lf 17114603713) (lf 17114603713))) (node (node (lf 44531361898509) (lf 7527082309176361648144) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460911) (lf 963880277192015912) (lf 12953460911) (lf 12953460911)) (node (lf 1531287650685304852) (lf 137999849816102) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277107) (lf 747687701855387684) (lf 3277107) (lf 3277107))) (node (node (lf 7822230218758660702340) (lf 7527055291976643887128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 7896071253637961613364) (lf 499763) (lf 499763)) (node (lf 23623114832) (lf 130852286480488) (lf 23623114832) (lf 23623114832)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 98959536488483) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 7379517370382741323804) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1130494775062216712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944145) (lf 9529917454) (lf 7449944145) (lf 7449944145))) (node (node (lf 7453250302387237781643) (lf 5756068777307456864272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685025445) (lf 7527172388865490616350) (lf 12685025445) (lf 12685025445)) (node (lf 112713566560397) (lf 16845553686) (lf 112713566560397) (lf 112713566560397)) (node (lf 3514795) (lf 11006705700) (lf 3514795) (lf 3514795))) (node (node (lf 114910844559503) (lf 8265006115321614434320) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638464533) (lf 6715425586424339398702) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 891809493645049904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3506497) (lf 891809487940681776) (lf 3506497) (lf 3506497))) (node (node (lf 87421443301511) (lf 100065759117336) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 7527136373262611120182) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 675614714654539784) (lf 1892515) (lf 1892515)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 112160655638556) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 698139315498287116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679221) (lf 91269397528596) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537279629) (lf 7526974222785304559632) (lf 10537279629) (lf 10537279629)) (node (lf 61026184060943) (lf 9371909846634584522782) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448841) (lf 11812429872) (lf 5436448841) (lf 5436448841)) (node (lf 3326229) (lf 130853695766576) (lf 3326229) (lf 3326229))) (node (node (lf 12013723795) (lf 702645107438092312) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 7379562416274619760686) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008923978503880856) (lf 16845275192) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3391821) (lf 114356189265976) (lf 3391821) (lf 3391821))) (node (node (lf 7896026205551489900678) (lf 7896125281440327368728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581245) (lf 8265105215404137693238) (lf 1581245) (lf 1581245)) (node (lf 15906676933) (lf 738665109437841416) (lf 15906676933) (lf 15906676933)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 918839882200645667) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 918821190502776862) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 137998105477132) (lf 57729796874249) (lf 57729796874249)) (node (lf 13798732086115580952630) (lf 90170020102166) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 87420906365067) (lf 819734300642836496) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 1008905279020367912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734800) (lf 16846258284) (lf 123159329734800) (lf 123159329734800)) (node (lf 3178789) (lf 13288407110) (lf 3178789) (lf 3178789))) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465886920854) (lf 117659421818926) (lf 104465886920854) (lf 104465886920854)) (node (lf 9224371956932425629850) (lf 108862053875782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 1071971067906293840) (lf 3318163) (lf 3318163))) (node (node (lf 84122707067016) (lf 7084261378811794538524) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575607) (lf 9371909865326282195008) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 8781532959386884407304) (lf 16040911015) (lf 16040911015)) (lf 900827138058944536)))) (node (node (node (node (lf 1335443) (lf 1144021518205829148) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 7084333436405832597532) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 8523735087) (lf 9396207628) (lf 8523735087) (lf 8523735087))) (node (node (lf 900799099506311300) (lf 14228676692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 7527091324072197799966) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 738675560972320788) (lf 15772246155) (lf 15772246155)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 26939175837705) (lf 9371756716550672252944) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995960976) (lf 954875276826345512) (lf 105564995960976) (lf 105564995960976)) (node (lf 990909030104334484) (lf 1130512369261789222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3424567) (lf 90166933258276) (lf 3424567) (lf 3424567))) (node (node (lf 30238650343447) (lf 8264925054926368129048) (lf 30238650343447) (lf 30238650343447)) (node (lf 516139) (lf 109963242962996) (lf 516139) (lf 516139)) (node (lf 15101305041) (lf 16845291624) (lf 15101305041) (lf 15101305041)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1597480) (lf 11074084997) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 8264961085922410414108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907571875973) (lf 1130511267736879112) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726385) (lf 130851414065166) (lf 7315726385) (lf 7315726385))) (node (node (lf 42333143965709) (lf 6641512492847125954576) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906250893) (lf 112160789856286) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323533) (lf 891797948437413910) (lf 130306155323533) (lf 130306155323533)) (node (lf 3293449) (lf 96768163708966) (lf 3293449) (lf 3293449))) (node (node (lf 114910844559497) (lf 112159850332176) (lf 114910844559497) (lf 114910844559497)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843415) (lf 96767425970224) (lf 1843415) (lf 1843415)) (node (lf 3195205) (lf 936845486496284720) (lf 3195205) (lf 3195205))) (node (node (lf 118209782161559) (lf 7527136356769936703512) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 8265006136212335362102) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 90169080578056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 1008905279020490804) (lf 4764852231) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 738675560435449868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724904574675183108148) (lf 108861583835156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112710479093893) (lf 711647908646338576) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 900815587817930792) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436448785) (lf 13153894427) (lf 5436448785) (lf 5436448785)) (node (lf 3424537) (lf 13959299128) (lf 3424537) (lf 3424537))) (node (node (lf 29139004465171) (lf 7084252369413516525592) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 7896071250339426730030) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 936856485035114564) (lf 1810635) (lf 1810635)) (node (lf 3375445) (lf 8781541999571487998020) (lf 3375445) (lf 3375445))) (node (node (lf 31337759301653) (lf 117657945423896) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548445) (lf 7822320312737077985344) (lf 1548445) (lf 1548445)) (node (lf 1892455) (lf 747672311913824264) (lf 1892455) (lf 1892455)) (lf 711647910458277904))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 6641611579735509680158) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532530700077006856) (lf 10403037198) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 25502318652) (lf 107762206408726) (lf 25502318652) (lf 25502318652))) (node (node (lf 96217938927759) (lf 1008885487810969616) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 918834384642424872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1269878) (lf 14430150867) (lf 14430150867)) (node (lf 3162407) (lf 13959495760) (lf 3162407) (lf 3162407))) (node (node (lf 86321931657349) (lf 810731499300388888) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 9371900848231422787630) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 1130534361642156102) (lf 14832803997) (lf 14832803997)) (lf 3473761)) (node (node (lf 1302683) (lf 7822131141761518780444) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 117661166649416) (lf 12819292335) (lf 12819292335)) (node (lf 7449976939) (lf 8781541966586139164680) (lf 7449976939) (lf 7449976939)) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p28733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a431550b587720bd236cc7b90db142ce1aa8260a15b109c02390ac8e8b1d3c3a28674811b08b404645b78b6a16dc01150b185a20422857c42106ba423c8529097a12e1d3a856c4c50895130e26184b70aed42ae2f58454a1531cb43da47458eee1eca355c6ab0e891eae3dc87aaa0db02bc0978108811f08b402b808d8be241b2000c08d0002023a853c41f005a10d233bc6030c5519ce37186ee8b4719dc2d18672a14b08b42f9826084e308d413850a385a6097a850c409213f162c112509d8f2a17f236dc35506761bfc36d509b8a3a064a84cc73f0e95425e3bb87048d83170c2fe45338d821cb43a884548a5f14cc2978576a12b17f48228790a1270b5412f46f580f21bd2848c35d0db5423e2f7852508ad423683e80590f2a022c35fc7770d7d422e0f9837780d202821bac37507620dda390c22b0e411b6e11686daa1130b4431646cb8f5e1b2a843c00f0016073a7f5c00b03a116f62de85b305ce01c413746db8bce018413044598852116222ec22d029e077c1aa8261035e1c0c3cb86da86a301cc22e434d86a20ea41a641d780f23faa0e9c1d7002a074a842d085210e3adc1468ee0a10f0a4414c8eaea10b37346e2828f1b7d420e1f39028a1030e2c1be8387136141fe0a881909f63006c0668fb0a0fb17942fe4227875a0e9c2c28226a0f70ffc1b7507982a2074283bc4e709be302a83ac6790c593e9e7d382e0a0e717f43a4c7910f721d2422a423f845600c411f4f4382a2065a7a0c0af02113cfe7a08f430c623cfa7e1c1ff1f8615da812c3f920491cae3eb83a50e761caa1b1c3630fa21c7e3db871e842707f41095071840607f407245018a02194a3d1c7bb0f4541be11b82a90045415e02c9056a0db0d5c130506b87f2106a834c5f308ab108422a50678842019422b5065864e0f12831c3ad077e0b12830c04b0325417e11a85f70b7d417631786ba82b305642978508a0b71a3431646f981121be43dd86bca0b318bc3c8475da08a1d7282bc42108aa022482ac7490f721aea621c47708d6310a829c2a705e9355e6ab833719654146289904f8f861d8e3db8762a09b109c248804108991efe1f2840e8d631efc358904b8ef6164a824c3cb082110ce20f8432a08f1bdc822c7b90e91410e82190451d8e09d475b504585160a0475550439d5a3b5413d8ebea0830d5c57e503f845608fa81ec069013940ee20f85c708e210ca37dc6c70df540e631582a707891c8619b85c9006a090237fc3910dfe1ee4390503782a2064a81ac225081210143164fad88023eb2814d0290b2540ce2be8439099140c60fd83ed033e0862817c3e5201140b61e6902b8b2a40a620990278f021e0c39b422583fe0892812c2a7062e0bea0cdc60f1f3d06562b1855b044d02960ca800f0335028e052800b01451a8e02584488d43002435186a0a047181425050218b2a407e344901d9f221de280dc3171fa140663be86df8f6e1b7a80bc4070d2140562e4823ea02708d413750038852400a808c2350bf209ba176c0b305da0412807c57d099940361938370a017012c0cb5009879a104a391d0050e451a4633c86908e4b1e5c392426b846a09aa22dc42908b51e9e2138233009a008a355c6ab0f4d325664b8c950aed401e2ed804d089540163dd86f888b714d4243845aa00714d4243845e8dfb054c1e246af8d5e1bf236bc6af0dad02de10180b6a00310a422d4fff885211727fcc5f51fe317e417b46f588523fe235cc6f50b2a1ae43c246ed9fe21bb27fec61705f53fee3bc859484e719e413985f70d213fe62fc845c9fef08d41394ff582a2073a7c2c57b1f093fce1ef82109fe31f343bc4187831a05ec011417782ee061c01142118afe0842230c42908c11dae3b585949fdf10a42fc84609fcf07f47f34fed846a17e413946c78f5e1b1a7f2c1fd1fc91d0e0b887430dab1e5c36a473f8f761cfa7f5c5f904e11d963e687649fd31b8c3bd476b9f361dea3b4c7830ed51ace35987689fcf16047f2c3d904253f8e1eb8fca9f0f16047c34fe18e7e1eec3c94fdf83fe080c083479d8f3a191a7eec71b0f6e1f0a7edc2a705ed3f662d985b90c4d3f5e2d385a90c4d3f5637487c68f9702e43048fca8f3b1f2c3e687988d6b1ad43ce4fd39f221ef27e8c3d708353f3e06f82129f9b08dc11c83c49f970a9c1654fc984f63af27d7c3e31f5d3f1e7db84108e171cc4371c7c10dc51b467db840e8d6f1adc368469f8d3e1c2c1524fc58206089a7e1c15904491c663e087189f8310ac21685769f7f13f4295479b8f36192a7dec31508253eee1938fb9854e0f6c1e2420783f2081a7dbcf9b0e613ed61ee8181082d3ece18f82ca9f63084c10783dd032d3ebe19183629f5b07fc0dc82249f571bdc317c7b90dfd18b631685b10c5d043671f810b8216004c0864fa98fae103c39cc6b90e711e1e34f87870b493e9e34487d30e2b1e7c38a4fa585c21e64388c7cd0e213e8e0a880229f4307fc1134f9f8c8e3e76340879b8f363e6e3e087be9f3307ec18a83e70826086c7cbc72f1f2b1f343764f938faa1bce3c186f29f231f343e54f8f81720b2a7c6c3d508353e2e1ed82c69f13104c3e587cd0e5d3e1e0fe80e31f0b0f7c10946e98d6e1ba2108c1fd0306084220bc1fd0421105620b839508293e0e0fc83cb040d3e060fd83e704313dfe1c183e30829) (ReplayFast.packedGroup 6 0x439a268c5e7050e097a265c4cb0abe13423dbc5f300ca0b543db4e438be6019431790b104bd38c62e390c71ced38b61798e298bee3fda167c151059e41e23d7c2f30f5d388e20083728e9317943a440f381e638c2710c5930e1a1dea707c1512015383619383468ea30cbc280474d82b6008a079c74d00be3ad40798e0f00d6118c75784911d6e3ac484a82950ea11e2e2aa809a8ea318dc3a8475d8b6218523a8ceb90f623ab23a6d10d1d6503ce0798eb51d5a190c75b44e9894e40ea0a6d0690eba13a2079ce0f1d6a44340798e431c96392487c84911c8e118c2aa814c8d97100c1e2414d8b8e1b2c73b8e0d029a1e44317878b00d238b48598e448d971cfc3c9814da0fa0a1472240f3a21a383c75a84911d56118c75980f31d6e41a43a887071e4a3abc02e814d21663a32079d0690e9a1b2c3a8842100ba08b403481f30f163c8c71180f3050a3c6c710414d8b8e0a142fe87930f221cfc7478e7700d207cc3c58e2081e701a43c58e29014e03cc10b81d120f20534735802f0d59444e3718f82a2230eac1094e8f80ba18bc82290b320d23a3a887c061216544362458e0ea1fb17d42305099a08a41a284ac5e508aa171c84a508d8812389e2c58fa09c4b171c2fe4e219c4e388471290690b8e411480ac79120f93c6e02e80a7022e41a4846874d06a61b2c0e9821701e5388e78f8e2321323c6a7e2c17d02b53aee2e285fc9cef00cc80a4e0f9d76383c7e290fd1ced442e2e88434a1fb27245ff81a303422f0487e8ab8a213068c22b51078a3a1132882c2d304bd440e3928008a19b433407a4f258bce17cc792510187b2105a87fc3fb044143f62008220a1ef0ca40ad50f180d6027a86cc32d02b5433636586a4a13300cc80a85e5213142be03587b09d773f140fa834d173e3abc72a833b1d7542962c282228d43053c01780a70d41428e0369000a12f162c1144fc59d6a425c0368fc4a12f3ad48008fc49e43127405b4d0d9a1634342bb4e0fa12e01a4845800f03aa07442008eb5008200ec7908eb51f42156c2b384c917f23ac42548e0ea12f3ad4845804100763c8404a893d1e4738c408b8e0e9e4301a48008f231e4a11c4790508f80ba0b4c2f3825ea11b41a484b90a4a02b12a481d4f2388d6119479147cd80be1f323dbc7b720d13f3e2eb844a9f8b3adc2358eb29f5f031401147cda0d217cc16987b68f8310043ddc5851f411ee62bd820e8f6f1d44383825e8f630ba43d7c5f720251b5636a80088f3f17e422f479788de42323c7c5e721b109ce11a82728f1b109c87b478b807643c23c4c053219919d61ab86748dff015c37f478380ae428a3c0c065215d1dde210908e845708ac80a421b83f6086a3bac5811f9d08f6115823c848708ac121424184560902104c1f9041110de20f84368ee70dec7d7421d83f6087210cc1fb0431098e116826288af108422b425f845a097a12ec22d04b91cee2028fc48dd71cec37546d38e761b4a387c7830e1d1d6e3c187808e5b1e0c3ad46ad8e5a1ab2354c7770d511d3e3bb874e8eb31e7c3ac47538f3e1d4a384c79f0e111b3e3cf86ce8e371edc38d470d8f821c321d2c7c107491d5e3e087568e2f1f3438b471d8f9a1c72192c79706491dc63cb87b089331ebc24c46a78f5e1a9a362c7bb0d891a763dc869c8b4b1e3c2d2476f8f1a16923b6c78b0b491d563c485a48ab31dd42ac47298ee2156238bc76d0ab11c3e3b985588e1b1dbc2ac44998eaa12621d2c72907490c9638b8324854b1c3c15246a78e1a0a92004c6a700111a9635280088d3b1a7400446a98d520022356c6ad001142e60fe90b8a157017c85550a580ca42921a8c42906a1140633d85008b9f173c11f4159885a0562834c06520d1408e21590228e430a3c39046a3884e1a8a0cac3fb0329406e1fc901a88b701dc22d500380ee400a176c07105d93e160fe8f8482b708040ad46538cf6194a136c23504d9128621584a0841b07f4106420f83fa083a10ac1fd0429092e119824a8893109c224444f884e113a303c67d0c0d117e214845e866308e41984509885a1422111c1ff044508a60ff8228844307fc11050fb87a619fa225c4270895111e21384469fdb01e47f65007884e401a87cc05f00ca390a87bc4bd089543d61dc83b306e109be01185b504dd43ce0d88022a1e304e404d42cf81ee008a130c5e7045a416413042c985920eac1674485890a3ffa877c06d21db17d47ff50eb8c06185284cd09908a942b62eb90ac9f770ffc7dd50e980820282873c333032d43963bd85908e0f1cb438350b3850a42ca871c1f5007a436a870c49d0999437e0208491211543762c390168db70a1436d50db80d6028286cc285011a416682c85fca1af026c006810897870d642928bc29f6316047d847618f821d8286ac70b08193fbe03c8fee886b107c21a50d3845a0982859c22d0bce42ca868c5e508a9433e0898088a12708b484950cd8bce428a865c0b10aed43262e2907ca18f3f8483e50c5a0ba021222ec06108b919d614180570be219d237fc1e306761bfa861c5d10a22197a37fc28306ae1bfc04646c98f721b2285dc1f521751c9e3e687270749428e116827f214543062dc862aa15307d401e809c83af08d40eb4675811a193433a90a90e0d42fe0f780a0a17b00f404d50bb807a0282226c427089942e62bf820ea16f)) (q (ReplayFast.packedGroup 6 0x43163218cd69a0720fc0114c839a060b4c6414ff1846600fc0114c6784fe17cc82b45ed811241742f64c5f80ae43142f64c4d828223ca3d3c7a719e13106013802d18cd1bee37d80c28f4f0efc10083ad0406317c6268ff10f4e30f623190ed187a11d423791e8987b31042338c3c9fe3317c1df8201075a080c62287a78f4e0b12622cc4508ea11dc6af4c45988a11c461e4c4d877e0eb41628c5f19ae3fc431c8c4c9fe3080c10087a719ae11d46b6c6391ad134361df83b5040607fc0878ff106a1317e66b8c33052e485462f8d0d004e047c6b6920f242247ca907cd6d1866335c90a8297077e0ed410181ff090e483c7ff85f905ee043c0a0521380a601548018c7ca3e718e46be4d6da42a080c1008c5f0f4e35b48f48c3319ae343408f802723e60a5c8fc92130bbe17dc68e8057223a022464586bb0c5e1e22909c5c70c0618ac6c185e3213a009c86780891916015c1798d1ca3d347e46ad4d6d9866335c90a8c5f1a1a047c013820304021e9c14b805901121afc3ca91e920fa17146b651e99866335c90a8c5f1a1a047c14b802723d1343610182010f4e335c633920d1a1a31ca906c63919ad3436016920c98bf485466b8c330c72343462f8c73005648368fc8c69241a484a686ccd70c7248546198297242e343402c9151199d485e8fc8cf8a41b04447ef920ca42b335c3218ceaa407480c65d5213852e4842686c2970aea15ac2b185711a1a454431c805700a635f468e87af191548462f29056a41f3f7c2438cd711f6483608c811f18a908fe145823ea417016422b5209840207f40248192a40f180c82f52058bae47f2901c20103fe14d40e85201848a0b128ffc5d7091a47f625d844a8b6f080410185b6a3f70cdc1ab8aeca3e7335c8f98cf4a3f3121c87651f7814e045406151f599ce119c67851f38c7e33c28f8c46308ee45346bb51ef840607fc179810e990b321416b82d31a5532162ba856b0ac615c464282d51929447610181ff021e3f7c1688111223947b682e8088a3d70f9c20851e980b217942e3909d011144f62fc80792279479e11b823505e947960e181c90045478e213842b098d478603e812aa3bf10042c481cb0449477620081b9044106ee2c481bb0449476e20081c7044147667f48592a3af3fa42ca46d38da61e128eac0df0429474e10d91d18dda164a7b1c4f9099538067b18e0108d23daa28bc04b23350bf627e851685f30bf41d982f8a39f060c85c51c187ba47028ccd1990d0147362bd8fb4a3971f4434351c981b2083a8d9c07104d51f0e8d987c2a38f187c8e2c3f50d11470e1fc831b083547060c0820ca37f183c26d879ca37b05741a54ffd81ce3ff28ddc07504d546e60ae820ca36f03647f351b58cba0d028d9c7630a2d41ee132907aa3631aa43b751af870e1efa8d6c4f1029546ae1e8865d0cfd14ae3b4852aa3530f7c06b820d02e605fc8b1855f0122008c8379189026602da8d0c0d32341469e1538319080e0bea8d2c3870622103a8d1c61f0d1146860638022a33f0c9c1a5519d8ace13328cdc5d70899466638787c6a32f1b4433f5195881e464e7db86808e5b1cb4257434187a20d0433f51918bee09b28c6c3df2319463e281815aa31b15ec8b1518981ae08348c482caa317461c1625189858a05fc8c3c5d9049546161e991838c121a028c0c181069545fe0388022a2fb187c3ce517b89be066a8bcc067021d45de024824a8f3b1e74344517587ee106a8b9c5851f591cae33583230e5545962029164a2e33e4c10d4fdd82ca081a1a0cfdd068145be1dc82c6a2db063c20b516b9fa619fa289c7630a251cae395868aa2d30fe417d51678cd61a1a8b2c0ff0f751b7607f82fa83cb1b740f247698ed21f52396c72d0f8d458e06b82128dbb1b8c36e5161858a0aac30a515f833a0dca8aec57b0425456e03b9000a2b307bc83c4723a24a0ce4391515780a604640425155841615da7d1c06f1f45454e2f9825e82a7054c1984e2d80e238b28a8c02b023e1be411f514f9c5a0bcc0e5810ea29b01cc876510b8a22442a3d7c0710f5d452e3ca91498bce17f28a3c6bd228b401411550c18b6643028a1c419078944a62ed9128886b175421a51418b123e8289fc00b049544f62ed804d1d6544ee8098fbb04e11d9e3b38526a273011c22451078906441a89bc11920ad08fe2e4823ea26b176c026844ea0470fdc7c640b18162408a899c02720ad44c6016808aa25f0554284512d8bc217f2867c02700a6433a895c53509061e7a894c04d089941b6173906ca13b1afc84e512789021e32849c51d0d451e36023878c8bdb17b484951258672449288fc5ed004e044c88f51258ba609022f5c5eb004e048482b51238936181a890c32706e51c8e3918390a23f0b6488ec0892237417412f50ab826e0422043c0532156415404351198d3a1b0c061503d83e640f2721c067025a02bc721511780c20d5486951158a6a428a858c03908ce42c41204e4b9c961e4a3c5c78b013d443619383ff06e543e62d38ffea1cf0f6c7e550c781b6132a0dac1b502b542ce14082d315bd42c6802879320f93c963a386af04813c8e034809a9e3707bc04d4eb384e2404c7dd824a9d5b176c1254e8f87ae106c746c3b3059539ae035809a9c9740141204e4980ce026a723c18107ba39162c08416886b00e421a82410a16) (ReplayFast.packedGroup 6 0x57c0d78cba8bdb076c0ee92028ae310a49178cf5244a48b468c81310586179c6448d090f0611560158fab045503d6678800119ea03d48628571005a00ac22a8781189915c686280f5000233d42b886af0d9217b4357842908a2489402391e91abd1b2600080f50ae210a43649225008e35b469946c9800203d486285710d5e48bc67a86c90f02363431c8d3a8d9334cc68c86c900ae34cc64481190e8e02223c0c5d7224d1d1e6998c850e8d1abe67a8c41245e002c028807900e641c43c482c3022248143c08d088ae3431407a8001245e33d41df83b50d5e15c4005805100e60bd43c49239245a044416180890df2341464187468f1334ec3c48d208ae31abc86280f5000233d42b885ed8bda348402b8c568bdb0efc1da92390bda0bd262bc5e718ad1e26647811923da1e2262bd22f19ea0efc1da9239223a0bd22b8c6af218a03d4000922f077e0ed417b85711a2634ec6a284871a1a321c56f45718d9232142b880530e8e315608c80888e8f1aec31784d11a551b2607385718c7215c2357d0c501ea00043578cd70e8e01e408c86c88e8f01e48f791f91a76046464746afa45e03d421492250002011403c90c50d5e1af4802874723f208ac75a474780f20efc1da874705f640423a3c0e70ae218e42f68d3a8d5f17e403c808900a61abc8f786c9a41a15c2357c0532426323a2b8c5750ad6158c2b88c950bda363222ac2c31a1103d60008cf50d9203d422a8025005a00ac01486af098a3382357c2c31a12327c2eb851d089d11569178cf503fa080c22a864318aa0444072922d18b20b0c3a386af1d693156321845518aa315a62cc4a32492310262bd22f19ea35cc916813119160b0c0298d0b0f03451c0444455808a010c005922f01a61154802822b199d115622a820103fe1af43a58089011604640ed8ce70bca115c2908fdf03a231ec0ee8c7c88ab080c0ff805900ae014c68e8c8b05e6041207ad22f19ea34dc02c845501ea022435e9005245e33d4161822b1a09115602c8cf503fa080c0888455004a00b407284c51a651156088922f19ea07f4101845501ca48b425184c51a760b0c699903b1a0a1d1c357c6af04551b260008cf50d9204443c08d3700b2315c012845498af351491686371a7511562f2922f008a11546824781822233d42ba856b0ac615c408c81250c7232546c6922d00163f7a22ac22b208e1152364c0010d921e048f98c55a45e4842626c2c31d69310625f84c51abd1e0667a802b0c720b0c68746c9800248bc67a80f5241d17b60988fde81eb00ac1618d0480031e9c07a8071000217b46958d128bdb48bc3d380f500e2000467a8c4d0d9217b43c0802718c618e463947818bce1e9c02891fd245e022435d862f09a21e0416a90571a6d1e0691785e723fa415c6be45ed8f4e01448fe8d3f18de34946cb80270bd91b263d3800b20c61b249218d768d9311bc88f4001989a1e9c0058cf500021b248318d63223e35da364c0f50f4e01bc0388c4d00a247f491786c90f0231a468e8cbf004e022435d862f18b11e0691791fd0f4e313407a807100de1b2462e85e5245e44ca000c7a701ea01bc0388c4d245e315400086c99aee349466387811b39000662680f518aa1e9c028800b23fa48bc36487050d7e02240008c41004e00a40ed909b18ad1b269178c4d01ea31543d3806f00e21b2468e8cbf18b342446c146c98f4e03d4037807100a247f491786c9004e022435d904518b2190c6908cc30f02364a62cccb90eee352262ad1f11b0e11bc6b946c998de31646308c7908de1e0207acc4d0f4e01448fe922f19ea418c62a8d771a6e322c63480a7223e433c35d862f0d92423c68e80f505a20b5c6be85f70ced447e23b8d7308c611d491e8d5a98ab1e9c02891fd245e491423785e522661794237922f18aa14cc88f52498b8e10ca922c7a700a2002c8fe922f19ea34fc6378c93004e490c04486bb0c5e491466380751a4a491e2f98782a48b33d463787a70016490c8fe8051245e009c04486bb208a1ddc6ce52439ac611b46c34d6388de11a48ff8d62a41f483c69b8d3f1a8a178482b4c4d989a418a902c4812409490669f84751a65321e16c8c869a57349431c8d2aa477120491e511fa19e3172626c7a700e647f403d922f189a34fc88f814511f9447e63187a700e6321c03c8d1300a248bc67a9241223e48ec6a2524188c611d491e8d32989b1e9c1da8073077e01e417a91fd00f648bc91d8c85189948fe3b58680a47b12ec803523b876a1e9c03983bf00f20bd467a92398c0617d4315522fa45e33d2918c071246148de0878142a46b012c84d46ab8d56430a919c5f705d219da918c20303fe0b9c082522f99b633c41478295199e0aec66b522d897e41c2096cfdf025a04cc3d3522b89c22d9a914c46908a9489e09d803b013d48961008203046a01e401146f98baa00e437c903ea4470bac0855221853207840004ff18402080c7f84fff8b6e3ffa8f8c46d23e1487e005810ea43b01c4087521b87a61a0290ccf970821483e69f846f1a6d404603c9010a13708040fe909a8bd711b42f546d58daa05c28fec7a719ae317408a811f18fe019c619483f8bae010424791fc8f4f0efc1d687a704660b123d3c3ad077e1e9c9078cf119ae080c1008023107e0a5466d51f5a3ea338290bc46b08e2356a907c03f0589))) (q (q (ReplayFast.packedGroup 6 0x45b60768aa4a2cf042c7118e36a2c7039c25a5159947e02fc5e551559f4202bc6cb51538b163eb28a8c0b31b2d453e0bc818b0045451e2ad8214a2671c2c209512b9f2e104a893cf970435448e1f283e7151d425e8f282248d1f0f6c1dc8343058902c60588c250d1e425a88fc49d1b2d442e13980711c4d441651f8d73142d425e6b683cd1c46425a85bc5a7216d1a3e6128bad01621a3a716ce2d04e601d4114468f8d1e44148854d3b859602e46478d3b147e28a484d8a16a23b2f2c5b8909b1645442e18f90b1220f0c547665105864e0dcc1b890c58bee42ce03a9012a1632f3c1c08b28a137093c1c08f28a12f3e6456650958202008a847c17500453f0e1128fc303a92f5e4dc8bd703422a92838c32b0ca502c661280b1175941b650b8967071a3b32355c6ab190d40ee01481e305321e5a6b9c3811d9902c6058903b1ae635b430483cd0cf20c5480b856b1f763f7c831d1930825415e7cd86809ae70f346b68679062a128c80b855b0ace15ac7dd8fdf08261cc439a86e31f361b3c2aa90570172323c6b95057899e123426650478e623e6c6908c0a982b348460a503b816240ec2b59016a07719e418a83cd1f76405c6b685871fbe104c39787311f2a3e6c68e8219179e06ac6104d1d9a422b12346c329004502c620386790c4a188c058868d0c12184c21e922f16511a363468679080e188c3128d1d05d210f41dd8cdb19a633fc1b88357179d347633c8407062a188c3128cd71d9a3eec80e88730702211a346c2471a39177615383db03fa16040718fb9059a0d0c10a443d91524072058c6230c4a185c15383db080e0f3433c868d087a182430a85ab048e0d241a685430a9615541dd83290a1202c41628301207502c6058804320ad10f627b88a9054e0f6c8238fb9203a0cac1948247059a10f42ee834d0162011c2a185550a12415e8aa8192a08f41dc675503ba0ee3e7a80ec3db1f723f3419585bea00722a42df4fff82f2008a35bc6b70e6d3f7617b8fdd05f53f7e1f383e315493eae1f28faa9fbb01c41384fb18e1610527d5c3e316a538460908e109e4b0cac1e24d0f81da086a21ec43d0bb905c6687834e800f001c0b84e3180ea09ca711cb7901da2b326ced2192061365e1128fa100de04226c9cf970819113e023844e9b1b006c0ea4d87861e0c245744d8380ce12d26bec06b04d535de367870902560a7405c823b059935ce05c8d7301c6298a6b9cd5f164641dc8f04d6d8b1610243484d699f36358e1e68d209abf34844ec4d5b8c4a16fa6a4c309205d318e2bf8c629a8b1ce42084d3f87ce086a69dc3df01c60b2a69bc0e71f4134ce31191229a5710041e24c7d87ba31f2692c1ab04311e6e30784df0f3634820c7c3db031e038c10a4d218c1e1a0268ec43b0bb934661c684149a2716fc13383709a1f0ee41664d0d86860b32685c2c9059a0a9c18f4d09864e388a682c3dd082d340e62291a88e9311943a44cf585164542678c075229d331e2ea90b0998711ac7184cbf88ce425265dc00d1f6132e61f991a28483174c1204ca980b248a2652c3dd2301327e1e78fdc992b0174882432584620c92152c22f05491a7e117869e8d4f08bc35344998846126236dc1df0db5324e1f79166991f0f4c1044c8b80e241b236cc06d0db132260329152990f00dc8854c8580d24562641c3df22c531f62bf916c98f7012c8834c7980ee44aa639c281211d1dde031877698df0fec3dd477583fa1dd239dc1ff0e7508461ec82108f3f01e43cf4c6d87f606ea634c4db0b29318e20b8213015e061a630c18d0429317e1fa868698bb0f4c37191bd040d31660b38c5787a6081a626cf951f2208641ac8686988b035c8e04c418ef2164a61ec19f1f0130ce200832703720dca45fc38108291b56053802f0da922de0d08218910f165481087790c2e3e5481280e704351f362c9901d0d0d1e9e81385948f1306e4200836e8f070bdc17d80af22fd1e061ed916f069113062c08212817f02fc10444b58812425a1b3c4b5098215da1b2c367073a0d923a3c02b0b921e5a268c05709a11b662449226886b1cfc80284348d9301a40a881ef03a91abe2fa862684830cf412041af85b206ba350c58d0d3509861aa82608bdb12ec30a457180de043a096c5d500721aba000c571000201b424586c91ffd00060008c3319e204b467a86c90bda1a843d390ad0db2080410188871116008a36cd2171ae6119c6af46a18bda33c4096922f0db21a843218d728d43019c63f922f025a33c42f686d900d601a40288b13084248bc67a846708d6357c6908cc30bae4134856822d211e147463687010d4232a236ccd371a7611ac58945ed8d9233c40968cf5077e0ed441f85ed0f4e01ac03382f50e8e1b6466b474780ce31fa36cc06b23ea42cc669412da45e080410184630ae2124c36492151a7e35dc36c812d1a4a08d4681412d8db21f340968c928db301ac0338d250f9a324a364c00b00761e9a357d10b067a3c922f6c13b245915c60008c32835f0d745a640f581ea22fc0b388d081eb05bc0b488b6810b1bdc36c81ae800301ec9178cf5077e07f41da800101ea118c856924119e211bc23a8c451ab615c400580250086011461e8ca51a1235a468682fb0b923224029811905ae281c2f6808518be1af435d8d19200a1b642fc879f1fda0904801852106a6) (ReplayFast.packedGroup 6 0xa341418eaa8c93370413b8dbe8a5b14b414282831b9914b676382991b810e4e5748b0514f62cd41f5843c86d340347c98369179e2de412786950c5a3b2430f8c2486d3435c7c98c6d06022c14296864915d20fac6368b3103b602c41ed833302221a541c98b350e4a19ac649879d0f9e1f445918f9b0e3e391c50b83d3220e43ec34083212346182c30683690442019c3c5436987d62114421819d036e0da404f82590a9a1db432a8b2c8a5b3e4c86b8c6d060214b4324c69516622c1459a866b1dcd14b65828ae907d631b459881db0d2a2cd430f866b19261e743e787d10fa62c8c3718f9b0d661c5435a8e47142e0f4c64792150d02044c09080bd0c1a0b8c32483550f2e14b286bc111241e267c5748b5300fa0e1486b8dc483cb0f4c0f28206a41f483c90b9225137201f46e08dc5050a3732912c24f1b823b0414c8ec6a42f3e4c907898d160a0fac1808695166a187c3ce8b231f0e285c90b92248f3b187c30784df0f3948963168ee4a42f0f4c59a921500fe078c58c82070dc23e4464985431661485630f862d1ba1484e1a183c4a41f044486bd0d714a601a4194809b03aa00342c48d96a1af088403390d694a70f6c0348a530135480e1478eaa9cd70f6c7358a53848a294a883c68718ba1f3a7fec24f070a377263fd23118fd3e4e0588bec9c5301a40ea4d3b87a634ea3c0c2470f01357e1fd841a99e30bec17a85f7182b01ac13849cf84d646cc03a8220916b3e4c65c45dd80d638a221ec61f1a1e3e4c8e240b1881602c212ec407240502c67138c1504ba07f421e831501621f2439c85dd082902c621e8c1504ba07f405885dd90e6483c7dd906d0cf222d2058c43d04ba044419980b101460c5460a83cd082a1cd439986b50dbe17746788ffc8bbb26344f68d5f139e19e420385dd0bf61394304864a982b389c088843d066602c4051831f062a441c909838d182a2c62909c11101460c544c689cf010217ec6f2510782220c7c8834ffd87b63ff458c8e4500fe05740f6520f90060e3442350f383960dca66bc4ab0d01097666b825ca0db0c9c8de8fbb0cf6483a80bc3e30706104212ece2704b90d3e103815d069d0e8e16d83a306bd305603f8dc294a700f41a3487390e60e341c18b0490e726e41c0898c84bb30948368679080e09741938fbb10e615ac80b82e906e109768368679080e46a4088843d066609747ef92250e5e1cc47ca80b1182a259c529921700fe028c6e24c15879a3e6c3718c151a3933c603e8dc4982b0f2c7ef8111066602c48798c1484bb101c168858b0e7608947d081d50202148486e8cf105d63b6475f8ecd06ae168c2f889b90f6a0e34383825ca0db10f4088921522460c7c83683cb2425489620a84130796485e4b38383147d4856088843d063e3094836858b08123e8490a83271ada1ebc1b8521587963eac909c4131a761cc2908c3cd0cfd483e1938fbb07fe19f4689520d87b605c2901c6250c464072899d133017d47f63128d6ca3e713dc83b8edea3e3137c27b8edea3df2df41278bd2a21710242c5910aa3db0ecc16651678222459a8cec3cb017d45b6127916ca3072ba40768a7aa2b335143eb511d9f260862882c55d0ada133a823c7310825400e11c868c9ffb3484591443d887a389e341869a99af0c3c5944bc587d2447255dd1c51ffa086a439ccd919ad10f621e869a8f133e6c8c1443d862a044419980b107b610f40c08e4509f61e241ed81811c8a41dc7694789887a19e43c481fd1f760f344398abb1fbe104a55dc43d07b6060472283cd208d21ce203858b1ada0bac7d0443d862a10f2438cfd5191d10f633c8111066602c43c4843d07ce21c46198fbb1576139427c8cea90e30f8c2038679054e0f6c1e68fdf10e221cc5e281ff1ada13947dc86170c4a188c1958f9f0b7e182412382c705d6389a21ec789080e0f6c1e684130e5e1cc47ca843d064e30cc62e8a031aef457c10c443d879a104c3988789087a441468ecf9b0dc6323c34080b90c12439a21ec3cd08261cc47cd86e30e5e3e5439a8111066602c43c482a707b610f460a815d040e294c51f8a170bf6139404083810d0218246bb4c1587b647841a5834d04720cac15c82bb182a18943119002982b0f3408890dd233a34748ac8d251829467680b84f91037156c8ce443d8dc61e24203867923520f6c1e681ff1f9a468c21e815d1c4e081c40d9094887b1e24203867903fe47846b686250c4610f266bccd71f751e263c4869a9a773e6c37183db18ba323c34083b91a7547a633e82ab078946f61ed824706911ade35b8128a23b1ef43e48c4d1a8943ce0ae82069f6706dc8794d3780ce027a3c4cd3702220c543c4832722460f6c1e684130e5e1cc47ca8c5d194a46f45144d3b817218247d94d379a6e04440858e23062a0c7c71a4d378b16102469b8111062a3eac199868301620f3469d8b6909ca104c39a86cf025202045744e2da266081a69dc3151ada40bc204858b1c5a185c7d583150e5e1cc438886e31f360b8414f83db062a0f34088831f1a4244748c18d3aa3c3091c1a6478987b60c9c3c451d588de3d5a8ded181140546a610083291f7142560819094a34709140c2834ca327062c8ea4e4d9c9a46cc794518181da0fc410d4789880619e40ff878903720f1425a82a900e204228bfce3723663b028b7c24f1d81)) (q (ReplayFast.packedGroup 6 0x48560c1821497af48545eb4f99879a3e62954c57f042549369268b0515ee0dec587516781ba05fc1064e71801a459a736c01b002a0412734ce6d1ce209ec73452a7870e29ea952c1f903f6280a94dc58102fe4a6a7d4cfa919251efe1e6837b23563edc3df52a383560d8a84bc589212d4a8601d81f69c8b0f7c7225267833e499a171c3d707f20c5c171529fa3563072630c57f07be0374630468b87de1a2a687c3f31a1d49ee0b2927aa2df0df48b7529d87fe0e7a94dc0df041d4a661e68680a23f159c88f44d989b204aa94bc3ed07ea2f6a94acf9b1a413ec61c48fb1193d485690a89e0a52702d49455259a4b2081a945c57d099e4a2c2665291858a180c947c5d90c294a3600d801502114a2e21c84f8a5131824164471b879e059438d8c9ea4a30f4c92852878f961cc2942c3f51b3945661f49158a50749cc3445281862a45ea93fcf951f222aea93ec65d02d20d02899c3cb226549ee0b48a66a4f30f446905277a4ae3f548d5527387a649ca93ac3890e16327a939c7cf0fae351692d8d44a4e3309430f8b78a4df068c1b1526d865a0dca935c4030d2149a61d48372a4cf0fb438e8f9506be0874932c24d01ce0bd27ffcfff0dc9496e1e9925a8e570fac30f872a85bb093416e436387de19ac1b18c92a4c7057c0b586aca4bb176492e526184ca0bd292fc36b05e9497601f824a873f3e547c88d7707722aea171c2a70f961f3c3778aba85bf0b8c1cf82dea4b71b8c7cd8207067643ea92cc33d21f5495e1e7816f040d46d60b791b4a4ab0f8c20847cb87a61b8c7cd87ca95770fd455d5253807a0642928c79d1faa3482692c3ed1a491f2e64787cb0d013ab60268eac8e371b9438d833ea49f019c084524da49a2e341c38bbea49b0df41c08b98a497003c00a809a9c5738ac7704045808a010c1a352458236370a6adc6231ab5490e0e384b4a48317dc313523d8016064a918c34b00920d22917c3f5043131361fa8c4ca45b00ec878522987ea086a912c405244915b62be84cf0ada147a913c4e51801489663f810300d20882439c873177e27141c28b0ea42f0ab40668f20a42b068c0cf8ad4a41f057410a42f98c2e039c17c5159a2b21a2211bc237046a0bda8f7c6b50c8945c68e283f522e11a2e335868aa363071c0e08022a32709c48c1c07505e90d6e1f78c5f06b60862792c67b1e4909c617d82f50bee09c28b6c40922a9459e0058108a2c706748b14d839b06027288ec58107ba464a7ffc6df03d11dd663e83dd03fa1604723877519763ffc68250f3880243ca44bc8971132008a883c1fd1f82160444c4d7787ea3e546bb50d788020dc283dc07703a934ae1938d2aa0e300f40c9425987d2104a12bc25904ae46c27f8cfb708253e4e7db90fa9e470c9c8794e7987f63e82735c3fb1f1937566ee8dd5051e377a296c52d1b8a3b041438ee09ca3162c7e0470b8e161042727d1ef165938f61e58e2f82ce081a715c27b1d81388e0de907a9b0f361c587830516c136be0088021032518a62fb86288727464477241d98ace032c05b40b1816207641c983f917d91e761e980be8f170a4c14b827f1e6110f66d786f0872702c40ec839307fa2fb21c9c0b117da07641fb83931c460fec6be879d087914162829070872707641fd83f707261e2c71183131d9a3afc1ab8ed89c4710640ec4dfb87ea44748e241d9816207645f64dc188ce37ea68ec3d31a39076680d81d89b7f0c9c1b74daf8dbe07aa6c1c0691b050d3e1e9834e990b08940378fa098ff026c4e7803d0419294e75f8e3505b23b5a4e7c03b01351c4e4228c3b052a312221ec24d04d646cc03a843d15d22d4c4cf8a8f00fa0e140cf8db6887b0c344e7871301da2a9421e8978908b30e469882991a811e76126826b236601d43ce86950a8a21123cec30d0f3a273e58291831c5e39341ac8e508f3b388c389cdaf1c9a0a6472745b780d2073a21ec07d070a3782176c24f070a3ca216dc3b90589076605881d907b6106c5f6418f8afe063a0ecc2ed03b210f416d832706e60c9c11a83db022201d43d8901302161c4c7359085048a0ac415d85b7078a33dc679863119f51c4e2da832707b606cc3ce9085048a0ae415880230b6e1c4a3cec3db03de0d1c12282b905623fc40118713878a15cc05b42ed83b210f416d8111064e0dcc0ff832707b606e4529908505620f1461a8cdd053233ca16dc32702222ba43ce918314f61c5459a867914f60fc4126830107b631fc1e2829f05660bb416d8e3d0e26183c62e8b231f0e285a3cec32706021e7459a858b1f421ebc6b6479d87b60fcc3ce8b2319723e1c3e78c5d142d10f60ec824d236609ac03a843d139e35f48b38e231b5a0a6471d49cfa3062c148bf8e2b06b2390221ec9cf03b340340ec436980ce3d020eccf930d2a3e4c1b481d91b7e10f43c5c78b16a510f6088843d133e2a3c03e8385033e39f46e290871e4510f664283eb1d820e144bc843d13d936fe34a839299a714242bb41d986d23e4c34a83930a8a0762642c24f0f150766422878b03b2093c669484596a62e045c28a8f0f2f0fd464981ab223907660ec878b049e3b0473c83591d951e2e5528bdb0e2b0fc421e41d987b61e2c3cb8175190a076403787150c920ac41e28c35050633523cbc3db06951e2e19481d900d201bc29687159d8245b471b46498c92) (ReplayFast.packedGroup 6 0x31241e083af24761e3498182ca835f10a433e83c10cf60edc1de823319e611d413184c50b7e17d422e807700e601b4618837905fe30bc61b8c53035e313a22eccf308ea08cc13184c508c611c422e8c370cf619f421485bf0bea313c6298c47076e0ef422d8c3106f20d749818cc5989e30dc1e083b705ee30e4140913088bb08cc33d867d085216fc2ef84c5078215cc1de856f007e382c84590bb02b6008c8d080b7026604d48518d3d1a4633146558d4f0a420a0422e4c51a1760d2a131ccf308ea118c2ec85a70b8e107c1a890f900a201dc03c806d186230dc6258c51185e179c9828c4f0bfe0b64629822d0c9a0d742d2870704c536ae1e08573077a15bc09a813b016e008c6d5908b02b544c616a8adc9fc301540f09130990f3f8464346ab8c9a1aaa274c02d09d1131633e867b0852131298ed129263714741a553198cfa350c2f68d3ca62f190c31b8d46a62b4bcc853cfe1214d4c4e2338c86a62319f4321863f188e17b462550a78b8e11d48534d818b8617146d18d9124763602987d2f71a8217d46cc930f18e20b0c31a8d94a61f4bdc2fa8d991a820f041d780b9059648ec31d8d88994f05440f881d48dff0aec6588d1f1af6015c2e18d850f1e118c894851d194e1bfc6c04cb1a5ee17d46588da7261b18c47884cb1a5ee17d49868d2d18f632c437f8da4a61b10bc3188637260e31ec65786ff1b454c2e03b853509064002984c02702420222219c4ad08654c1e6918d1b1a3e48ec69453058cfa19e435753038c620aec625513188ea44c263dc5db18f54c0629a915aa5f74bec69a52ff9a7a18e46c752fda5fa11ac2388d5ca5fb35d42338d60a22b122c88a52f78cfa19ec11984270bb616fa712c4290cfa19ec11992f70b7e177c2fa8e2525f718e46b552f98c72368297bc5d925ee179c31f8d28a5ef18fc75d8da29adf171c2e28d6e80bf017c8684dd980d6376297ac4db0c1e48fa979c5c708ce41f2978c3d904190d0e1a181528d570cec355525f8772497a977c59325db409c92a52eb82ce3ffc71742e187ca0c2c209839905c14ba630f9020a5cf0f9c815425d8cf20972972c73725c71d6c2c952e182ce476462b45d38b0a0fec1124243806a174c1214fb987b63ee48f4862aa17f01a401e90bea5bf0c5448252dd826e13e296dc05704fe0222833c5f320cd4b661a98c1499130b4464452d78072090a96ac38107062612716c3cd1c594b4e03680a0a5a30f6495452cf89c2139c49d523d802a48f284bc3fb212d4b360cf83ed1a6d19ce62b867304314b2e64f8673116d49be191926ea59310142c5908d044a06c484a52c78c8e1ad43bf440f86f6103a3e1d1ab0cba1f0a958c3cf040d48b61f987cca27f09b413585a7227d34ce39c84148e8f0a443a34cbb83fa32ea443c3ed25610efe09c922c855f0abc6994241806a0902000c3bf000218241d682ca8a670194299478387ea221a11bc2370f0546661e69198a3130f7c8c442cf80de0b3a824c3cb2091407e80f859288bf14d422f52b987d20f941f18b54809f09140275057879a415a137c23504dd41263858208836b05d40da4f8f81da4ae27a3c3e7116d3d1603a90789e731b8c64780b907b63cae16583b918b9375662e8c8f07723e3a6d6c3e72091117e03b845e8ddb1bb42ca44c58bf216fa08ec6e10dc63e543bd821b023a1652227c4c5089d2d5e6ea8b571b5a049471c4de3879640aa33acf391bc63cac7a386751e894b161d883a706914b0e1f4902aa583165c81384149c2f12b470b415582aa064a422c3e920411c4e3898844a0d70f548354f1f87720c9c7ee417d82fa0d2a281c5031e3d34ae0ff8d2a9bb744a415c84ca82e303840b884ca8e271c4c14982971aa11e2e3c58ddaa48b0f2c1044259879a0962847c059197d06d628381b495bf2b7c77f4e119dbe3bfc14c8dca9bcb401c351834c9bbf377c2244171809a05c26efc3dd0316011c1064ddd9c2237923c5c78b1bbe0a0414a8ddc9bbf1e2c6ef827d1bd93f160ce8d369e630fc469b40d581aa008a78fc3291f8906d619481b49c570f9c2094b579baa046408e8dca95bf372c23a8eea921338ac7574105801a002c082430595be2424187830516ad2426497830312112b7e47d8adf06122c2278cc043211d375e2eb8446889f175c2274dab807a423c050404f830a013a089cdd71b56044c70b4f17835634da089c1131b9536ae08b811b1b55382e0368dd9807e027a376c6ed0431375e71c8e0b024236b26eace35248a3b4a69bd1d104311b2e01f8d368c9319e419386ca84f309e43248dd704f60a446ea4dd79bae0a1c78b42799bb209e413b828d1ba909e679882791bd9376678f8f19050637620b8c3db008e012c0b84e119c22385c08f8dca9c23048c0928daa9bcb3b4c7088dc29bb737947948f2d0532376a6f2d2c11bca0a146f052c1850e0a0c79d4fcd80de01c46df468d9f9a1a341e252bf85ae0b4c7644ff1879a3fc490844c181b2130295ec3e725771654376821aa5730fc48e952b787ce474a95ac38d070623da494c3e3125111e603f84e308f11ade35b84149b1b004c6c64abb9f223e54153831907fe2aea959c57f19054ac60d5821ca3df0fc445b47d3a3de1f4a957c2cb0092461a944c3d30dc63e6c647868101724a22956ccb91fa63482955cfd30d0106f60de826506e9)))) (q (q (q (ReplayFast.packedGroup 6 0x18e46bf445b858631ac0198d790b8e0aec69c8007071e128c92487410e7e1b1c3c991f7191a1ebc68f82812291023e003867d0cf608cc214808f1aca365416185d9057631c426285bf1a8200cc69385df0bea366416a8451189200fc03684891c1636ac125445184fe047c02b911b25b5023e33e86790d5e1e940474355891204fc705408f8466023c1aa84c50bb21bd4244870286ab33641408cd4811f4bec0038233011e0d5497c85d9098a38921aac5c7000e44b46a3408f800e1e4c39f808f1a860b0c63280332492128c1c7408f8f2218bc11986391b4217642628d2d08b6369a031c4510e920d5404781af071e018c6ca87a9160719046a047a9871e36543148d270b9a001c83482b90e9631c439f843280c71d243d48629011e06bc1c780630c7a34a41428d528f531d243d4867d07820edc33c86270c5a17dc17a47a980c61ebc3d48d15052a345a3d4c06305020a14698474999f6023c0d78633071e18dc6ca43559aca023c6b086431a6a0aec31e8d6681370d545b3406399c6026c031815d011e06bc2b0856f0a3e1d2431e8d910a22183c58f47499b12366c2538511163d026e04781af0cfa026c9478d8a8137023c0d7809b1b2a0e3e33e928e8137018c0038cc325e6321c58c4063811e06bc003809b08a2018c25487a880c711441c7809b011e06bc0038b031632142c3a4854b00c51d263a48c4b262a36523a4c007058630b43a48c709633368c1618c769607129c3d4c54b16211d2685390c88137026c228c08f19d910ce019843281370e3c3d484a9094e026c0318b1b18e230b402c874925e5018e85f80628137129c2548049011e114424a81f5013640dc031cb1b18b6018c58c409b8952129c0248b030136014458c8b1b858633da58cccbf18e12c0e2b08c828f53023c0d78b1c871f0e3c2b0856f0a3d0e3e04781af19561ea40478451000e0ebc1de8cb306960e3c125803f09291ea61d78561077a15bc2ec834b195e32cc28f84a7163e1974579470398960a5c6a146c999aa0a1466e468786a61484364408f8d0e124c679808f1ae21c0c8478c528e4b1e4482287248d0f33cc04784d3000e19e42d086870e07356414c8285052a314c3818d2e8d0f2c6c58c858f0ef21dec7c88f9b0d0e1a141ca86310d011c962f28ca88053016401481e301151c0e2498dd9027e33621c7cb150cba2bc2131d24b032d023e003867d0cf2098c047838f1ad635bc9208c3e871f023c1318007075e0edc33c8cfb0b421a6c20d862919ba171c6178cd4811f023c1318451000e15a41db83bd0ade36646a8838f0f52332429b837317850e3e6a883b7077a31246188d2706e20a0c820408f84c60edc33c83bd0b42124c34d854b081630dc6cc8d9b189235446188d2706e20a0c04783570e062c0c392865d071d30de1318c370cfa19e49208cfa986f35bc2498263000e30fc61b90751aaa30bc6964c3f9a3630bc6a54c3785a233546178c3b09a20a1c317879125e530c633e8679248130be032878e8c5319f433c82e90c511b2e09a86ca8f5300fc249908a84c733cc33c85a10d36098c3d4483f875e0edc20d47a98c6233da131c3af076e098a3d2c2bb19ed1b6609f80a2811f0a0c04744c78c1e1f8a1aac61f180506be2b9856109920b0c263400799e6001c0d782ff99d211bc61a42638576106a0dacc43188e11bc6ba41af800e06bc0da8d7900d601a41aa8cc0836b06d475681af00d201ac131827d88ce33ca131c3b7077a359468d8cbd05fe352a0dac00708c6098c13e86d9036a1e8622e90068db3001c13e82bb04c6118c2b985610572133480392fd1af106d697e81b48daf4bf4679427d800e06bc13183b70782019c03582f50cf218b413e8d751a7218ec6bf427d876e0f0417a86790c5a1b5c1db83c105ea350433c862d04fa348c31d8d2c84fb19e4316827d192218ec64b427d8cf218b46cc82d315c609f431d8d4e8daf11ac97f4263800e118c1e083af04c6028c09d813f19d233cc2338ce3107e0b2a1aacd1f076e0ef46a682ff850a0d541b78b0084c70ebc1de81f5069506be01f81af0b5a092c23183af077a31420dacd6508ca36220d7c463007e027c0d7801b0466468401f84630ae60f0404f81af21760ebc1de80b702660d2c36b41af807e118c1de856f046606d2003c463078215cc1de856f046610a40038263007e382c03681af027204cc05b81b585fe008a0d7c463000e098c01f806d0142382c21483c10ae608cc0d786d9026a02dc01186d7036a428a36bc3c1075e092c2ec82ca85ff422c85d815a835f06bc6718cf325ee17d498b92fe800f06bc23182ff1aca401c98782bb08ba365400385cb1b3511762b9856105760ae4266400785fe06bc6b285db08c61e34638802725ee17d46cc923b1b2a17fc11984c51a4e08b46cf91290a16401c25185df1d5a0ccc63d8cad1b36193432f87a10f5200143c386d700fe001a002c7a10f4a1e1c363800501850bfe0d7846308ee0bfc2fd845c8dff01e48fc445d88a208cc22e85db1d5a4bdc89484c5066617d42858c2f0dfe363c6d38da50c9a197c3d0862f08b7424422d8cca8dff08cc2ed84c508a218c431c931905761bfc6a94c2fa60e18c4696445da60a35ac31886391ace0aec69a42ff88a236046b74263835e30fc97b85f5189e118c6248637188e4bdc2fa8c4f0bb6) (ReplayFast.packedGroup 6 0x397c6d7820b0b0238543ed838f0e7a182c3c344ad8aaa150c2f286550cba1964231850b04fa081420e80210022182c31e84ad0b021f643f7819310161e1c1ed879106961b041938385101912b62f284630ac615842da841d004200640088427003a225c3ed889510aa1fec2cb87870ede13f43bd877d0f221d3c3b086df0d8212b414c82850a2244ec0f387771d9512b67758edb0a2a124c0f18dc6894b081440b4289880a3e8213ec551111610a413e420588521294102827d851209f44308ce708ca166a13ec42904fa33a221bc59d0aed0a262138ce319c22182102c4a508c616d42d684290032004421387f523ea10dc6718ee91dd63bb42378dc7095a08142cb877b0dc63e6c62b90fb005e147c0ed81f31db639fc36d8ec3013e3acc60a813f1d620d4c76782890e45147e00c80110141081621b842708523ba425287f51dda11bc6e38eeb040a1edc09f8ecf084e3b6c14a8846840b10dc21384291dd21294776846f1b8e08141999277115e174428f8e5c8ba3008400881f50321147e0b2854f100512b621b842708523ba425287f51dda11bc6e38eeb08c600646478e130dc61bac09d877b0f9242a42cb90fb1cba1edc19d8eda886f12943fa84630032200423484671dfe37347708437017204ec64790a90dc61bac731877b0f92165c87d833b0f6d10de252880108ce1fd423184691b9a3b8401080190022007470c8033095a1744854903d013a398c74281db029e10dc3bd85970f6e225c93b851f115d10de381925b0e8610da2e8c4a51002119c3fa84691b9a3bfc09a8e3b027e3b5470c84ad006647dc3638741086e1dec2cb88a8886f3e6c38190fb0ba210da256c5bb0b5a128c25686151e112006252846308521fd477a8ef708ea3724214801900223b7477d809f014242ec09f854f1cbe3b44288829510811fd625287f18852109c3f88ee908d63bb23f8c46508e23bda3f5c4751b81147e2158427085a15f428f84cf02ba18243a4c74918ad1e9618a84148f1f08bc11883a48d5f0c2c81744a5894a22a4357859b8b4233ac67688608a1f0c9c62e44a58d5e16542cd850f094a109c3bd86e31f361c0c62b8c8f2436057405c86090ada227a2cdc4a50b361dec3718f9b191e12b490d459b8d5e1652287c6af0b2e1294445877b0e062242252c88b0a96143c25286af0b36224c457450f9132222c25286af07a616d400c842b084e124c2aa854b0fd6165c400877b247e1b8c3048c8f193e02e442d84cf0ac2158c2878840894b2264357859b111616d400c842b084e49dc25284eb0f6e16543bd86e31f36323c62c921b0172182426785610ac6124c2aa87f50fe2143e89d852c894b1abc44581f90f4a16543bc877b0dc63e6c62b8c8f21f6486c2878717094a1e3a449c59f11251e96357859b1151167e1e992f48b371e94213859b0b3e338c6708fc091331abc3d2c4271dd51abe44583d30d5e1e943f5c5430aa215542a588b3100622bc27e87ea90c316742cc8fc08fd738bc0b387638dca1d8c28a47a58fd61e9482547eba096134c21386e3191e02e47cd921b0c12132c448878f98b215543fd46af91161e3c26987eb10c21abc2c9877b1f36486c21386e3191e02e430484cb1123152c449486189a6151c43088928d5f22bc44c857d0d5d1fae3c7888b09a60f4c21392770e061dec2a885550b2622643db88030fd638ba438c3e9082121862bc86ae8fd71bac3e4921b0c12431a3dbc7eb01622182255c4ab1ddd1ea627387e28f4b0f4c3718f9b19ae323a3d0c4db11211e3e25484a70cf51d267ea921a8e071b8c7cd8c570a2243ea357c42b084e478c264867d8c1202e433dc871243517ae28884368b9b05a40b28a14898b2bd4504816712fd1176029811b08ee0222228c62f208a4424869443387b2318a1c7c5cd08650d5e26d8bf885130a2c1448ee0811f0c1c8be40638cf21a6a003c0631d5a0ebc1de8007091a4c72003c08f1b12023c6c885c5011e018c97b85df1d5a176c00383af077a0d2c63d851d1aea44d4826845d188e1c4c02c9072811f018c75683af077a4c6c04741af87a63f1c90d408f80c6176c826808e824b314c1ab8cc4811f023c0928063035e4c3c6bc41af811e04940d786431a7106be03192f70bea4c5a047c125011e018c2ed8233057635ec6258d53098a32c46ca412589a6018c35781af00c6049433e84270cf6176c82f8713262e023c6ca8d99058617ac63841af8cfa018c213867b0bb6049482f93171891049603185db024a30e49888c48824b023c0038125071e190c31d84511b4234b40d782c30e06009c633445180c64bdc2ef80070cf2365469382c318e2009c8448450871f049402c808f000e19e46a18d15058631940138d41262e0e3c04486bb0c5e32243164125811e04940908d4305863192381cc650f6e31d2357c45d226a152c3d041af9a8e09fc696408f89a6018c04781af0c7a2c0a1c7c07b0e2506be22e854b2269023e03184d30f4233cc3218cd880c7023c67b806309a606bc1c7408f99e618f4031ccf30e0633b404780628c5301a478d406380c633a433e86790c521abc6274629891243bc67d408f8e0633b403187491afe023c2e18063000e18fc69c86291a3e015c6a6878f1b091d26381930519f51c0e6768631011d116e16a84d0811f018c0478d5d1af60aec69c8d7908b6)) (q (ReplayFast.packedGroup 6 0x1a40f7809c823b0f9c1e582090dc6047482348af8712131a454c3151147139c815404580220ffc15383271f7646a41018001008a008c7e6926091370ee41d5834681ab004406480d490e300440688fae909739f46e281dd1cb517366f48ded08d637aa262c5cd0989202e00885d9240d20260078fea86af13841ab4807861e1052401c311117d1fee1e491a484fb0a9c13e47e781fe47723eec4e7062a4b02375c7370eb61bb236ec3e90ff517463bd86ec8b77444c3bd45ad854e0c6417d44a587920e24208427d880a1b72102c3cd21050046008827d1152081434d442b89c20082083c589051100661e588708023006418e85d1020e10ac00888b30b5a12922dac0e71145129645784a48b5b006418e85bb0b5a035c8db86151d1d166e18e87a0894b201c3758809116a48a2083c3fb0032007618e8fd080331f9c34c88a9040a12942e88019003a166c50a8107094b1a644548205094a1a643ee88a8894b1a642dd85ad094a16d430a889b101516d67c386ea894b12947c383fb07ae17442da8a15062e0a9c8ba8fdc894b129442586990ba2200a252c31707f61e842524af5861a0fcc8be4a158d3222a427386eb0042202244dc60f113520ce18b82c4820f174400e8019020e409434c88a90fba3e1c27b88331c7109be1fb912080430fcc9744011a036008400c8011003a09ba459c3f9062e3f6a16ccecb1e260b6472048af81ce174440488a3a57e294a44bc0d7058922560cf84ac90ff155427c4879850a3ada437c28f1d8d21ae93f8ffa90cb0f648ba48638d621a023f7c3c10fdd216e23584771be1214e7c386149097187c42548339066212c07687e6905313f40b487c2903f364c7a348199eae3d3c2338f5290270fbc810428981fe0a22407c3d71abd203695591c48fff02e40a344a78952129c70d469787ca104a215c69708551fde7758e171e011fc696385968fdf001c16347e387ea407a3d4c3ab2385189e00383c1075e0c5c16345d18b7616d42e886268a230c5c28847a187b2106a2e8c27d085708144544429813213c2213c3e707963ef2102c695040a21fa20ec62b1ad9081621585bb0b6a35b4102862b041703fc84642058856174440f841d0b261dec7cd877f0d9e08142c6857f0aae19e42c5885b04161e848468429084e039c216807b09ee12523d0cd630fc510b618a81288417136c3d44205883a10ac40f85930ef617447cd820b0afa08146b1881284173e6c2c685570b0608142518819079a19fc1058680883b10ac2c585d1085210b429b81cb0f421fbc102841d10191e8621585430cf2162c42d87a1085a10a429b81cb0ba216342cb87850e7213c43f888650e061fda3fdc3cd2051131e7a38f9723d510ae3ff8695098e17444078833094a10ac1e683d110a510ae21592f50ff621e2215c42b084e03642c084cf09921824269923e901f10b421485870a6e067400887ff0042174429e81970a8619e42c684270b261de47ca880f10b61e842788e611e0e3b7c7758f050fe21aaa407c695101e3e0440347f18fe210a42138eeb1dea119c77f47ff8ba219e42da85ad0042006400887ff074e0eb41ee88290f6e40340e8853d03263acc1a647ef840a1fba3ffc5d10d2a008400c87ff0cf216d42d680210032004420187b7201a0c9c0e8853d06960d249048eb29053174434a802100321ffe0e787ff085210b42c385368fff20cc3ff88631f2e20a2431c87f0e0621aa414d03110520f9c4314829a06222dc43744c78fba131c44b47dd89ce1f9a263c829079a081491f87dd1f0e131a441c3cb25cd20a64148315105f0f3497348298d2a20a440383cd25ea3e1c4174807840a201a43ad2950e6121668eb925690930c4497345d1912a174434a8205101e204c420c3cd25e9174644a85bb0b5a185442c85d10aaa153c34a8849079a210497a882e90831ac44204849884e21d444188790862183c77748418b7616b430a83cd21063484180830b10920f7c420489590b2204425245d18b7616d484685d11ad9202610288089117136c967485990b210242c585550b1a13e42148427044a07cc3f3888b09ce22547008467113f11bc6f9489987c640b242cc859112f1a5443f48598a8a228c41983e70fce0c5469b9083033a06ac1e4886b0f6e216244ac429084e3d6c3f58f6a8ff70f9c44a87fb1127068469b4891a04e104240fc1ff103d203e102880e90c316447f48c9e90b707f42c08fc090ab0fc49654847800e3aca420c0d71f95207e33c8e50902f020c0f648118b02320a405c4f71e01200e27b8f029003160406c82148feb0f548cf47db881206ea3ecc58123911ede193840306e51d0e2348dcc8e7b10246cb4717879a465a368c3d10da246aa381c3cd202d0dbe19383f706dd1bb627385948dd7081440f46c188064032300c4dd0b29174607f862a8b37041c8124563862e3f8a28fc3fb228114461fc90528a1b156c20b44ad87da1bb220ec6950a86203c40884e107060f3497685968417195432c855508c6142c13e85610ab610a420e8427095a3bb477b8cef1e1a144428685ef1cc636bc1058581220e38643ed838f0e7a164c3c387790c021c5a256c5550a86118c285827d0ac2156c213851f095a3b6c77385111cb636bc2c09107112a1fec2928593203207a228fc6550cb2142c214841d084e3ba477e85110bc6) (ReplayFast.packedGroup 6 0x2c3a50ccaf914322cd44c78839a3b2327a41bc3e925051bce1f4901e878f082c133c3ff0632479c15382f504ca310c61889ef00020f141eb8b0d14f20ffc18c91e7054e0bd41328c4304ce457c1c8869316510e461f382611f01099e1ff831923ce0a9c17a8265188630c44f78001078a0f1c17d85ad0c2e099c50c8d770e5e1ef412c8391142e051c69084ed14210e4642286410d01099e18c83ff23ce0a9c17a85ad18b60994621861704ce0f9c1a98dfb238a35dc3ea92730dc21cbc37988371072323c62b80192452029c0a7802f03be0e4402d910284cf0f9c1ff831923ce0a9c17a826513de00042d68c5b04ce2be461b898f02823f647eb809518c6211c16449ef87fe0c648f382a705ea09946218c31078208041e283d7078e034c06380db01720bec62d8cb313de1d341b949ef93de32c453b4cb39966183c58e4cb399660f9c1ff867b1422282469087c90e7212944ab81b306e532ce5858a0d1963183c33d4c3187fe0c6415382f5186216b2621c3ff07520cb419783c11885316e1ed8c5a995f0f2c8144261879a1bbc7ca8f9b0e5e1de494c84130c821652030c06104c132b66229188856b001c15a48af879222ba2f5c007227900de01b85ea99570a647f047eb88e21faa651c3b124bd32861bf926e8c5300f431447ef87ee403202fc46b00bd17562ea92d684870cf412143af875e1fba244c48921dd095e1168256993b32147e1456f87fe15ba130c28504c1325e1d88f1e99230aec6ed4c8d98fa377a625d09f18964232448c8910b25322626e84ac94a7101c1e2489787be225a37dc0310df640fa16ac5b514a638fc16a8e32990f3f24765411787960f9c4418413022e449a640c3c9115102fe1e780be98f7139c97447d38fa6471263bc65b0cae169263ac3d30702104241dc83b073a49f2385c32324f90be67c9841084730f2c3858e3c846b48a417c91c4803f086c0738144802f08d400b801f0472074486b81d498e315442264c6f8dc63e6c92d92591d5d21e619191b490df0fa441dd1ab1f6e1292119c83b18de08cc11a8879046a09dc437487990f23aaa637c2350466242217dc3ff054e0bec0fe83df078a0cb4197880b019603740114c6b89c224f2633c4e7118d319626d89d298c70bec2b982f48e8b0d643a24c5b864e0114003834881cb004c00580e498ab486410c4c5387ce0c2489591808faf0f9c1e587cf0faa1f5c37186f30e72082491481150825314620280ff04411cf62c5873c989f101458c46d38da604a2625c0f70021174e1ec857b22ba174c20b4c499f4232142df45d38ba630d46374c47879a418a358c6b12355202e153880a98870a9c2d6831910170bd47e5880b058930fe7ca8f8098770fa461bc3c924e92c662c287bb0022089215ac2b505820f1219bc337163130d60578043002130b67d08c15874e084a58fc05318a92c5e0399000962b31cc82e915682373c1c720811b1ba52c0e1e683111c551b5662b86d5191d1dde27e85288e8b1ddc2928744802300447d14433802210ca578c011259128560089096930b0044801468d80221a3241fc0111e311dd6008914e8e9b00448d8474780223eca389c0111ab51b6600887748daf004484a425d80220972364c0112039197e008906c8b7f00446314237802208da2b9c011240d15be0088d12890b00448f24177802205da0c3c011030d0f0600891a0877b004468142cf80220b3a19cc01120dd0bfe008905e85cf00442df40238022008a146c5e700ae1724146802b05ce434c17f808b06fe392c8a442ff8b924272173c5e70b920a3482c4005800a197a11ec06d090906d60a881f10a6a41ec03b9079080231e480681258a3a07c470740638a3a402a02ec05d05fe33cc17386c9000e0ebc1db83bd06e208f40318cd5024a019c85d8347193a334466e91fb1a0104960da914d024a11dc97f4125877a0edc1b881251875018e2d082e719e60bfc02e8063047b08f42d092dc847b335466e8cfd078233b40398477186a04cc88a90a9196e1b6c64e405d99e60b9c50a80070d9233546688cdd1902340419c805d011a1c04802823c85ff33cc60a82e785ce0bfc00383bd075e0d1c58f8b9e85cf001c1d783bd21c60d2467982e70ade1bd4003908519d233446718339198d15be37a83b7077a012c28e844d0b4e15bc805801502a20dcc7fb456f800e076c6748cd10e8e30d217fc2e719e61bd42b782ff076e0ef40358c2d03e6437c36c86d68adf15bc03586f500c616842a990e90dad018e1d783b70836018a2b7ccf30dea19e40da85a1107e1a6a1e0cce908d633b2173c6f5046a001c1e08573075e19e41de856f06921c4c1738af100d60efc85d80b7163e1d344c28b028e9b004486f80410e992bc667986f5000e0ebc33c8985036a421458949858b421a6c8e184f88e271bd41d783b70cf2106c61b87130d36001c1de83af069233cc2d085530a7e15240da8985162e2c544148af0987313f43e14c37876e0ebc20d806b000e0f041d786790d36154c050803b058930b61b9826a886b05440f7803d086930563648b1297870dec92a4339867233725d0c38325090ce619c8cfc963f001c58f8d071a220cec6504b1f9aae0ce419e8ca2963729545d0927718092c660ef89a312de06ac4d54b038dae2e7a50ac0070b92171468848b59846187c5bb48b3807a))) (q (q (ReplayFast.packedGroup 6 0x3bf40138ef3006a374c0168f0d0f2a1afc08c80791e0d046608c8e1f1e1a009c77980351ba600b43c9873f2492128c08d8ed9027a13d208dc7950d7e1e4431780851dfa009c77980351ba600b47868b1f1c8245341a88f130bf2116c76541199e1a009c77980351ba600b43c9873f2492128c3ca86bf010a3bf473b90cf1e0e39041a885f91d96015c044811109e902160138ef3006a374c8478f0c80f31174720914d102d01960138ef31e1a171c83e85fd1dfa018678685e7051500e67868027197e3bca01acb131e1a00d475e828f1dcd00d601a8ecb1e1a00e40988ed88073376478690af010900d67868035050a3b9a01ac0351d7a009c7798f0d00723c4415d8ed900c239042e38c730c5e1e448a4406180723c4401a8ebd05763b6434386cb1e0d00e601a8ebd1e1a009c779863f0c7a3b6478383551dfa00e439f838f0572387a01cc0650e96434201acf0d04f600d43c98030806b009c77980391e1a09ec8a24031804e3bcc2e391488053009c7798f0d04f6171c3a7914a804f3c340138dd3092200c2013cf0d006a3b2c0148efd0062118c03d80611e0e009c03880751dce390408d8e8b00be41549104061891a00c201ac2870bce00c42318f151d761e44822846320d2120c77e402980f200d2013c0611db20a5c01a8efd00b2179401884630052387c013811f04be0222014c029089e0462043c2991dcd018603087b11e250186018848d058500d601884811e0e205c01884811e0e1ec43218ed8806300a40258f150b8a00d4773803100c2374c0438ebd0056449480287930312466c78886311e2606d483e8efd00f243b20dac46f08ee3bf437f8f068313147401440878052147489440618062438c014403180523c5477385c51d9614748948ebd006201841468e8b1ba607bc0434031805214748948ebd1d963b9c01a8f150062374c237802b1dfa44940da86f71d1618bc88740319d9600a428e91291d7a00c476c804b23363c44773803503ea021c745910f0e0240142e78e1f0272028a043c04b089a16bc0a880690046012c3518cbb206d00d6773802900960a6414782851ba63af4765803f0bb644a40c4824a805300d477e802904823a2c11e8ee7010e3b647868e671e2a40ec36d8dd31d96010485790f1010b3c4c09f82c2805300d477e80851dce3c3473384630922374c14c802904bf1afc3ca8ebb1e29090611e80351dfa3b9c7868e672076437c6e940359dce3c347338cff090600d475e85eb1d963c5436d81dda6023a2a01ac4831dce021c76c8f0d1cce00d414781dd1ba6010478a82411d161b6c0ef8ecb0e4617e496c4241a07a117c09f85f5102e3c1a0eec0851dce3c340ee8ecb04820a320eec4830de9021677380871db23c347338cff0bca179c2f08efd1d963c4c24185eb18f21e7c85782e91d7a3a2c2908dd31fda1c8402a81dd029e0d4c042424188c63c3413d824d010e3b6402b846f08ee3bf4783844b001a002c8fc82410dee18bc12f82d121560b62120c2411ccd112e9028f111e1a09ec733803519fe340411586f70c5e097c168844b08a318c4789444b8bea18ac22c85a90a62112a161c6371e0d0a2e37a8eca84eb18f47834131852a3b9a043cf0d02623c340438ebd023201348ff423d9e1a171478a4087810e39040188ecb1e1a1ebc13a40879e1a08f40438dd3091e04c2043c23d08c6021c75e8f0d0516399c01a8b1f0d7a4014120c2411e2908fe31f8f0c847b021c75e8f0d047a374c029863f1e2242b470f8cf5047e18e4237800b1e2643b477e423d808208fc11e8e1e847f0a2c2e48115014e1bec31f84a31f9e3c4211ed0ad0231021e7868e67010e00bc70f82c3023318fc78840878bb601347868cff010e374c08c806b108e17dc13a4119810e374c2ed8f0d1d9631cc38087050d8a1d3c08c8efd00be3c1c24790070f1a128c8fb8e1e82333c3411e85f504e9021e7868e67010e078c773408788a2021c11f8efc810f1144231829722ae1aec82281190bb618fc043805f1e223c4c78386030bd9114614b91570d76411458a8ecb200e1bd477e863f00be3c4425d8f0681cb122413a40318d0e3c1c0728dd300623bf42448f0d04eb18e478940e59e1a00c477e863f01ca18e478882d124723c4a11fc4810263190c78340e584ea115426840319e1a00c43438f0701ca08fc84c86f680633c342f9827508c611bc23584671ba63c1c779803101ca010404f823f00ce1bdc720862f192903967868e1f0262118c23784671ba63bcc018803b097a027c07291390afe0f7c28e84168263387c2f9806504ea30546e9802b186218bc92384d11c820b4409880af021201bc74584510a66022a618c02b0b921bdc81f4c158b9209d480a862f1c8631cc72046878c863c32018c5f304ea04ec09a8e1f1c8200c464a8701200a08ac78644358be6019421a87010e96434c343906694330a646e949efa15e3c4c773828f1d7a0aec98648178c6e3c4a379cc351ccd146e197837289730e1440b44b3844608842ad8c148897112c22684b90966146c2bb444f8a3a113a1e3c00f0016075201fc03f21b50bee10083c10001099e1ff831923ce0a9c17a826518620bec2d68c5b1886185c4f78001078a0f5c1339165078e477450c86f31876260c41b897e8de728343798a16987730ec57786f315ed30ee61d8c9f23b2) (ReplayFast.packedGroup 6 0x388466f85e719c9122626e841f0846155a1b7c12d06de035c8e7436f825a12242f6817302fe057420f842506de14543af876501ae06040b9817f02ba10843bb819d0ade12ce2f084b286df20d42f085e5211a21b4458866b06dd17b606b85eb87be0832244c4890259179e2418448891331140fd846108f622b4244885e8b9f084c1d385e1044230b40db85cf051d178607d85e08bcb477425885e181ee008a2b7c425106a1f0c4114531825a153c44e8e470ade215a294c40504be0882244c41f084a108c32e84888a4f14543b0904a8a170a3c850412d825a1ff2045c4b1080215fc1108fa10382159c1aa808b0ba512c607d91da88c3109421181fb1c410dbe21284210a4e118435983a1239504b640a8521095e14a4285812d10fa107c2128423079a38841b7853119be077c28e8c9886df1094211889107423882096c3d90342067409684170afe16bc41a412d834220c40ce81a1025a12c41ec81a307f643fc112836f0ab60bcc7f2886d025e45d2096c3d9031a010c41a821307f604b2258c15d033a068420581a30bca43fc41a87df0afe31f47f28823017212c42f385e10b2d179e3be86df090e2082258c41f0846137425845e586de0bcc44e436f833a005403980710bca065c1b7886c8bcb107c210851d1dd114a62578421084a14a4359877d0b2517864168827236e139c3ef448d891a42322e9c1872171173e2b3808a891b03ec24645c987b20fec1e0450b895e16fc28585210a6311ec20f842119ca14c466f45bf884a108c71045af87f604b48804557817212c6258875721c914c62418556895f11ec4534365849e0d92255c19d24d11186212842108c1129e18e90228937126c098447b88f6129a246c0f7030e1f6223dc55308f646343fe848d0d261524255881c891b0fa48c6881503f21232255c531116111ee3f285510b5e0c542a984ab0ffa11ec25788691efe1cbc7c88c930a7e2282257c5850aa210848ef8401190a40042d08ef488f71544444807f095e223c2d7847b0b7e3e1c40a447b883e108439a875308f617ec41e45bf884e20c22d7c4e5111110d61ef8f850196105c06e84348adf107c21291ab0cba4142230c4610ecd13d620f842309e912be2a8841f0846183c1e68d210f8a1d6425784d7111115661c1823889eb0f3427a45338af60f7c7c2844b082d14c620f84250a27059c3b18e3c8a1b0c9c87944f58c1e1cb469044e9879a47aa268c3150983183c62344bd8d2a21f2255c6931155129e34c887c891f183c90d448d884a108c2ac870f23321ce43ea82590c6a1a22244c5130e51121e03e838b03d912161ea90648453097c11444818616220a05fc6011fd202fa230c423084a1c3222fc3d3247d022e1aa9111016d021e043808a811b09dc046445d8b8a40ea22dc585057e089222ad1d718b111460118191032e032c95442fb87be084a119c23305f5113e1198c4a889708cc61a44358466313a219c23316310f061198c48877b08cc2e94045846601121aac23310e1035611980d4802308cc00842f3846610ca173c23315e10b661198a14859f08cc41f42c384661dd215fc2330e990a3e1198746851708cc389427584661b6212fc2330dad0906119865e847f08cc2df423d846615ba0f7c233090905de1198176830f08cc0c341dd84660f020dac2330779062611982ce826308cc17340238466008a096c55b0449047e1f98fa6823713ac0a5411987ba1302072d0311f2e3dfa045c4a71c25021e3fb84a7095502161f98c7a80f31dac8d5406586460e92030c3db0c91015630783e9188d00e62fd808108fd00d6122898480630db41b583c48053053c02d869c804f016c05390cc802f009c7798f0d002e118c233847108ea3bf47838dd3005200c476c86f506aa321a014cf0d004e3bcc00b84751ba611c478384671dfa122478980351d7a0d5401440359dce005c23180271de63c342388f0708ce3bf403084751ba601b40188ed90dea04fc76590a91cce1c8437b862f222e0772018cf0d004e3bcc00b84751ba611c4783846701ca3bf2014c6391db1005e0138ef31e1a00a46e980311db200e478380170d7a1cfc2748e771e220afc70f4017804e00a401a8039092a3c1c7798dd3005a0194786845d1c8201cc00b80571d9617e402a4017806a009c0148039092a374c7738ef31e1a32ac7458535005a0194783845d1c82022c98481db03c6387c00b86f2807300a46e980791dfa0164032803880f3121c01a405f8a1a0892018c0311d963c3431c8f130bee08fc788860300be0bcc315405f9e1a00d43218f07090e3bf42f280271de600a46e9802d00ca44dc720405580aa118429a8e8a80633c343218f07006a00c42438efc806300a46e98f0d004e3bcc3928f0d00ca00c2014c0291db23c34321805f1e0d00a678680291e2209d402fc493006900a601a808505763af403c8f13215e3b2c0148f0d004e3bcc03280351e2a04b4733848b1dfa017c21a8e4102660bac911862d0b1640d203ccf0d010e00d2032c06500f23c42043c637010b124c78340799e1a021476c80791d9609ec15d8ebc80f3021403c8ed8810b04c478640659e1a019431f8ed880cb00d478680651d960a1c6e9849304e9019678680650f62114203ccf0d1dce27bc50c40659e1a01ac0438dd2806b00d46e98065010e3c32032c065010a)) (q (ReplayFast.packedGroup 6 0x485c15f416982d207a239ac19d22191cb603e8729871607aa391c0750c5d1ae635c918080ab015434c87228ba31f5c62f405580aa25242e883131661174639189490ba2252402a830d06262b9a392c3cd24b647aa391c0550e462522300c79d1fd218020ecc405054e0f7c389805f0a52097c14781d91f41017e0d8817300bd1c8e18a8bea8e430f3c10441178c12441202ac0550aa6045a2d9c64d0bf1045e08b840b0b65045e610811717d625241e684e725ce2b2a387c5290aca05cc86c41178e1e2fac4a483cd09ce045a387c05517d61c3c1f1915317991c4e1ef91668e1f2524384c3cd11450d8612b8360823f187c08f40df81be3f9a365c41d06611afe26e860f15e91a9e65c8fd3235516ce2d98beb0d4e1a5461583f907ae0c5c6af87a115aa0b8c53546a78ba225222fcc6a90de517461fc83d7062e357c3d086950bf21f2c2e845f9940217e453646038dc637522d9c5b317d50d6e1ad85b98d4e1bfa2d9cc2100aa252434a862d116a139c43f8f028a8f0ac415b83c4883b16cc2dc841c825b05fc06e92f080ab277c4a480b30d7e04b402a86930d96151c4a48315079a1c24209872f18463e1c1ff8a610c062b2c1dd8d768a8f3e1c530831503fe151a301c3150a8f3ec42a383e904822eca2a3cfb1079a104c39886e31c7a306c2a3805d0c051b2e35f8949062a02cc35f86930d960fa41f18bd88d9702cc02a86bf1f0e0f3420987310dc6298471e854918350d0e2038679054e391407183df03fa0d0c16685ab1e4a45da1a1c1fd07be038c72283c506860b3202ac6bf00aa02cc34989490e120c54365470987d20f9c56b46db8ee21b6a365c3cd08261cc47cd8d21181104761f3811c80ab02cc09684350d7e1a4c4a4831500aa1b2c1f49133181110d62bd843480ab296402a8a6c825b1afc0598b770d2622d431689490612102c18f8ed6805304b40144027825a009a382c12d18ed1b5609686d48e0304b49314257825a095a352c12d0d49002609680088d5b04b4356469d825a1a7237fc12d0ea91bce096876e8b4b04b42d246db825a1db236cc12d0f0d1aa609686a88daf0aa415f45e587be1792043c0870fed1b2e9288c168d8b187c0cdc60f09be0c340cd864707320e547d244d980fe136235fcbeb0d3202ca35dd1390d461ee214dc3dd0bc902ce0598c20822f4b0c61140b39292139c14d80b3022e252418a86dd1846252418a86bb079a066c30b8d6c8d773e1c604429b85362faa343c25f242d02ce05989de8cbf1dec3c2925b1a6502ce14d8949022e07fc34d86790b1610248508c85016629845f5862f062a3ec45d5462fa3523eec0ea40b38536045c34d8a6101662faa301cfbb175502ce84690a10812162c0ff8d97016636340308b7717560f9461b429b9842406c14d429d87f61e8214dc695022e277c4a4829b053a3e1c273860317062ecc60b830d07a222d48bd460380422d0c5b785fd87a24bd214ec4e7053a29b44308bb2853b16543bd86e30042289c64f8b428537139c1fd829b0f420c047c3829d00422dda14ecc170c1e22d43f8429b87aa29842ca87790ef61dfc7c886e31f3631743848c8f18ae486c1dc832701720574304920d059608ec180829b17062b9c5a8807d10260e14318829c853732e45998bd9070a093c03e829a822f30844a48acb022e0f9c197c3cd1151048e1c18d9c823b0f8c5514117865e2faa08ac11d022e045409192bc865f308480d832e8bf3139c3c1432f92921a542fc832f0cbe3e1c34386ed0ef23e54687922f0bfa2dbc0ce92f504de0f445a145f9865e197c3178715144e139c2ca87790ef63e54371922f0bfa327c0ce85f8865f180c56b42b59f960b14405832f05691a1e7c7899c8cbf3e3c5c1462f8e2a2672301c085151917f6687903116a117e61378b428be746cc135807521fd179e1378f450fdd17962bd915d082e010c2e7c40108b602bc3dd45bf83a639ea2b7c6e3191e02e41ed831f1e55155e1f4830b1f1232e2298c15709fd149e18583e5205513fe03a81d489eb0f4c22f92c30c6a211225ec05b095f03bc244c6e31f3604b41e98c57041234840a7802f22310d6e1fa81fb1f2a3e441ad872689071de46344479862e41aa230c3cd0616066a1d1c71d0e220f8c181824f074504b609684af03f216fa212c15d233d108e1e581ab18a910866b684ff0b1612f425a441f8c1e0ede1858c4687430fec2c484890a3d08561ef80d70429037e06680df004503663ec80d90b024a6c0b985ce87370f341f488a886df162427f857f03fa088c7d08c2d03de0edc865412d825a20541b784af11420e6c2a287fc8737228420f84250842108c23083a11c42164c1cd877b1f3619fc23c91b719be33942418c8d200e333484984f519320cf441144798b261dfc3a9841f0842149c27a87df08f2150c415452782ba149c20f842119be339428e84830fd211e444643a190fa10942118e210736218c1d0901f0c6a1b72293c41f084a149a27ac589083e108428f83fb25e202bc11282d9008e14d477444bd8a6e14ec8a644898896089223dc4091e450dbe40a88ab097a11ec453836f09b613d21b7cf87111d060e28381c302f243da096c815025a14c41b78183095e1f9443e842508460f3471083a11151060e23d88a703061f94447848925e1060e257818302fe107c21284210846) (ReplayFast.packedGroup 6 0x32440518f031b96421404d807f131114be01b854300ba018c29e858d0b061d5c73883fb0b1207fc11282d9016a14ba095c31302551d5e28f80368e0f139c383474389a64aea39ac5a70eb91c1e2ec86b9140e180457046fd9e7e1bdc7ba86391ef51bde31a863f1eed1bae10086fc8d2f13e45ab466fa2c20b22081c5970ef23e540819031166e1ac45a7410382062a2a2f8cae523562b6a2f1c99b0d6226422ecca7d004229ba031cf87006e018c23c86950c5a163427b84e70a7a151478185431bca028c56f809a832f25f435c896a820b39b408281968bab0b2c2ec82c480c73e1c01b901b00c514164d784e38bfa276a031c063006e1a542c684e709ee18b40858e391e06138c59f85fd16d5138e076817088a3008c28380b6848f29fc2fe8a8682e3187c567410985521d5a081c6b114fd023600383d70562450a031c03707ae16241fd8c6d044a32143c681c325e211440248063054e20ca031c109006d014626d8020806f14f408189330d42150c01b806321ba141414582470cf2101c8d48683054e040c1ed85210b1a138c27c8eb50baa184c0b88d0b058e033c174802300a2005c7828ec50c9a17c433787b50e0e023476f45d58d060ccc2908de5002e3c14775864d0baa1bdc3d5866f0bc63bfa271c4e317b90bfe97187d48487042c1218e3880c7018c081893280c714f42a2854300c5090e1218aac80c7139c2c6869b00c6040c2cb87791f2a1fdc55640638206018c2c6908d214239c427384f9206e1d0c7308a4317be059c4de41038a8600dc2a2850502060f6c2c6869b0b0e31ac27c8ceb1dbe231c1c18927064e49ac20186c1237a47a417f467d87c60f944824115a10e40da081c53d0e6a16340818697006e1bac34d8505054e04541e590dd0c2e0a2c123867d0c263e2c18082e908261b041f18aa08cfb04541e59281157d0e6e1f1899285d70fa41f28b7a82071cd434b83cb02060bac376877b0dc638f427383150a8a4b0c4f142eb8736307a081c03707b607fc153908d21ba0d74081810105d600d47c5867d05891e461f183e516991e0e0f790a08e6b1a5c2a286ed0ef61e1437187391f061cd40b38d4913311cd66a48b748d2f1bb43c287390ef23e5401b80630f061e4451189fd0d2e1cd47c047918f0a1ce46a44783806e1e1439c80630a1a1a5e51d8783142517161848696806f150c01b8c6b00c600dc46c89190a7a21644a340378a7a018c01b84e3149e2e7c93b8bfc848703b45ad40378b1a018c29084f90d361a0c00b8791094615140528eff1e0a39842e285e30c9a19bc3d6873f200a00dc1218eeb22523ad23c8c58d00c613e434d80170d0614842a280a51dfe3c1476f8e610bc6193419d866f0f5a40143d1824321863ad48038eea8eab110c07084ca8e8742346b6914d0fb63bd477f85ef08de360c6e546ab8ef61e1439c87248b8f171c4a845ef9dea3bfc233846f1dd601046e545c791ba49dc48f445788ae171c23387428b8f3bdc23a8dc888af3ba4776846f1b8d03d607a88db1192059448d441789b624fa155c2ab05950d7633c82a714a5018e2a28062860b0c143aa88f4860b0e1c1c0891280c714f4031835d0d423e1c2c684f70b0e1a0c29080170a8631ac7418f051dfe3b7c32685e30cde1eb43da87b30e7e1c1c3a7910f1d8a1bd429b8ef5082e115c6f28eea83930b2c16480490671018e0ce835d0b1a018c7c384f70392150c29a8c6b116617ba0e4c58d1f0e13dc00b835d07be083406e85430a6a31ac89c903d1cc2372c77a8eeb08d23c143558ede80c71a841ae867907be07f42c6840903861e340e48d6d0a8614d463584f90b2e1dec3c28f9b0e721e44459806303160ce41e287c5058a1f5c919919b04f21ec447d4063916614d46b681c90396070c204852100c61f942e387950f62442c1824795854e09c405183010f62105496a89228663169c19847918f1a17aa3a6c5fd12810cc62d585a9066240e23a2c06f1fe917be3518ef51b963bac2cb84690ef224bc61f88e686bb14f41ae44f3a1821e54315435d8d421a0c1ef858d0a42150c1ae85351f0e005c3c884f31dea17bc7828eff0c9a19bc3d687b30e7e1d3c22b8eeb0d4644e4106445788ce4c4c22b920b1cc2014485d8dca8b8f1ebc77a80171dfe3b7c7758ec50b8e1d321aec5430d421a0c2c685210e8a1bd47c380170f2213cc7628e8306ba168c77f8edf0f6a1c1c88747458a861a843ef80e3227216342a184f30f223a0c7758ef5002e17bc7828eff1dbe193423387448fbf161c3ef8536860b0c7c18286748c0b181405a84a08fef46045ad47ef8f5e36fa3f4c60f061a191a3f2c935235624523efc55d05f51f5e1dc8d0c8c23184c30881308da71b4c2cb47c5800e484a3d8ce010fd6227c7ad478d81961e32114c40504511dbe3b78bae8f2b0cc48f4479189c613745fc478d81ba07ba3c3c55f016d1e0e18788be8e970f245e1450781961d2a20bc3df0aba141c17d841701ba065a3bacbb91f762d6a3b8cbe323562e423b7cbd10e16307a3b6c3cd25851dae1c488908ecf0ecc64283388ec713745f0475f8cba3fc23acc24f06bd0426636858907f608940e1851f07f632141ef810922aa003422892f08eaf032c05b855f05f51c2e1bf870a8eab0dec47b4263807a098a3a6c467185d14c629882f48e9703740114747896a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c24747b589062ab2347c48318d21dec7cd8d63091e291a1a0c6e313ee34741a045ef9f2a40c45dc45c9874e1f2a241c03707f20c6c3d080370636167c24192f508f22072241c69507f20a9c23c84830bfa28ca241d27f090514d60ee85d480f32dd403c8b3e8a0b0f6418e80d725664bc48ba8aa70a0a3a3c34791bd10a616c41368a7d05db0c1c176450595a62a6c3858aa689730f6406b8897255e4bc21b2c38506c9040e1eb876e806f12e408182d7006d12e608182ff16d510c659e8c9f14410b5e34a8c0c8207136c081806283973d0c10641038a86040a0e1ced305ae072a081c103006e14142c6859708621a541fd85890a3e08940e184f10c5a14d42f08f030bde026a218c77d0dbe1dec7cd896d150a091c24789f1063a035c81192f11502057425c8a6e8207085c01b85050d2a040c4d085fd0ffa129c5a24103842e00dc2828695102a172429e8103191a16543bc8f91238a3e5410b858d09e21ed404d8eeb0862204a2e4c5950ef63e6c3bc8f95091e172240ac5950ef200dc1fb8d7707521dbe18e91748bb3123c2fe8a1a8b93287481889588a0b00dc34a858d0b2e1dec41385050b9200843b78183191a31f4553897b157a2b4c2188edb070a17623b7c3d51f361a543b788210b12147c11284f10c5a106c29e81330a6a3c0c6f2845701351dbe7cd83fb1041172628288270b2e1dec7cd80370d2a008440a882b0b1217243b748158d2a163440b83fb0b12147c11281c309e214f429a85e10bde2c6a282c827006e1a54282882300420c7463e8c8d17a24b3440a8ecf060e263a411c5970ef63e6c010848f104514160108505259a17f45c74817902e25ea3b7c76f13c5209e01b91df0d2a209c25385970ef63e6c010882ba4f22a6a413c037063a00dc1fb8f31033a0dcc1d491749047290496689688397039c0e58ed2903b0f4c40e4821891e281240ec3d113e5072e16981ca902f28144308a9a902b274421889e690272a2c8188b4e8ffb2d549668a908f6b1ed44cc45bb83be16ea3b1c76312650a16142894c88a30ce422843a387020e8a211c3ed084500e627280388fef0e2441d46f78c821bda3f2c4e718d5105e27384168f8b0d143e2448587ee121222dc40108b51f7e03180548f670f4c63742f987960be23d6c3e718a9023e1f9808e8f230f8c63a44c583b61312022c3db00891e0e1f283e316951db61f283e907ce2a4201bc0370a860d5a339c3cb112119be1c187b28beb0594339433189b62f8201bc331006e26642ca87850e722b8c1b7c3111a310cc65ad803780420dbc01b83310b2a1e1439c87e516550dbe01b836e86631ed401bc331006e0f9c2fa85950ef21dec3c28f951f361ce410c819d0cde30f42528d6316961edc59e466f8b2a1dec7cd8d63132d17d619885950f0a1ce435745dd829e009a01bc037157e00dc54483310a1b0c2c1f284c0866300dc1988b59132a2a0c2ca87791f2a40c45a392f50bfa0e5459c8219033a1eda279c5fd13490cc601b85950ef23e541988aad07e208645f0819d0bfa1edc5c94331806e16543bc8f9506622702227c1fd0806161c9358679064e19240c581791f720ce42fb81cd1b7d0d064fb8c9f15250cc65dc90311559072e0a48f030bba3b1201bc7ad039600dc1988b73132e0fa42ca87850e7212943818b3d0a1a2d2a198cc0d0eda0c0c58e40378812072c2c481ff006e1e0c4e9833107be4acc0c190a1041a35b48ef81c31c62113c805803d09e601242fa82790a86115c588433194ae115429e8c0683971eb40e5803723be0cc495c91df03060d042ca87850e7212943818b8a866300dc641856107be035c10691df030607fc20490a1211a113c6b681c30092012c19884f30cde16c409b8615010d072e0e587df13320bac3c88a228fbf1f7c3fb8a650eda0c0c50947f787ca1e4622a8595186e0f2c3bd87851f361ce494c84130c120c0479c853d175111861ed860283971184511899908aa2dd40e58791169a0e0c30781ae88c335b430b84608fcb0c0c68c47df92c6278c1e592c3060626223ebc3cb0a4d1ed601089e28f670f2c92a47ad8f5a00dc95981830ead1eb64e08a4708aa14f45f4478381a6031c3c1436f80422fba1a0c58906820dbc07d80f7047e174c1d380d103df07bc11243418306477c1a087a3936e0dec4d44341936e26a44ee865d06460f7c06b91b906810dbe2bf858906de0344616475797d201e45c941838b12060c3ab80d1018a17840f782228eaf16240c18795096607bc2f087568f2b0f740c5820c8f0f251430f890a8ebb243430f894c8eaf3e841d9878718591c1e1e6889088431f2c4694063806e406c03141cb83961082301cf9b230a180a031c54300c600dc34a890d18d6165c3bc8f911972253217fc2ff19711ae626d89448d2f0ce4162451184ca1442155c677055518ae2c3926a8bc718e478142ab855618aa297c2cb0baa1852081c1030bc50a1656780ed16f5065e4848197050a480a0cbceb704ee3b1a031c037203600dc2a185450d2a0f5c2c6852f00c6106c8ba83e10146065c8d98696832f14b427385d91f8a065a27dc1e11b61018e031852f006e14f42a185450d2a028c3ab84fa832f14b41ba81970bb21ae49668adc89f7163427d888b1c221c1a297c0370a7a150c2a2869507ae0fec297841b0eaf139c2c684f90c5a) (ReplayFast.packedGroup 6 0xc6419885970ef60f04966834087831f2c51a42698396164c3bd8f9b0f69072e26d883a82d3011403c80370e5209a41ef8beb0b261df436f81cb124224540d192cd02d2239449a84090b160f020e5c5930ef63e6c0e58bb9259a49e454942f1968e00fc54e41cb81ae0f7c85092b3078e072a134c5930ef63e6c178404580f219e43ac826908f23eec0fe80450b3e2352022c67906320112134c75900f200dc39487fd17d609a4483803f11ca23e42c5840309b60c1c30787f10c2e1a42134c07901ae100c33c83db064e07f41e282a92242403485982690bee0b0c8a386908ffb1ca43ac803717d601e42c9877b1f360c9c1ed87b50fde0d221a7c6e3069d1ed624787b48fdf19e41ed8d2b0552100c12282bf1ada1fbc25a47b5943e00fc4fb4759904e1ca634a807885e349e417846d7855a1ed2369c76d09491a3e202885286730ce4695442587ca0c2c8144421871a201a123c40b0d4104ae0958a0680f3163403c840b0d35065636b8d0880f301e4350412b88020f6c890819d00fa10940f34079848e01e401b842100aa1a3c095808d1656164c3be86df0a0a2f42095c5930efa1b7c095819500fa141439481ed07162e3a095c12b032b17f457c412b89ba164c3bf86cf07b201f43ac9175060204ac36980b901ce06547f247598b261dec7cd884510551ca603e8505154e2e3c0d087288d1f00dc21080550b261dec7cd87790e3a17f448f847912220234690892d072a0e5c0d189010a570e143ac450583461a3a210c42109ba16443bd86e30f3a2992095c07d025510862cf88dc80f3091c03c842089b319ac29541ed8ffa07b203cd01b0a0a137401b80550b261de47c88c9300f200845a6407987b245d41808079011b0f648ba81fd011901e604284dd0b261dfc367858d09ee18b4781807925a2152c05c84d901351ff60f5815d033a16ba282c03700aa164c3bc8f911926249c1ec81fd22ea406c282808d864e02341a4450585fe17f44814421848e136c3d4858f0ef23e44649877b07ae14143fe83170842180423c88208ffb1ff4300802114391ff601089048a0b0f5c28285d9862e45d2282c7fd0b1e141430085d90efa1b7c684819d0fea05740f3807d010a281a2ecc58f0ef63e6c04285d88ffb163c3bd83d70ffa0c5c23c87cb0bfa23423fec58f0ef6204c01088ce8f5300dc02a4505806e015441884db0042406c4f8925111c1091e12387a917de166c1ec80372386129c26d88150ffa00fc282481595ae22545ec47a9806e1ea440a84db17d6163c3bc8f91108d20ee5588895177920563d48247006e2054198858f0ef23e4465c8b5b01fe0ad240ac83f09b62ac463480210ef22aec5af459b87f6166a3d4c24707b200dc25384db18d200843bc8f910f52324c8e18b4c8f53136c01083d923862dda253c3d90edd091e12384a68e47460c31744a78b3e2992123c4a7048e20541fd872310760c6c3d488529077164c3bc8f911972324c5a647238b3e1c8c18d9023104317f451747238b261de47c88cb91445129e01b8c23048e07fc01b84a71492136c2ca80210ef62d7c18c86e3080a03fc1448c51054e327c2b482f50e462e5a253c247006e129c26d802116ee205e18d83fb054e214a253c4db00422984634877b0dc6327c80d84a71685091e01b82471076164c40b877b1026293240bc5930ef63e6c40b8821007e406c3fe4817908a136c18e9023102d21162c9877b1f36224c1ca8d2090772fdc5368ad718d21de43bd8f950dc60c748188c9f17b2408c5d94247806e211442b84db0042163c3bc8f910ef63e6c4188247091e20ea123c58f0ef63e6c123831b204620746904247894e091a42bc0370b3e2982429c0ff23263142423cc93177121165f5883f90622ab241ec3ab232520ee4188c9313e920c61fa8892807f0fc44494037807e00dc4e943c384820f0c0224037806e018a279c38d07122bca16bc38909e500de01b883105ae4374311861485af0b5c350483587c60f9c54f4833a59a2eda418c063006e041c418803f14ae2afc2ddc3cb07ce164c44885bb1a6d20c616b803f17c11c6e64f8b9089e70e0c5c442d7806e13cc16b468f80fa0e140f544f3820e018a16bc063007e0b5c01b831b07f21e8401f8abf006e00fc1718a56890727ec64f8a9482d30dfc0b442f1891e28b211ac32104761c6a01fc063007e16241448036807f00fc2418976807f018c01b8319090600fc63285950ef63e6c34a90dd0c46185411a83db1ac620c211acc650d2a16543bd8f9b1ac613ca01fc06305e2120c01f8841138d00fe24182350ef21e1439c82f1006e16341538319157620cc06b868f007e150c27848339382258c4db8c4d00310bc6241806313c608d43bc803707f20c6c153927e846b31942ca403f9f2a3e4493f823505e205142a1803e90631f2c4af44838906018a3dac3ff20c918561ef80d706323f2c30a875787be0a9c06b85d48d1f0a9c44b448398d21dec7cd8d6309061ed20c6c18d02f617be07c80fd0045120e634868f0f0a1ce4241836f0ef23e548188b0089071a3c24185ef0ef11a3e634875707ce1a3c01b87791f2a086c07382b587fe07f41ef82a701ae0c6415a85ac8eaf1a3c24180370a7a07f419882410ead20b61ef82a701ae0c646308897230e3f2a413c5fd1725208e3588be8902b31a4523877b1027)) (q (ReplayFast.packedGroup 6 0x26e21a7c9e922ca26721a0c96712be45941f48c470616256216bd165132507b64e0848f0f921ce400c86af10e645944cc411d83da0472121c8c324a2257a0f6c1ed12e625ec30783e9188e0c444b541ed83da26ec4d8860f07ea311c188898083db278c4e08163879a2f146b1411d93b21fe44df89db12c226d44ba83d307d21e5c2ab8bc513ae265c94c8609023a231418c8163134e439c05c8987070241220b1d2770a72275208ec3d3178a4a64305860d0aae17447cc84270cc619a4074835b0e5d01ee1a08c9e800b0014022824306ca01ec2c987850e721c0c5f0407b976e24942c987850e72108457f400584860234022803706ca00140c4807b069e20d408e812387061c1a08ec893153d01ee5e48be5158604741e68122800b07b41b28243008a164c3bc87851f2a1ce424184310346164c3c287390ef63e6c37187790e3a044416b8333011a011401b8703148a21dc9708c8f18ae486c87d81630b96182c03d8b59000a2c2a218c04504860d940f685930ef23e543c2873909062edc51c8431071a2bfa218c2d7048602340228037086219ca241c34f09e63e043818a9e886301ec3c142d7806e10c4121804506ca0b5c5c48b91079a120a16bc05505ae068c2c892e50e95164649885930efa1b7c3968b0a85af2edc49282d70fb9120e16b92ee88630234218858b0512090c04680450d2a2f8416b87830e0d10c6121808d008a120c34a834f106a0b5c21844f38346068454f448397124b3454a4431879222421a7c8331555090e046834f0862090c1ee86791a561edc3608d6d05de43121cad0a1096242340e083550f2a1782170c4e71215090e1b28431069e023402280371ada185c24184f30b261de43bd87850e223e6c39c87710486162c144908d01ce0b841ca44f38116164c3bd87851f361ce45f08243a53216442798609082a0c042c581fd07be0d747e5832d048516462c886af167916461c484a507ca1f74485448380aa2e9404586b1181d10c61b28431069e07f40468679008a120c55585930f0a1ce43578fbb150d120e1b28431011a011401b87b7033a120c44983e717c1120e1c88be4886300dc022808d069e302434a85930f0a1ce42418a95155620a43578431158220b454344838b261de47ca80451e8e2f821a7c04506ca0d3c52285930f0a1ce41b78a10869f02342c984830b221dec19387ef07b60d3a2c8c0450b261dec3718c9f1745120e01b804506ca30242c9877b0dc6327c3bc8f950a562e447a384828a2b35b436085f7064e07fc20186791f710d9634a808d808a0234606400586ca1994336800487df0fbc33587cc886322bc1c487dd11d107b602281ec8783139c474439596da20a459e41ed806e3022046c58d0d3600dc0228c090b261de47c88c93011a32e480d8b4a811b0f041ca80450b261df436f87791f2232e4253808d07b2176459e890b15c201f41c581ec878300dc02283951812164c3bc8f9119261dec7cd84310782174c5db43c19f361b8c0ff8cb90ba629141e08b59064e3eec1ed8007069d10c601b80451812164c3bc8f9119261dec7cd86e3086228e4647921b197202e43048563169510c61ca80450b261dec3bc8f9103fe32e421883d50a1e09045104431808a1b8c80d8430872b01141ca85151062164c3bd8f9b0b222aac2e9c3e90dba4a642cfc635203d164641880450b261de47c88cb9150e0f7c64985d9153d145602280370a2a2f9436e83111641145601b8045072a2b0c28a92cd179114562538054872b011428a83951062164c3bc877b1f221b8c6498483153e14ae1ed850e8a2b011401b8a59158616ec5f287e30c3e0b8c5b744d99926068c26c44ff8fa21acc7df44dd89fa164c3bd87610a2a1df436f87790eca48b433391210de606743a787771952079a1e0c71b14890e5652e883113f50d060b28ffe847f0c8c1344187834619ac7df408b8962022c07b823f0ba6061c1d480d106aa0afc8c742f184ca41e20cac3db03fe1004193919f24620d240ca87c4850f141453e424381ba032c0e5c2bf045106261ef80d7031105a6375802280f710240ff8679054e46a418c80ff1f7612d427f82f4808b210402240798b1610248a8908c808b01e4022807b0e5205a408887df09ba16443be86df17721414586416989ba16443bf86b503fe19e46b686170fd22d6c7dd882680c30aa40308d8c80f7011408887290f5201e433c84dd0222163427b824319d60b4455684dd0b221de47ca8d250eea209a022c037008a05a4394807b0396015449081a30b261de43bd877f0efa1c747cd86b50dbe136c3078d21072a0e5c47c838503d60d7c143827f0c95072e1ed8079006e035c0e58189a14242341e381890419072e01b81fd00f2072c2c987790ef61c747cd82f1054e101c18c87570c2a09742d88fdc85e30bc40d192cd150634841cb8a7304d30fac295407b808a05a439480790cf200dc03d8921259a23940ff84090b1642846428d8d0c5e365a03dc3db00f200dc13483410b261dec3be8f9b0dbe167c0d190a11b1a0f1c03d8759070a07a40ae83c10e470ac444d43c18b1610240ff8679190a1a3203dc40903fe19e403d82a701fe1c8a03dd10b0682164c3bd877d1f361b7c1e0859f0eb20e140f5807b0f151d662478a0c8b3f123c51a43c183462ee21a0c59f149109a61ed803704d2) (ReplayFast.packedGroup 6 0x44741ee85930ef61d8463e887b17722fa42008d09057e09d4066920f05f909d61f9901f0c4248b43308659233e057426e41ed97de061e1fd818703da0fcc4b187a1060209d430f91bf1f0e231213acf870d7e274a0f6c9691196139c2c784e70efe1ad47c389db03da1fa20c3c3d5000a15bc2c18c7d074209d402a855f010a1d744938187128d160e46c80850adf00147c38a648abf0fec7e691da8743160488083a10425091e12380c505fe2fbc22ac3fb07aa0c7420d4247848e023422a89e2848f0bfc123445598ce0082123c9e3129a139c1e98455183e164c91f877b0efe18243718753191e315c05c815d0ada10bc21c8b2b0072300a062c0c50ed22cfa0dbc5ed19061c4c0b9855f036d058e07d9242818b1da40b18247083a15bc062858d0b0619f451145838a9e03140ff86790b16423485081b11ada160c860860519a519f661992b916ee164c65787791f220c4456e8c9315d519be972879115cd15be20e856f0aee0b3c00289588aef02344cc456f8796001497a8996883b151401b42478ed2058c20e8c33048e4234850910b01ee0a3c04a852d15c510760b18769083a0464511441d8ed2091c2c581850b261e1439c89990cde2d321cac4db14ad0b3e1ca818881a30aa479040c59f6a470406880c5059d02d685081b1211a1f6c2c5867903fe16042a7873d016a15dc20e850882c7058c2b7867d0ed2240a33ec4e7062a1d5c36e902d168a0f8c8a98b368adf30cc065856f0cfa1d944678709062223ca384c3cd08261c24398476581961abc39888d90e130f6c205831f0c0515be1e6840b09ce22a491f85950a4e0f8c304877b0ade28721cdc3e3079622a2065c1812382341406e80cb0ab60a3c111924f03ed058e3b288c708161d940b184e70e12264436e89a10a2a0e6c816470987ca1c223b2c7650ed2240c091819512091da697286ae8ecb1d5c09187dd071a2b6c0ca8adc8eaf0f343aac4e70a4d048e1f181228a2f0f9c40f442187ce10820bbc31d02ed0e8e20181b3836649b20bbcbed02ee2eb219dc3e7205e1cbc3988f95043612f410c417786761d5c06d8f8707460e1c1c4924d131a47747d681b901ee03ec09b81330ab6159c0fb8177103613242aa851687471d5c18c8301082a1cc4371875507460fa41f287648eab327c53143a38eae1a6c18084150e623e6c8d5872f06760c64850872d033a27848a981b1211a17840738769035e18243aa8b2d16fa0e8c5e947699452285c1d18a3e8ecb3eac4cf915317091d66105869a8eaf0c64891830106763e1c1e484130e623e6c371872f0e22128c08892a50f1e298c90d90fb191e315c305860d0cae00bc0af83350e4e02a406186c30d3a1b6434f825b0c3a0b7c0788acc8937132c807844109350cee18e833a8e9f37fc70384671bed056e1d4815a8e5b04dc84647038266423219dc30106761cb43818bac8e5b2eb41c48bec8e071c0c6054729801a002c91b471b801a487a049c0970126008a381cbed082a1cc4379cf9b24f11ba60a89060830f061c3b4868a825f04bc84646d584622d841838b0e8d1f0f1c83f41918016064216bcdd705ad0b3e147855d0ab6089411183b101f61784167815a8ce705d41a5466381aa198a334c38525d5199e57b8323160919965bc824f1651198e26584cd08861274011464b81de2de21bcd0b506f117661dc832b18c514d618c82a7195912ce1bd91948677302c713833a88a30c641538534836f035c2f084b3036e11421cbd2a3072e174e1f48fa888430f2c210433b97da0304307833a8ba30e1c368433b8676309229ac7e70d1d0cee29a820b159a0cec1f38c468a6b174411883cd0a6a3eac85891948ba30f9c1188c468a6b454c566451b864e32920c2c403201a4484862869082eb05d40c280228517101c18c82a70a360dcc14583a9065a14d219dc31116510a8e1e9832302be195c19d865b074a0d7c151825684630c441858ae8845f08bc11887268b9725540d5895c8b230f4c40644f3848a008a0f7c58903dd13a64f189b70cd6277a241c957070e256a218d28709d105569188154884f0f74682817906aa084a210d257070e43521adc62d1c7d0d3e1bd8422868318ec78542d7a26a0b32121c95f138605bc4d241ed8c3e278a0b1c163132a0c5445e416386160c3446140c193c21a64060406587a20192060c0c113c104760a786d481831a4c060410783fa0f7c1ae40c18182041c4f689c713b60f3469087c90e721abc4d0811d07ce10d44bd411d89a246344654107938207b44e080c113a60f341f4860f1a42311c3de830106160c447c8811d0486058c08382d682c70fa41e68d210f7a183c623830106160c44121918d12f2058c4dc4243823a0d3c94e918d12f104768c6899e8183278c08e80c103da090c4df41ed8682274a060c0c1138a26fc4af848f0f7a3e440f6897322ca32e44ca41ed9f222aec8e3899481830f3406089d903da25d48b28557132d07b61e68557132e2aec3978b03130d03061e683e90c1e348462387bd0f8e0c0418583110dd20d3c4ab867b040e03040f6434f933203fc13341ed9f2a04440f6929d12ed07b64b687f3245e1774914411d93a604740f689ed138e26ec1f184d10c1e232c6239165061626820f6c1ed04860d0630783e909a2311c18888ba83db047430781ed06810b5e1a78c9305ae))) (q (q (ReplayFast.packedGroup 6 0x63c1fb832704d231020c7c287031e3e543bc8c670b290a1e45c808512f509a67ca8d772302232a104c3f10b2634dc3bc81ab1f2232e44dd418f9a4a4604460403f808a04ac01f80c5007201140c785210bce1fd20c7c005018a00e409580450d2a164c3bd87790e3a0f5410482ff154e068c0c78a0518ba0c841348a7c8413164c17f877d15a62a9c36f92e1140a46dc14388f0818b01140958039018a1da44e040c58ed20014062803f0b2627dc3bd877f25c20f4c3718f9b0ea62abc10382090d02057405c86090ada29cc21784391552138404185fb08fd0a164b98d251361094e4da879713b5091e00289de808b04ac1298285008a0f543ef831d1f1a0ff4170824706ca31a4028877b0c0629b21b2c2ff182d091e17087df063a3e341fe83d501b6046c1238a6d08562942022c36509460114028869513d50d963ef831d07aa0bf41b2869514c2308c65c86030f9d0d968db8054850b1514142432b85fe2972142c25306560a140958037236e044434a85930ef21dec7c8839106ca4b341b4439187aa0fdc1938d7718ba29921b4ccb913c50d96433805b14750a16129812b00721a541f88f8f23a60a143ae87e286571514195402189c20084502432b84a604ac01c80630d2a00dc8db82ff12f62814970853d15a50bf600289d685c331143ef42df87b6180c3bd42cf828e45e40a5425384a604ac01c8acb04de2faa129c12b0ed2094a13ac59518d20f02137c30b0409094e20e803902562ab4031825305fe2fba129c5450d0614f41ed89c117d24b8452382531001096e06d82c880b70fc469b91d30b26016c07784890ef5095e2708ab884a7270496683dd17de113c5dc416d89ce23aa095c061167d046e04c811a80c3018401c812b04a60f540b68c45063a288c123c603209505b6544816d0fbe1e5c1fa825682db0f54548816d14560f4c97a8b73048e040c18e80db16aa180c1f686ef0ef6086c2ca80e709a6051a123c7df1222139c2ca8779048e3e546928b5482db391c622811d0fbe05b45aa42579a6e06741378b4c84ab136c17042538d2a04aa116c4e7016504ae09586a082db1e5c0d5891119122dca095c06100722a245ad822d02564b945818adc825705b462283e70a8a3c5c095416d8fbe0f340b6425184c234920b6c3e7210634dc0ce81ab0f6e4b7a0b0c3ed0b2634dc8e9877b034e1b8c24480a7191d04ae3378a26804f0f9c3bc877b1f2a1b8c7c0821b1f0649140b68161004d04767da8561030207f41ea83f7064e21942a38e0c8197016c08e820680c32cfc01c806113321a5454480cb0b264b341238b55025620c43ef42478ef61de41ea83f7064e143c6bb8a2a8257164c3bd92cd07aa287418e860281970d948db85930efa1b7c3ef8e45034220c40ae81e7122201f45754061933200e40628061048e032c2dd83e714561b741e6812a81970f6c0654247950627c4548876d0dba407c31d84f480c300e40628a8907b6032c2dd8061045b1edc0ce83908197287c065850f2095061e1c68ae28257167c43140cb8b261e1439c92cd168e0dbc56e40c59f0e0012059c1ab095901864f892cd143900e60628061016603140308039167e04ac5ad8c6d00aa1a5461980cb030e2444482890b19263f4c247418789ce16543bc877b1f221b8c0c38c930f3a2d2a0c3d25116e5032e0658a2282572d6c4868c33169a04ac636805509ce16543bd8f9b0dc61de47c8854f186617cc34a858d1926213c5758b7f08be323c62b90fb0c1a182c05e80bb02c2195413a825504a617e2095ce47144500e60628061007202ce59f845516b500e603080b3132200e40228b3c80730184059890309ce26442ca877b0efe3e1c371875314364b8422f8c57191e2d04304815d0172152c2b68b3b085e00e456d40b3830e0184128857713320f542c6812b1222018c7c380b3119e164c1f7877b0a1e2412095cf8707aa1f7c376877b0efe1df43718f9b0ea61b7c09592e10a1e315c647921b02ba02e43048247045a152c2b683ef169210bc01c8adc825728ac1f7812b1439094634a8186848f2d542828aea845b2d3c2828ae4830f01840628b5a80c3061c03082ff175d01e61eb9153214206c4204867903fe01e436583c482a7096c16f412d83fe1c4c1ef805f1f5a45b43b3820d078a35b48608152821304b4084828f21fd061e34a8061018a2e4a0bec695172503361b490fe80c30334030818702f907b687e8d6c830f428484680f723460a3a0bec0cd0d2a031403080cb148e34ec8254061819a0314030869513820f6c34a90a1033a423407b84090b1632140f682cf0a2a0f1c0ea898502fa061a0f6c695214206740c1847b0a7a061e5238bb917d22c341e98668826313845ee4117991e486c05c811680c303342c5840903fe42846cb806300c1033606684550d41033606681ed030e091c4a6824718da01541ea8c330be6153c3168c1f09ce163427e8275045a139c2ca877b1f361b8c0fc845f18ba323c62b90fb0e1a1824305860d07720cac05e80bb02ba058432a84970c0e478409885df04ae169458382510d5909d643f8ec4848f021465c87d50eb6163c2aa8c6a830f03140c38bee83db032c53280cb010a2362066c0c5048e033422a89c1011a046452340cd848e03140664187810a24ca066c1871382061c0f68a4700c601541f780050b02) (ReplayFast.packedGroup 6 0x9a1cdc12b02de2dd2013c3e704c2009a1cac30121050a3e1dc8ba284af0a3c18c8301072a2ab412b801f0736378a1cac497084a0a3c24b86a122a6153c2aa801f06320c041ca922b07ca38b40b784e117f9103e30f8bee872b0e541f28de2851f0a3c2288aad051e114400f854f159249dc54b83db07861f2c550840f14f112ce97a8ac0881f1cc43c8428f8d420a3c556801f15121f5c12bc55504ad0a3e24b908d2142454c07b80fb03620a3c0ee840f084b153c5f49277003d103e04a814b09a6125c00f854f072a0f941308596872b16543bd82610dc60f8c92b8b4e865715542784303957e135455c4261879e1dec6a287848387187c5ad41b786160cea0b0c85102c22e1a059c1c3257500861e48303235d007e00f8021011f0c7462287a1076612e2010c0b30042007c34a808f07a24ab453240b3803e008419983d7063a357c34a808f01660f44532861f101a182474780db065502ce18e89fb140a207406d8cb91d1e1e243e7408f836e288a010c01f020628ec010801f036e125c34a89fd0c1e15540474021836e04ac00f81030d2a008417f8a408043007c0db812b004206dc00f83d7063a1a5420d8a570766036c08d82cb0c12023e161812b011e02cc022408f9466023c5044021892e0c744fd869501b6046c01089f8836f406c00fc01f188a3e1c0db8b930bfa2f820dbc01f01ae3e1c7f98535188a06dc10683c90b1a098426d92bd25ce039c180840e84c30f9c5b5830b0ebe301a106c841174506de00f80d707be08340ae8f871fe614d462281b704c212cc2868ff30a090986095850d1529007e5238519084a007c1e48a230616420a00fc3c9003e0e5495e92e70b2a039c18887850e721d2c13385fd1471007e18c83e701b6148c26982c30132098400f452387924af4973859501ce0c443c287390e96099c50544258a32148c1e484251445148e22889fc8a33210451785190a4609bc095452387ce1a8410283cd072a40ac1888a108a33125c4fe4505951630e42a28a8c89672b0461c8545158510a630784b2881f0504214814687831dec3c28f9b0e72103c1e044fb8afa198a16bd13905ad12e618e84b8831306dc0c4440f8792103a26ec0070a8d09f613e80c0897f3194060418f81a6063a1d0c3d9074100fe199803e808b0ccc02240d1819e0342030c33300c102360ed808c800b076c002436187d60d8224bc451007111fe09a8cf088f70f648e1445f87ea474a207c3e3081d117636d8670889f19748d5904f0a3110e654591ab025510ae54d8ad30ba229f20b8c171151110765f9927717350fbe095925716b906660fb854d03310f5654d8cb902550f068d58a3c877313545cf425186f609421cdc3e515110cbe37187ff0e4106ce0de83ff0366008a174c4e71231083e1e482e8816b036402f80b482ff3eb40dc832f0ab605fc950820e82e7151402a405fa536017c0d88687051d017e2028529044a05cc02f815b8aca056a1c8c15d0f850cbe7d681b90e1d0bf6273893285e3476492b42e986f6174a170c16f18710b0e2708a4e81971de47ca8d251771009e1f383d303f6164c95b8d370ef61b8c3c7802701950a163c888de84bb1f74469425183561eb20bac3271c4605d411bc2030dad077e0f990a081f30ccc01f80f906320f0c1428333007e03e418c81df07b60b84161820518ca16543bc877b1f2a08dc30a81070b62188c64b42379f3600dc11b825d045a3e0469282510b950ab60d584db09590a161998479007d094624789b4846f1f2c4b240f9866600fc2c6847901f209041e1856b0d361b04174926a81f30ccc01f84790fbe077c17080f904fa16543bc877b1f2a3e6c142822d1a4a358c4da422d9ac625d207cc333007e11e43ef81df05c23e1c11b80f904a226c411688c284a30cbc12888c084bb0a144af87cb0ddd08de4b988b912e20e6c4aa41df866600fc00282c3040a018c1ed82e103be0c9c3db86c105e20d2a0efc333007e001416182051f0e077a102c679080e46a41ed831901b60bf4000835c83bf0b84199803f08f21f7c0ef8301046e081415642378b261df43c286df0e7208dc54e88e50a0a29ca11bc4151efe0e3453841df85c2018c0e987df066600fc23c82c30cf2101c8d4800507b60a9c0ef80b901c208dc3128391034232d4792825d0c221e021c8c5930ef61b8c1c89245024627d20efc40707b60a9c00082cb0baa0b141ae8f250c22176412287c51ff239240ef43918f9627da17ec3db054e0c6406d80c9031e0b2c2ea8391004502b60fd85930ef23e543bd83f5203e1f34914922f0f1e17fc2f486610a461bfc71080ad0931094e002803704a60bf2156d2cd177103e61f383ed1361032615680f9093a032405b439181fa176214bcdb7052e3a621b2d1d9040d0a4e14982971dc10b861618333007e19e410590a10b161cec20281ff00c618ba161c333007e163416183170d350b0e2c68333007e41ac34d41df90960b0c0ef84fa85873a247428e811b661174729428789a640cc3f2427d89b6139c4624269829212fc0a04209877214c20f6c0ff080a07fc18c82a707b609f406d8f251015063e18c82a707b6480203bc07703d90316161820c807f00e40958045018a00fc34a818f0222082413482ff100a016c4b4426985fe25ea104c4a70b261de41048f91197225ea0c7c695050e)) (q (ReplayFast.packedGroup 6 0xaaa0bdc107107208b2083c23b039605ec098822924ee041c4ee417b82f608a4104823b118d08a6114823b839608ec8a9828f0d2a00a435882090a9e164c4948260851f454c34a80290156236418a84e70b2a153c1e0427d91b61d54512423b8d2a153c411422d8d2a02ac52341cb8396007c4bb81cb02f608b400f82298156258a0e5c17b0156072c63382290b2a1e1439c83c906661aac24191ea839708ec0e582090d6202ac2a789fe84770f241f388a9045a02ac46c422d8d56164a114c9551172082627383150cbe16520e5c6b10a9e23b20bdc6950412153c4e0412d81a202bc94941078a7a277a055c28f05863184116812d0b1608a41e4858d047605ec05580e318ce16543bd87851f361ce434085c50c124a2c24e8999020e072c1a140ab847609f42ca87850e7217f418a80ab082908ee1e480050712164c72280e30e0e1dec3c2815d073a1c647cd8739067e1a0420a823b0c120c04164417b8586018c116812d04520f242fe88c518ce149c0bd88bc858708b409686b11f0e00142fe89d4848f14f402a422d848e08a47c38005082e16543bd8f9b0586153c11642c3882e16543c28739079247ac1c385fd1639091e7c3822907921ac425983e7079222a43a64229851e091a104c695104505ee204858b1c8a041c630817b04be08a43a38209068635b418086090c2e1fc212bc695126504b6204858b066619e40ec812c848f1a541238f8704ad091e2a7824684af001412b42479f0e1a5419982470ef63e6c2fe877085833e1c00242b581ce34fa156ca610a760b0a155c7dd11990a8e10a818d05690a3e7c380b283970cb40e5426987d60a8a129d1b7016509268d182e6848f1d8c2c742218afe48520f6c54b1ec506ce800915b00e608820d3c38907ca1c1a098c01f026200e44d481ed016504c6059801f034e06cc24687d902ba04c20d9c1b3034e007c34a89c08367069c105801f03660b844b141b3803e277400f8999047a13840d941a7834e02cc8db86a08367152c4e441a7834e091c08b81b2848f069c12381f907a202cc00f89c113c626641b487cf1f361a0430483d7063a040c06d82cb136e0a7c3954247803e258a0d3c01f12c6278c0d384f50c761b720d9c01f1381054600f8998816700dc34a8150806f007c059801f01f200140a8803703660c6c1fc8247134e26bc1568c6913460e7c3bc4247800a007c2718151036611ec0a88037000a007c2fe82e312c106ce00f80f9000a06cc4d389af00a204aa0d9c005003e138c00f8005006e091c0a88249036609a4253825284d3007c0028051048d092601b801f000a044402887f90c3e471c6fd87cf035212bc22f4151803e00144e0801f02a203e40028841134d054600f8005006e0f242fe84bf1092261a055c387130d00de00f800512ee00dc08b80370d2a007c00284bf0156091c2ca87791f2232e42714037803e00144bb8249006e0a242ad8c82806f001400f80ab04ae007c00280ab049200dc1e486a10b1642842048c85097e091c1f2902b06020542124c01f01f2001412489a512b6269c1e592f48493007c002824904af17f44df4249803e001412484bf0b2a1dec3c287390bfa496c20a8311130d09262fe8960848f17f44cb423d8792149a0d9c96112b201444b441a7906e278a0c4c401078d05462f6818902a205841aa85ed07be0aac39a81c882c3162c93541319872277208bc103102d02ce01b8246815700fc01c896e803f00a418e83d708360f8405580db003e02cc269814701ce474a059c029063a0f5c34a91c308360ecc05580db058a0b2c059925d00c2040c6be801f07c24aec31685b48167007c014831d07ae106c1d980ab01b60b2c1f082690296039c3a1401f80520c741eb841b076602ac06d82cb0c120f8434a91c31abe007c90d87bd1f2205c43448ace815715540558029063a0f5c20d83e10b1a470c081801f09e20d5c2ca92bb01661dec073832f025502ae014831d0d2a0f5c8e1862d1abe05c42aa858d060613c478140298a9e0a3c18c8029003e095c16f80db01560264275814501ce045c1028be924ee2e4a08bc45f17dd02ae147831905be03242a7802904ae007c08881310b2a1dec3718f9b0662081494487cb22520ea41608117055e06cc055885902c102ae2ca877b1f3643ec3718c5707a61de40fc8881172a2eec19a83ed095a069c39392bb015612220d9c1b30ca6092411e43318b2a1dec1988d1d08390cc6153859510d617243bd42df803e00a419885950ef63e6c2a7828f06321f2c1ed848f0ee10a3e2a7802904ae007c088859307a607e43bc877b0dc60fbc1f8822f00b500a612b86a1051e036c014839509a6474420382a706320f9c7c0821b033a039c16f91a6872b0b4400f81db0222009c2ca402984ae0a3c25183e7003e0f2c0fc8111072a0c0471684130e5e1cc47ca86e31f02086c922802f014e00a40614395803e095c14784a3072a134c06d83e7079604442a783b901320514073821b0dde3e54371872f1f06104c185839a87730ee4212812a87730c2c270888506750e561f383cb03f24af444185950ef21dec7ca86e31f0249147c1802f014e47dc014c6c30f1e00a216fc14501220a2c678428f803e0f2c1ca801f0772153c2aa8451051e0b7c2c94451a4ee2ff426a8c06884b49dc5ba43b9803e076c08885950902) (ReplayFast.packedGroup 6 0x8e7d6855b1fca322c014401f8c4e007a002c0050089007e0ff83ff054e0f5c2b183c501c2033c196825f0a22008a002d01b003e001401c8839007e0b0400fc027006e266400f87de806f009c4cc854f000a014401380370071014600280450262009c4cc800507b2009c01c83330b1a08447c38109082e13dc07385950ef61dfc7cd86cf121a17c46af8edf060204a414c8efe807f009c511403781660bc45ba402785fe009a014c1b906e9009e0028039006e014401f80050072009c01b808d0b0200a4880815d0b261df436f8487165500fe0028039006e00fc028c0271072299201fc027006e023401491b7129900a601b80050072069c014403780b6153c028801f000a01841fd8037223e0f5c01c86b107a200fc199802714d22cbc6af84e70b2a48fc3bd86090f660ae475684cf0ab63eb40318bd480a3001401c801f007e0142031c5f322dd01860028039007e00a403083e51901018600f80518666009c2a785c6806f001401c803f00a2001401c83330d62153c01380371826171c3008a6880a3009c01b896913b602fc465403f807e3fcc02d403f9f0e001401c80270d6217f46094005800a007c0318061025625b401f883913e100fe0318005003e00fc54b808500a2018c00280270126094c556409387920e240b8915880c70014030812b07a20544049800500c201440428a2307ea094c095806316b5021603081510009018617f8051800a007c01f805107a60184042809382ca0d92028c02700a22992042c027175d018e1e4876a80a3001400f803f004e01440308baf004e4b943694061803e016e01389e280a3094c014c02717dd0016002805109ce00a4030805b010a04ac4b6883913e2165c3be86df1c8a05742438a6e80b7153c02d40618052018a02dc0510052016c030808500c7009c567405b80a200a402d808502561ac4545405b804e2b4c3588a9a800b018c013800500a200a402d8ac7152225ec63487850e7249443578a0504222ad202dc085000a04ac4b68a87017e016c4f882111505018e0138051005209d43bc877b1f223e6c0318061010a2b3a031c02707aa018c65c843880c7009c2fe8ac680b7009c3b68c8080a300a401388e111e232e43ea875b02da165a014c05100c23e3c0144045804e1a82014c06105fe018401387ed0052016c7c388dc8053009c022806107e234dc0d5892d0fda03e44a2884100b600a408e88dc80a31f7c03184e70156024c095805109460f4491f860d0159032637183cf25621e3c38040b382561ac451240ab8126009c5bd40939f1e018e48682ff004e2532028c06300a23e3c095825507a201542ca877b1f3619fc340865b012617f405640938256009c2fe8b7280a3014409585fd1215014605980631292009c04980ab00a2245c3c387e10d6232e46fd89410f9e117c0d4821101de122446b405180a202ce01389450bfa247a055c029079a155c013891f0d7208f2049c005004e232c02888c48053009c49c893100a2241a013c0ab004e03e41248593019602ac01380f9016619e420391a901261a5401487df0ef6032407a84e7062a22647cd86e301f219e420391a901260f6c341882f104a27d494c921118ba3e0c304860d0c160eec0ae82af23c21b2400b85df0c9a117207ac7850e721de47ca80f51a4a0a1446640f591c62c0c47b40c9882e0322065c0ab004e03e40598679080e46a4049869500521f7c7c384170b2a03263bd8f9b01920c5444c882f1ac62a7a064c7850e721dec7cd87791f2a0324692880311bd03266b18924816702ac01380f9049219e40558027080e46a407c80930d2a00a406480b31559032617e8594816700a406587de81270f6c11b8175064e383471184f280f70c6407f84b523fa328c280861101e9009e01380b30156032403d8107080e036c18c82a702f603fc25a812309a613840a28b9f012607048c9412380f6101c07f84b502460a9c18c82f500ea09c407f82670f4e0dba0bdc027003e01ec0bd810713522a5c2dd8a2e804f01ec0bd810705d216543bd877f0f0a1b8c3678739004e05f41b7908d01ce0f3447a87dd085a078c1038a0882fb01ec4d4810700f60ba4013817d062a40b41f19153171505f61e685950f0a1ce403d915312260c1492a4027804e01ec54b40278fbe01ec0bd810701560b441f38893079a22a4468802705d216520bdcf87020e01ec106410780f605f2055c07b0156007c01f8039020e2a5a091c01f135102ae03d80390156041c09583e506160f340b6902a820f01ec095826f015701ec34a80ab003e00fc5c940ab8d2a01ec01c8aad00f604ac7c7825680f7041c41c817b039607a4116810700f603fc00280ab0b26048c3bd8f9b2532182407a8a3a83d31ac40558a5e839708b408380ab034e288a0bdc17b015627f20bdc0ab045a0f2408383890d62297c45791eb0e6e1d6c156859481eb034425a80db02c6070415f84fb08861cb42b68049059101ee083817b0712072c850819d00f602ac2c68107039642341048101000a42840ce817b071203d4091825d02c20afc3a886250886038430881ec81eb0e240ed83330b261df43c286df0e7207a420a831501e9082605581070396162c204817b000a447c8aa80050b1a082494582870c12165c82b877a84130f24358827c8397041c41c810702f602ac3ef8389115e)))) (q (q (q (ReplayFast.packedGroup 6 0x5ea008c3fb07b207f41998e79044a055c00883c50ac24402199c3fb07b2156c2b486eb2201038e1fd8507190a162c0719077022213dc80d862d05fe3c0a11ec23d010a49dc1284331807e05141bf806085b70f6c1e2868d006a034c16d432f8336107c0a9432d84920ad412a860f000a0eda190c3d3091e1d2433d87bd005e3e5411782190bba086a18dc151049e0a12184c6f70dfa18ec3218f7c860b183c0b642db87520b6a002c00522450c0e002927a85ff001493842fd800a199a17cc0050cc90bc600286d482ef00140bb4231800a08c2060c00501810ba60028bd685cf001492642e3800a4a92170c005252d0b7e0028872859300146c342c3800a3f7a160c0051f550536002814c857f00144bc42b5800a2a3a157c00518150ab600289428557001461342a1800a2d4a14cc005147d0a3e0028b8c850f00145e54285800a2efa13ec00517b509de0028c1084eb00145684271800a2792137c00517e1099e0028c2884c30014610425d800a2fd212bc005140509560028ac484a700145524251800a2a62124c005156508f600288ee847700144e24237800a2f9a116c00510b908a60028ba68443001448e421d800a26b2108c005176108360028b98841300145da4207800a27a20fbc005137107b6002896683d3001442141d9800a26320e5c00515ed06f60028ae8836f001453d41af800a2c120d5c005161d069e0028a4a8337001452d4181800a28c20bfc005166905f60028b2c82f700145914175800a23fa0b9c005114905b60028b7082a700145144151800a2d820a2c00513c104c60028ad88257001460c4123800a2e1208ecf351e4e09dc7ac41099cc2398c2358e5e820f0a9c9488fca81f34ad41c2892081eb0f2c86a8e3c81e30e9c74640ef994e0d32070c005244d033e2bd8d04817f00a4058c005017e154c05880cf14622ec454c8b8d249a108a067c0b10aa602fc0678005079a29ac5018251147d033e00280bf0aa602c492680051fbe001408892a5159a02a61e68dad20920be40d7872f0e62195c32d860b0c1e1c4411786e318ae057c0b583350e4e02a406186c30d3a1a7c36c80f1061618740a940cb800a0f346d6872f045e06dc0658b80816300142a98bad000a02fc2a980b11406285c1f3838706221b442a78a66816300142a98177017e02d4067840301620e1c92d8a7b04ce1bbc15a40b1879a02c401340cf800a02d405f855314c60014891840306a60f34952868302ee0444067830b0d5e311c7f8872f0e621824305860f0c1a195c11786e324b6323c62b8f3d0172057c0b583350e4e0a7c15082cb01860ea436183710f561a7436c8fef0b46114c79b40cf800a448c0888a8f17022134065838715d1032e00283cd0f5a36b40d4872f0e6212247ca864b043502fe00280b50aa62eb4002820b211a039c8a98177000a3eac2a78231249a1b447278e4c816b154c34d40b3800a2b6465c8a8e81631eb42558430815b001453140ab800a2ca2049c005253e2eb2046c0051801018e8c58e8e80bf05cc010c02100be11e4002805f239a02c4002805f0042076428d91cd126e23bc49581ab00c6254c65288ff06420e041b14063800a017c8e68021126e146c49581811c8a250c1e683dd03fa0d7419088ff0702024a02fc553000a2eb4010901b00c600a40558005004202b402f8fdf011a0c54552837b0da2153c56840ad8042076400283d11fbe02b45528ac5062a10a2056c00507a209442688bca8157018c014800512560dec19183d101263e1c4a14093800a0f8c010860f1ac646543de83011f2a3e4438e8c93054e07644a988ef080e06ac443926506bd018e010817f005200e434d83a3037a00141ef850704422b341e883e71f7a00140318730811b00141e48251179d00862a98005004201840588038810b00140584061800a2eb2010c553000a00845bc4023800a3072010c0210046102c34d80b522a642340738061061200fc3df8d6d0c2e066c0028ff31821018600283e507a2250c495830b0851008e002802100b61a6c108802300c200dc64987cf00c73e6c94f4061800a2f6c3538bd280470f646af802323b9016e002869517d900fe0028bce804f001456640218a9e00fc544802700b600fc03086930eda0f44199806300420c247c3842b255a29da031c72f0e623e447cd91ab19722b4a02dc027007e0184349805a80c300148918ad1151e23bc32e8309254e1c5a01fc54f07a2009c01f8c5307ce0c5420987311f3646ac5ba403f8aa60014013894f121e46ac01f87c880a300140768b78804f014434c8b5b00a21a64013805107a21a4c55a8f87255a2aaa013c0510d32009c02886930e2a2fba02dc8ed0d4e23c2013c051004e1a64483402780a21a6402883d1004e4ab47c3893080a300140288ab3151e084434a8ad10d4e2b62028c00500a20f4402d8b6104221a545be8b8523561ef47c88c9316a6001443283011f0e2dc4574879b0bf615545b4405b800a016c1088bec80b7001402880ed07a200a434a8f8700c246ac3de8f95110e016c5ed92ad179501860028c29255a304202dc3f101da13f48d587bd1f2a08740ce839110ca4bc40fb8555077e0dd2028c00507a224dc48782110d2a253c4a9865d22d632e2022c00516f100fe39c802111fd00e6002894a806f00146124029800a2fb2013c6931271) (ReplayFast.packedGroup 6 0x4cc079811d007a0d3411081b3137908864ee896312ee10844d4411d93120c0405090db247a04748458374823b0d3408e89c08437050c90e8278841f03fc06084ed0af2036c0fa84c90ace14fc2a8811f0312083c8528133162e056a107d3012116056a0c4c00b2002056c09987bb0312088a0fac1e301fe0c7410781f4842704cc86f8222841f0304276853f0a921544826844d00960d3408f8989089a002c800820f0b9a084c78e82911ea9084e23691d4841f27041c389a884171e8c84089a483e7036c18c81f283eb0c6407f81e3018213b406d81f2836726544e385fb036507ce2a48551209a1ca422641e381fe0304276857901b6463418c831d060216ac2d3861321c2431c24d881b0bb610ec222853f0d26077c0f1898903e6487486d814283e703fc0608613218e111421d85db085e169c06d85ab09360c7418082790266437c07980a106ea48f48f0811d134a090c22789c2823b1e8c734811d067a26bc4b789a3072e26aa08ecf3304f604720f1c0c1088a176c2d3845b04da089421990df23c209e44bf898112fa262c3df898283bf0e9c8f6415b82b61ec43f5885a83ab3a9c75284651d41071e5078a751612070e1f38e2c806b00d426e41b38c3e1f4c322881d1f3906c6606861f16d5061e43a8b0281ff154c07f41738a5a4214808912908ad056e3d8815b08e611946fe415b9bea11b47ae40ff8a8a15540bb8c4507b60c6418e83010222013c055802905c6001407f8153056a0f34065838108260a84287873081ff009c0b9833b015903560e1840f16c502de2f090a481170aa406380b7093e14ba03dc03b009e051428a806100f602b404591df004620a4130407b805205947d892770e920c2c011860f008a01ec15740b586fe082201dc15b016a05dc34d80ff009e314401d83fb107a106a01dcc5101fe12c40e0803b029203540a0403b89620a242b3855b01fe0fec8ba83ab014245a417a803b00823f5c7ec8573028e133c278415b816a18b417f81771dae011406cc307015502d622a869a809f013c18e80b4809f013c73580b4809f013c2a9817701b202540f981f50d360fec87f841b044a056c2f040d981b202d602780b481b3154c0bb804f023e0fec63681b301b213c40ba814901fe0bfc3168f6d1c0611bc7bb40d981b6047c2a98c6d07f606cc0bb804f0282052c07f82ff0c5a036425d8e8e81b31d3c06c846f08d23d9a06ccf7108ea3d7a027c5530b16102485087db03be32140d8804f02ee036434a80be81b303641aa91ac809f42840f881df0416454c88585530a9e35b48608159009e04be3c580aa809f423407b850b0b1619e40ff812f009e0f6c1228723059a0d9c6f240d581aa13c20bac4d7055d055e349808c823f023434981c7011a038c30f811f030e06740ab8175136614fc2a489cd13961a2c33584fe82eb05d408f81d507060e3457e41d5811a46340ba81c701c6047c18581d5146e0f342e9853f14a107560ba808d01c60f9411c808d0a922ff20e3c11f011a038c0ba83e5178e463452a815713a20e0c11c85491809047e0ba8c03011a10043dd80e701c60c2c08f83990aad061e0ba8187011a161411180fb044a100460181c70af6109c29f8b9f1782083c5ff41c782ae02342c28549044a10041f08bc1149e2ff42ac89c8830f0234071830b02eb023434c8bdc82af154c04641218c5a026c76b410186223ec2071c69922ca038c2a48b7481c7038c29f916516ed038e34980e309fa154c8b2899916f60bac41484d9167e2d3414d8a23030e08e2071d16516b5037e0fc860f064102be1f3912b043501c6042803880df396c6e28031a496494a008c011077a00c40c18177053900c60378695077a0f641fd80110b1200c40888c6d0742030464291df04fa31fc0bf807d203617cc7fe81228063004428f83bd006202bc03882d902020112057c11100220fec2c4822507420ef43c680af09ee3772057c031077a021e18b804480e300f401d92f08063004428f80e707420ef436282ae80230ef42cd805500420514008859b00aa00c4038819d077a021c01f40118b360154010803100e2363400883fb077a365c2c5803680e3166c02a8021077a02bc0388144815f00c41de803e810f19ac6508c930fa21acc7df802318fa0182038c59b00aa068c04390ff07f60044112855b1fca3d0403880cd077a02ac17c807d1b690046018859b00aa00841de83d9053a48940088087028a00fc01b80ab0cd60e1403e8dee810f166c037c3bd00710046018859b00aa008484690a100de040417283c700220752018c03121fe0fec112855b1fca02bc2d780430b36021c12f82a70021021e1de83fb044a43fc2ad8fe5251a038c01c4031838e00c473c855b1fca070428340318382071c018850725e101267718dcf03c63992018c3d907f6106c22582130ac2071c17980e70b36015401081c101be0ef40fe8695203642f40ab82ad1e86012404382b3006209e2043c44b077a166c0e081c701be039c80d869502ae015401090bd02ea0bcc090808704410ab61098561038e07043ca8338810f030403e808520163714043838b0451088630782ac8243166c02a8021038e42f40ba844b0382037c06083bd1c363c047718dcf02420e2c0ca822082eb071c2cd81c101be0ef427b415782ae05d2199c2f9007d055e0bf81bd0d8a)) (q (ReplayFast.packedGroup 6 0x18c01c80792036042c02882ff06b501e60558091011e018c01c880f062e01e48a98fad037247742ad856720b60bfc738928d012a019c066809f0926124478184c920ed02566e881990102023203cc80f062e021c055809100c617cc03c82ff0c5a3b24127803e812301c4031c0950006018c7c683b107fa0f5c23c82ff01220ecc735808f01aa0b2c30480ad006e164401340d5818e19ca04ac00300c639ac23c810301561e2c00191b301aa050406d832a80c7025403183d72386040c001913f025d0356001814b0292031c90e4095803a0ecc00183d7058a036c16387352386040c13680d880c700741fe83b307ae470c08180030122025404c826b00c6036c09d80d501b3410c05540d5a4ba092c85b86fd061205d4090408f811e017a069c693031e19e420391a90bde0a9c00182f5040a0f6c04580d300ea12d423c8029004e0abc01280aa81a708cc16d40cb819608341e5818081970f241e781a680a3014401340c386060182050c3ed03f61c9c14f926680f70f740fe83270806192431590f506e617dc03d90b280df0e2c03e806e81370754238846b1d39025e0d081a3154102267a486331e9501ee17790f480ef0ffc1bc406d810a018202bc05700da3de42328f6880db11ac2338f6480af3dbc7b084711ee5014e18a86b6809f0e0c1c4828e809b49dc0f6870b0531012610681a724ee09ba01ec30b060a01da01dc03b007a1a6a01dc03b009203042aa804e8093076c02980492216015c16083cd0076000c01e82f105be4654182860f050e426c0bd404980ae00ec0299153018201240368515009901b60b18003214217b41ef80d703820722026c06d00ee0c14307830b009901b61e681530336060418583e50c1e0e248ca40498076058439a80530ced00ee01e80291f0e02b400180db00da014c0a280490076022401e807a81130b0461b80608077000c02980db00da051403b860904b601241e6803d05e200ec160841301071184398403b8fde00ea03bc3cd0d021f2439c86af06de06f2024c00301b6014c01e84eb08c6128c0888147029603dc04b82f11da61a6c204858b214201240f78ebf00ee0534768406d8236013a02cc21d070e076202bc03d0051014e01e8758809b3ec4114403d8d2a040c08b803c80931ebc348403d808a18b417f803f000603642f982f91e5d00d630f91c71bf645c425e87ce8067284c5928b2713122c3427e8512805b069c11b826f0c1e059c3a44025879a061a001c31d00061a6c01281ff000605dc846840901ee03ec01a80ab0e064212012c00301fe0c6418e8301022200947c38029000a02ac171802706020514056838d01ea032c29e8022804b0304014802500570e340554025800a0f3420687311f36358c15740038d260c7418c802501aa00f4015838d000600cc0d84003805a16140158025000603fc18c84ed218e14fc2a482bb0aa2026c0c4817321b6065a019c319063a035418084151ad21cc2016c02b004a00f418c831d0d2603540b8876d071a154429f809b116a020c0d0843d116d00ae012802b0d26038c30f8b2a80570c7418c8025007a0c043498b0d0eda05c429f88b5116e3e543979008804b1a4c18c862d000604447788cf900563b940128f03027e04dc2778dd11c7e4c040298ef908d200b476491bb06d60db426e9085006500967728cf9063204440128dd108e600b4764901123760dac1b68ef909ba421402c80338df23ae2016c02d00ae0a0c04486f90d7a3ae439f82b9057638741c78f0e804b044409c8133004900ae00183190c5a3bc401e8e871dca04440f08dd1027e04e40998f03004b387471f80330952029c06186c70e8239dc785400f8916428a001c5510a9216840078041209a03fc050918d247a44a403690db000600f418e830123c2065c2628109038d003e01285a1000600f48c680ff06321524894800f01b615e40a1871b089a466c2d390e106a2043c90e923d23c2086c26281b2804b1684001831921be15442ce8549001e036c0a1871b0ae2466c870400f889244e4394400381fe1614001813d026e13b427787bb0446089c80383b303be100416b8fcf0a720f1a001c003009a152401285d7001e031c07b81df0f7500962a88446801f16142a4800303fe16ac2d484a1004a116c8ef800f087e142402e8436804b175c026858501fe009406981df044a14fc1e340258a92000c2a88448800701342c2803d231a0c6408884a301b6084c0a180f701f600942e085a7216e184c220843b088a0d4480981df08b610cc0f78225009203bc13c84c501e6000c72a86fb005636a2012c6930049047628e86e8804b036c2c28213028603ec02681ff007a463418c862d0a7e15242a8805d089a4004007802500960d3408e804905660d9c28486510b7a09e426281b3057a087c1e241b39caa398c4258db11cae0424146411da10a03ce2628e551cc608ac07986311ce503ce2e190050f2618c483e846b1ce901362c281ff000e0ae415882b70bb601347568213028603dc08e403d81fe030406d857909da078c01e800705760ac415b90e1218e133440d804d1d5a15d407982130286047607d85e10d1a087c2818c7081e703fc06084ed03c600f415d81f3218d00f607f80c109da15e406d918d06320c740fa84c9218e1274304820f1312030427683010a7e1a4c2a485510436) (ReplayFast.packedGroup 6 0x14024413d86a604f4022830b0012070c1038165042104f611d8151041a215412e413b815a01c4012803b027608ec0a8825d049247bc29586ee82770f4c00284110a561cc209cc07f03d504de168808720d504ce1eb876f007104be1f9861f061a3e7c323839907a21e64128871105ba4032053c03b014e009a090c02300da048403f816503ca04440d18246809b406c1504023804607b413892770439008e011804d051e06040368c5900721b8401d8f9520620942026c04d0045038601c84f901c23b7a077cef51dd603bc77f412993c6049e3498144809f013c142837f041904861bf838b035d03d676e8edf01ea371206ac05b01aa2bec1bf8aee81ab420406a411f84a2349414740218042015208ec313062a06aa08dc31500a200a2089c313062a2c32082c2fd02fe0d8c0d7400b80161132040c08100fe076205cc011024e04a405c84d325e24b441318105022504660128036822f02ac0148381007d04561308517004d043e012869a81bf000c06f401988fa0062085c5fb0031042623a80188103020400c40ff89ca006207ec473003103ee238801881ef11bc00c40f588da0062079c46b003103be233801881d7119400c40e988ee0062062c3270691030e1ee80c48163102c05840bd8afe0a8a050c1f10239017e088805e813701e49124095871a0e241c18aec80b71e8c1058982802b00540c8402d901241fa012c6930a7a016c0128039012a102401681bb23be013c04d8f8723e5026e0168095081206ec02d91df009e02940618e5a812b016c012802d0d2a026c04a8f8700720c5405080bd0829028606680c08137016c012802d0d2a017c04ac0cb00720c5403b83e7017a104a03bc257047a09d2024c0e904a100960168695012a009429e8048804b00ec01383e7005a044404d8095014201840bb807721ba00943fd84a503b206fc145402587ce1cc401280ac81431a5401680950196026c203803b02ee1514014804f00c20b0c20880e9014207dc61b829881430c8c05040e9857e30dc12b40a18e5e02840a240e5841a0a141378879034d025604d90dd0c46204430a404f809e025203bc1cd01fa099403b409b8136011205ec7311f36024a04dc05b005a1abc3988f9b0a7a024a016c69300e2026c2c38691074e00b41d8834a8137026c069807b80f61a4c118409b8d26034c2a285870d2a0614054919105be0ccc794407b8d26016a016c5430059015e01d8070805b1a4c03880d30d261514038803b005a14f491e80570dea43b4022807b00060b5203dc71b017a064a02bc53d0d261514038803b005a006404d80570652418403d409b805a151429e8019080644840e286e900f741c422b4057a47a1a4c2c38057074e0d1413981970155015e08a81550a6d00b6349802d007b0464038402d8d2601c42a2869309e200640ae86950a4200ec29e86a3005a01ec0bc818b00ae023c2db803c80af13c400c81750dea4b4c00182f10ce900f60ba80571032026c1ac803e805b0304196802d07ce0cbc7c183cb0dc61cc401e84128153000c18f407f80fe0062044c3090dfa022437e86370c7a3d32051c0691c521f040e8408d814602a404640df83ba1a5a05ec01b002a043a054c6430bc5028e76a83411dfd027e1d782c7046a0f1202cc0cd00b208ea04ac1f706f60872047c49502b60062046ced30c6e3b5a017ce350a6639ea00cc08d0d3200645ee402583f2496c054401982ae300c1e6802500323e1c527401996260c441f484130e5e3e44398802f03fe017400c808d011e01546498cb917822d9c8b98fbb13923ec45cf408f8dc6023429c8bfd18b215044e4402f803224f455c802f149e023400c805f1626272429f808e805f2ae4589831107d20f2c20987311f361b8c0fc872f045e3e447ca8d3f0432317c8e280eb01d2186c30c8c8f18ae486c87d80bd029e18342d9402596260c441f48025005e293c1e580ef082500be01280a316260c4400c808d00be03040178ab70e2a023c0728b65178214e45fd809510de2e72017cb13004a028c18883e9013e00ba012c0a31626006449d802511cd028e589831100320fa405184c11275028e589831100320fa4046840b0146293c89980de8147017c06080a300fa370c071c435063d037e07980e28033037c07d80f701ea000c00c8f9b01fe2f0408483111ae504266b18b1081ff037c07d80f507960fa455d872f08260c4458940df81ea0f2c07d855701ee04441f480df16c903ee08f8ab881ef02342a980f50796017408f8ab91392000c06d8ba10002155c5e08b6715763eec00c872f0e4a2e7a07ac08d231a293a00cc7cf0dde1cc48e28c5f245248bc00c861701ce0d642d683ff178103ce371873104b20c3c58840ef8e621b8c52780e3a33a2fe2047c38d079a023a06cc0f911f103561c28b86819b03341c6838b041903360d583890395030e06181ed043a05bc138409b81363a9c74f84671d4502be818803e814f067c01f409f87ce134204ac1fd048100be2608ab680130f9c0fd83cd015e13042098e2d188e3fc439787310c163e5411786e30432323c0d481a5014e00bc00484890d521a9462982a509320e94386864f066a0c92048d18d00bd023e2638bfe80f3459401d406380c6094c38a827c80c7018c128813106fa45bc30f839280c7093c076871522fe0df410440518d2a))) (q (q (ReplayFast.packedGroup 6 0x14417880bf0156009c02b805300ee0c6a02bc2f103ae35f42aa80090072000c08b80f680a7002401c80030f163cb404c810a809b15140a24049801200e4069869a8087001434d403fa45e00da01dc011001206dc0f481bd006a05fa011c011004500c611d809104b900b62bf85ad031a0852011c2510fee2b22010c011004d007e00180d7036a052a00cc003008200ea008c057001300440a2805100520214030840b02221a6c004801f007e102c087811100221a6c3418129004202b402a83cb06f649543988f9b0dc61cbc38e83e3064607e487d921b18ae323c11783a50cae196c305816b02be02ec00c81ad01921aa438282a50cda0d8200cc16b0cb6195c19183cb07c607e41d2877304d219b42dc40118032085c008811100121a6a00cc011005200440428111002a1e943988f9b0d36002400c854b0f4a1ccc36f807f01fe04e48b1805280330214049401583b6013c1c4801f04a10046042811100be01540ed8011015a03bc036802d00920c04189830d0d2a00c40118019002a1d249288609075e010c0d1837f0209010e1eb8253050e0a841fd8042806300b4024830d06a6406c01840198222076c00880ef00be021403680490d2a02b402a80230e92327c31f86410c6a1b8437386e51f221d4c36f8e5b06fe09f42a5807f00321a1429281e68087158c153812d008605a2024c11100be0044016804900aa009c04281db01de396400f868f1cf6068c01f40498d2a021c168802d002201b4056811100be015464f86e11f221c740598cb9003e09f40d1823f02fd00b6042801100da03bc056811100be01540ed8217034201240168855010d01260328048805b39ec0168e5880930044088805f00aa01b405681a10d2a0b842fa4011810a044402f805503b60044024806305d2074c0338e7b06260c3434a810500b20132033c05f0022018c088805500da094c650806680bf043c02f801f03b602140088023015a00fc2a5812080bf009c02f802500de0fdc03880871fa101c610b811105a203b431682ff021901be0428111019a150c070406587ee0c047e840638092219202fc119010a07ec0ed83f50e2a00fc0578045066201840cf83230dde1bc47ca8dfb0e3e1cbc30b835f094a0934014808707f20bdc14f806480b31e5c05a40498d32106404382d1060200440288f870d2a012426f811100e20b440088059036e04c4307812f00c50166088807105a2016407687150172082437986cc80b31a6408880590042051403f807d00aa152c03881cb105205f202cc5430d321514040404984aa04ac38a816c8013002401c811d0072021402f8145004a0154014805904a20f341c48025022900260128039010a02b40028009062a046c142820d049208ec17483ed0be9002601c808501960014056802500aa00a416184130e5e1cc47ca86e3023e495c0048ac90a9e0122004c34f001100ee023814a80630ad4150801f803e1a5400f802f0009007e34d8011015a01440a28195007600e403680ef193e1b847c8801f010e32e4037817e803f1a6c00880ad00a2051401d803924a2065403680ef0e92182400f809b02460c34018817e81371a6c01d8039002202b49288051028a06540368c9f0dc23e4407787490c12007c65c803901de06f4189803180fa0e2c6f080311cdd007e1eb8011015a10040ff82a7062e007c04f838b02f5024613788290419019e34a8130805f3e1c0178091005e017c02bc03b007100be04d80570136033c0bc818b005e000c0c185e1016e028c2d08148805f026c067817905360f748ae80c10022019c06a84350a0e02a485280e7236603647668dc303c200ba06cc11301b23714760827f11e60c2c47c40a9886a019c008844b00ea02a408980d91c6e3b0416988f304fe371206cd2b501b102a60338dc301c603e204dc0c101ba026c05480e38aa201fa06ac01101c502a60888067002217946e28095812a035204dc01101ba044c06080cd1d9a040403e8dc507be026c05441018182004406680dd022247c40bd40dd824e035c09380dd0072019c09d81270182173c07cc0390022040407c908505723b3209dc011027604f401c829311f210d418588f2827b035c093413b824e035c06080110072019c2f28dc5256a0352093cf85024e030400880cd0072044c34d908d004a039c02a813b105204f42bf82fa827703340e5820d027608a209ec17d04de09dc09dc07d09be1ada093d18d007503de79b8de101ee3cea033c06700d218a44e787b880cf1614852822500ce0e9c63f4101a31a23f2077c13b015903ae6e380fb1b99020e075808301fa03ec6f640eb9e9e37ac0848f568107379c0748f5080f33a9c07e8ea080b33d1c1e68f950e5e38aa015c0ef00563bb40758ef6805703ec0798ee8800b00a40158059000a0094118803b017e000c056802700ef0f2c0418e2a80b30014012802b00060f0c058402b800a454c0128353015a00e402a83150012153c03b4005815a05140148005007201b418a8fb0800b00a40028145004a00ac06580ad00f2033402c8061020206da02ccdad0e621b8c2638c9f042100ae00280d300e100160028145015a009402c8071000600ec0158151049209741f888b708c21bba02cc059000b02b40028029007600e416484150e621b8c62b8127027705940364005827602b4012813d0492) (ReplayFast.packedGroup 5 0x1c2c13b401380020182006c021000a0004004800d002308b401a8208801b008400f800502ca327c3a486e10c1e3e4400e40078d3600160048039000e1a5400280250002007c008800d0492005401183cd017a006c022400d8d2a004c014800d07a2009400f80110712006e1858114802700340048039000e1a5400280d707be0094201801f0006006c45787f7008a004c155401b801200e40038695000a035c1ef80250806000400f81db000605440188013805a2044083400d804a1a54000801f041a08441e680cd098d001e34a8011003e076c01281d305d2000400480390006013c00382a7080e3a6474986431d2e11fc14b80aa800f009400f81db0002013c00881d305d2002401c800305e23a4a000c01f03b6004400480390006012400082f1001a001c16f801300a1001e00680070f6e01d4360400d80021a6a003c0090072001c06b800d0185004e000801f03b6004434d802503a5001e0008049003e076c00880090072000c34d8043014e009403d85be8003012400480390006408c0008f8d004e03c439a826d000e0ec48de90eb0036003400f81db0022004c0618c830aba156c01d82e9033e14dc150807305a900ee0048039000639ec74286391d0d004e00480130071009e004803901ae004e00d86950006408c009401da38e04aa00dc0090072000c7c6801d07b60ec4811801f03b6004400d81410e8a0d2a00dc00d00d2030c00d80ac803b002401c80d7015a000c811819d0d2a01248dd800708c21bbc01f4007803e0044004803900060ad40db82ed04a50006003804900020bc400f81db0022002401c8003004a00f402180a70b7d001e34d80018022003402480010ae2002401c800301b6007c0ed8007210e0b3c0a084eb06ed006e00f8011001200e400184610dde02bc0134007801204ca000c009007246dc00083b30d2a44840094001801200e48db800301b600041ed82c5000e121400e8013809218b417f8049015a007c00480390006029c01d8e951d520a5474d400d80920f6c00f81db0022002401c8003001a004c00d82030552037c003804d00a612148db826b039e02b402b862d05fe029c01d8e951d220a047544057801200e4029801d87fa0072029c2a9001200e400183db0406006c0098049003e076c00882f10d36192416f81cf00a300941748e92809b004c1ed800900720aa40248003018e0b2c39a90130baa43ac02680ab0f1604d4046404d801200e400180d10115012609b8048803f05140268f87009a002401c832b003d013602680090072040c021404d809a051402880530092002401c80b105ce153c0724053815a004400480390006)) (q (ReplayFast.packedGroup 4 0x1e7408e8501e63a0a001c003002200740038019233600c47eb8088802b005400f923500220074894800d03fe074c1d683bb068e32d464d8ccf066e336a00ac201076a0eec0ff800d003e00540e8807506e100561da83bb06e5002e006801d0022002a000c00d003e000400e803521be0014894842f210a00ca000c01d00ba00d400a803703fa000401785eb101211342d58159004900de89480a1024a0f740624015801a00dc01a90df003a44a400f83c703a611248cd802f000a0054050834d0013002407a4037806a00740239139089a16ac0ac805d001a00e42618023006d00e60ff8037803e074a012c025098500d6980802a805b00b403c810901d23a7a018c01300321132005d00108b2169c005402d9b7636e407d8dbc80031aec000402988660002013d15d000100962cc80008047161400040218af2000200fc553000100762a480008037006c00e8e0501f6382200ec10901fa3de200dcf691bf203a47b24015a616132a009c5a1000100462a88000801b14fc0004009812a016a003c6930001001634c8001800e406c022800d0042001c0048039236e02b400280010022001c0048039236e02b400f8005193e1b847c891c7006d00360038005003e002401c800d015a129c959801307a20054956827d0e16099a00ac01f050e) (q (ReplayFast.packedGroup 3 0x4c040168003002200340008005003e04a4341808f0f3e006c1ba84e8800b0004008800d001e00aa001c08303c203ac6e540018026007c00680070002008c0018005078e088c11284051ce1001600e801f001a004400a8007002e0004011800300ba002c8948005089a466c224834d003200240ef8c84801302740044019804216ac01184b7098632740ac8509080a4a34111401780460174894804b0d4611348cd85ab002e44bc26140178042438401483a7258a009c0524001800e0044011840100020892003c01f0006003402a80110016000400b80070a4a3b7477a8ef706b203a46e48041013a01ac1ba8097136d) (ReplayFast.packedGroup 0 0x2600040088005011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28733 : (runProg 6 (evenMask 217) (s28733,get4 s28733 0) p28733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h62 h80 h84 h86 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s28733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5067,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2687 49),(R Z6857 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z160,Z4525,Z160,Z160⟩,⟨Z996,Z5223,Z996,Z996⟩,⟨Z1845,(R (R Z6112 u16 16) u80 80),Z1845,Z1845⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z340,(R Z4798 u84 84),Z340,Z340⟩,⟨Z1201,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1201,Z1201⟩,⟨(R u109 Z2115 109),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3500,(R (R Z7463 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z497,(R Z4940 u84 84),Z497,Z497⟩,⟨Z1418,Z5572,Z1418,Z1418⟩,⟨(R u109 Z2364 109),(R Z6592 u122 122),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4191 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),Z5106,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5823 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2802,Z6946,Z2802,Z2802⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4627 u39 39) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1056 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),Z6180,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3319,(R Z7356 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z366,Z4838,Z366,Z366⟩,⟨Z1254,(R Z5384 u84 84),Z1254,Z1254⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3581,Z7522,Z3581,Z3581⟩⟩,⟨⟨Z519,Z4978,Z519,Z519⟩,⟨(R u29 Z1475 29),Z5616,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6676,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4288 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5137,Z907,Z907⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R u56 Z2856 56),(R (R (R Z7080 u16 16) u80 80) u123 123),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z265,Z4739,Z265,Z265⟩,⟨(R u86 Z1139 86),Z5278,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1967,Z6260,Z1967,Z1967⟩,⟨Z3359,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z400 u80 80),Z4869,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1330,Z5514,Z1330,Z1330⟩,⟨(R u108 Z2275 108),(R Z6472 u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3635,Z7662,Z3635,Z3635⟩⟩,⟨⟨Z550,(R (R Z5004 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R (R Z6780 u16 16) u80 80),Z2522,Z2522⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,(R (R Z5166 u39 39) u103 103),Z960,Z960⟩,⟨(R Z1817 u103 103),Z6050,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3011,(R (R Z7194 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u86 Z292 86),Z4770,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1172,(R Z5331 u84 84),Z1172,Z1172⟩,⟨(R u56 Z2047 56),(R (R Z6310 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3451,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z466,Z4912,Z466,Z466⟩,⟨Z1382,Z5537,Z1382,Z1382⟩,⟨(R u109 Z2316 109),Z6540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3708,(R Z7739 u123 123),Z3708,Z3708⟩⟩,⟨⟨Z573,(R (R Z5031 u39 39) u103 103),Z573,Z573⟩,⟨Z1553,(R (R Z5717 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R Z6818 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4136,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z5075 u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2734,(R (R Z6872 u116 116) u123 123),Z2734,Z2734⟩⟩,⟨⟨Z164,(R (R Z4559 u39 39) u103 103),Z164,Z164⟩,⟨Z1000,(R (R Z5227 u39 39) u103 103),Z1000,Z1000⟩,⟨Z1851,Z6130,Z1851,Z1851⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7304 u16 16) u80 80) u122 122),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),Z4816,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1209,(R Z5363 u84 84),Z1209,Z1209⟩,⟨Z2133,Z6362,Z2133,Z2133⟩,⟨Z3512,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z501,(R (R (R Z4944 u39 39) u84 84) u103 103),Z501,Z501⟩,⟨Z1425,Z5589,Z1425,Z1425⟩,⟨(R u109 Z2421 109),(R Z6608 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4212,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z5110,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5846,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2835 u120 120),(R Z6953 u116 116),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4632 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z5258,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨Z3325,(R Z7384 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z378 u16 16),Z4842,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6432,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3591,(R Z7567 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z530,(R (R Z4983 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1485 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z6714,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z928 86),Z5142,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1760,(R Z6008 u116 116),Z1760,Z1760⟩,⟨(R (R u56 Z2865 56) u64 64),Z7086,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z277,Z4744,Z277,Z277⟩,⟨(R u86 Z1144 86),(R (R Z5285 u39 39) u103 103),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1972,(R Z6272 u116 116),Z1972,Z1972⟩,⟨Z3382,(R (R Z7419 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4877 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5522,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6486 u123 123),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3642,(R Z7673 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z556,(R (R Z5013 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1501 29),Z5674,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4483 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5177,Z982,Z982⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨Z3017,(R Z7204 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z302,Z4775,Z302,Z302⟩,⟨Z1181,(R Z5335 u84 84),Z1181,Z1181⟩,⟨(R Z2052 u39 39),(R (R Z6316 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3456,(R (R Z7444 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z475,Z4920,Z475,Z475⟩,⟨Z1386,Z5546,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z6554,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3719,(R (R Z7757 u116 116) u123 123),Z3719,Z3719⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5042,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1557 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2586 49),(R Z6830 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z720 u80 80),(R Z5079 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5797,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u86 Z2770 86),(R (R Z6934 u16 16) u80 80),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z172,(R (R Z4592 u39 39) u103 103),Z172,Z172⟩,⟨Z1005,Z5234,Z1005,Z1005⟩,⟨(R u108 Z1859 108),Z6140,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z3263 u123 123),Z7328,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨(R u56 Z1219 56),(R Z5373 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2156,(R Z6392 u122 122),Z2156,Z2156⟩,⟨Z3536,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3536,Z3536⟩⟩,⟨⟨Z506,Z4966,Z506,Z506⟩,⟨(R Z1437 u60 60),Z5599,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z6620 u122 122),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4223 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5122,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5968,Z1723,Z1723⟩,⟨(R u56 Z2841 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),Z5262,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1946 u46 46),Z6220,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3331,(R (R Z7401 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z383,Z4850,Z383,Z383⟩,⟨Z1304,(R Z5403 u84 84),Z1304,Z1304⟩,⟨(R u108 Z2220 108),(R Z6452 u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3615,(R (R Z7582 u92 92) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z539,Z4991,Z539,Z539⟩,⟨(R u93 Z1489 93),Z5638,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3855⟩⟩,⟨⟨⟨Z88,Z4425,Z88,Z88⟩,⟨Z942,Z5151,Z942,Z942⟩,⟨Z1765,(R Z6020 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2939 113),(R Z7116 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z284,Z4755,Z284,Z284⟩,⟨Z1148,Z5293,Z1148,Z1148⟩,⟨Z1976,(R (R Z6296 u16 16) u80 80),Z1976,Z1976⟩,⟨Z3397,(R (R Z7425 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z434 65),Z4888,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5526,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6512 u92 92) u116 116),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3651,(R (R Z7691 u92 92) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z560,Z5020,Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5686 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2530 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4494,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u84 84),(R Z5196 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,(R Z6080 u116 116),Z1830,Z1830⟩,⟨(R Z3021 u60 60),(R (R Z7242 u92 92) u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z317,Z4783,Z317,Z317⟩,⟨Z1191,(R Z5342 u84 84),Z1191,Z1191⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6326 u16 16) u80 80) u116 116),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3463,(R (R Z7449 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z483,Z4925,Z483,Z483⟩,⟨(R (R Z1408 u92 92) u123 123),Z5554,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u109 Z2324 109),(R Z6564 u123 123),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3737,(R Z7783 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u108 Z595 108),Z5059,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1567 29),Z5733,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z4060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4164,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z5087 u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u128 Z1641 128),Z5810,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u56 Z2789 56),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z185,Z4604,Z185,Z185⟩,⟨Z1009,Z5242,Z1009,Z1009⟩,⟨(R Z1894 u39 39),(R (R Z6173 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7347 u92 92) u116 116),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z359,(R (R Z4830 u39 39) u103 103),Z359,Z359⟩,⟨(R u86 Z1230 86),(R Z5377 u84 84),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6410,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3564,(R Z7495 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z510,(R (R Z4971 u39 39) u103 103),Z510,Z510⟩,⟨(R u29 Z1470 29),Z5603,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z6660 u116 116),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4263 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5129,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5984,Z1749,Z1749⟩,⟨(R u56 Z2847 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z247,Z4734,Z247,Z247⟩,⟨(R u86 Z1133 86),(R (R Z5269 u39 39) u103 103),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1961,Z6246,Z1961,Z1961⟩,⟨Z3339,(R (R Z7407 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z391,Z4858,Z391,Z391⟩,⟨Z1322,Z5510,Z1322,Z1322⟩,⟨(R u108 Z2269 108),Z6460,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3619,(R Z7635 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z544,Z4997,Z544,Z544⟩,⟨(R u93 Z1493 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6769,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4440 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z5159,Z954,Z954⟩,⟨(R Z1812 u103 103),Z6038,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u62 Z2963 62),(R (R Z7190 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z288,(R (R Z4760 u39 39) u103 103),Z288,Z288⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨Z2043,(R (R Z6304 u16 16) u80 80),Z2043,Z2043⟩,⟨Z3422,(R (R (R Z7432 u16 16) u80 80) u123 123),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z447 65),Z4907,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z6528 u92 92) u123 123),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3675,(R (R (R Z7720 u92 92) u116 116) u122 122),Z3675,Z3675⟩⟩,⟨⟨Z564,Z5024,Z564,Z564⟩,⟨(R u93 Z1529 93),Z5697,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),(R Z6800 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4520,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R (R (R Z5200 u39 39) u84 84) u103 103),Z992,Z992⟩,⟨(R Z1840 u44 44),(R Z6094 u123 123),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z329,(R Z4788 u84 84),Z329,Z329⟩,⟨Z1197,(R Z5351 u84 84),Z1197,Z1197⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6334 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3489,(R (R Z7457 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z491,Z4932,Z491,Z491⟩,⟨(R Z1412 u123 123),(R (R Z5561 u39 39) u103 103),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2357 109),(R Z6580 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3758,(R (R Z7806 u116 116) u123 123),Z3758,Z3758⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5063,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R Z6846 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5068,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2708 113),Z6859,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z161,Z4528,Z161,Z161⟩,⟨Z997,Z5224,Z997,Z997⟩,⟨(R u108 Z1846 108),Z6114,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3211,(R (R Z7299 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z343,Z4813,Z343,Z343⟩,⟨Z1206,(R Z5356 u84 84),Z1206,Z1206⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3503,(R (R Z7464 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z498,(R Z4941 u84 84),Z498,Z498⟩,⟨Z1419,Z5576,Z1419,Z1419⟩,⟨(R Z2381 u126 126),(R Z6594 u123 123),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),(R (R Z5107 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5827 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2828,(R Z6948 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4628 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1057 29),Z5252,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,(R Z6192 u92 92),Z1924,Z1924⟩,⟨Z3320,Z7362,Z3320,Z3320⟩⟩,⟨⟨Z369,Z4839,Z369,Z369⟩,⟨(R u29 Z1255 29),(R Z5385 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6420,Z2205,Z2205⟩,⟨Z3582,(R Z7525 u116 116),Z3582,Z3582⟩⟩,⟨⟨Z522,Z4979,Z522,Z522⟩,⟨(R u29 Z1477 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),(R Z6680 u122 122),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4293 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z908 u22 22),Z5138,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,⟨(R u56 Z2859 56),Z7082,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z270 u22 22),Z4740,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1140 86),Z5279,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨Z3372,(R (R Z7413 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z401 u80 80),Z4871,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1341,Z5515,Z1341,Z1341⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6476,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3637,Z7663,Z3637,Z3637⟩⟩,⟨⟨Z551,Z5005,Z551,Z551⟩,⟨(R u93 Z1498 93),Z5666,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4472,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z962,(R (R Z5167 u39 39) u103 103),Z962,Z962⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨Z3012,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u86 Z293 86),Z4772,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1173,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1173,Z1173⟩,⟨Z2048,(R (R Z6312 u16 16) u80 80),Z2048,Z2048⟩,⟨Z3452,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z470,(R (R Z4913 u39 39) u103 103),Z470,Z470⟩,⟨Z1383,Z5541,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R Z6546 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3710,(R Z7742 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z579,(R (R Z5035 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1554 29),Z5718,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z6821,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,(R Z5076 u84 84),Z715,Z715⟩,⟨Z1606,(R (R Z5791 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z165,(R (R Z4560 u39 39) u103 103),Z165,Z165⟩,⟨Z1002,Z5228,Z1002,Z1002⟩,⟨(R u108 Z1853 108),Z6134,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7305 u16 16) u80 80) u123 123),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z350 u103 103),Z4817,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 Z1210 56),(R Z5364 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨Z3517,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z502,(R Z4945 u84 84),Z502,Z502⟩,⟨Z1427,(R (R Z5590 u39 39) u103 103),Z1427,Z1427⟩,⟨(R u109 Z2424 109),Z6612,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5114,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5856,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7053 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4647 u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z5259,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1940,Z6204,Z1940,Z1940⟩,⟨Z3326,(R (R Z7398 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z379 u16 16),Z4844,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6434,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3596,Z7570,Z3596,Z3596⟩⟩,⟨⟨Z531,Z4985,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4392 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5143,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z6012,Z1761,Z1761⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7089 u116 116),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u86 Z281 86),Z4750,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1145 86),(R (R Z5286 u39 39) u103 103),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1973,Z6280,Z1973,Z1973⟩,⟨Z3385,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3385,Z3385⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4878 u39 39) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5523,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6496 u92 92),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3644,(R Z7674 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z557,Z5014,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5675,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4484 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z983 u84 84),Z5178,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨Z3018,(R Z7209 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z305,(R (R Z4776 u39 39) u103 103),Z305,Z305⟩,⟨Z1184,(R Z5339 u84 84),Z1184,Z1184⟩,⟨Z2069,(R (R Z6318 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3458,(R (R Z7445 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z476,(R Z4921 u84 84),Z476,Z476⟩,⟨Z1400,(R (R Z5551 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z6556,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3722,(R Z7770 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5046,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1564 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R Z6831 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5801,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u86 Z2779 86),(R (R Z6936 u16 16) u80 80),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z174,Z4596,Z174,Z174⟩,⟨Z1006,Z5236,Z1006,Z1006⟩,⟨(R u108 Z1862 108),(R Z6146 u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7332 u92 92),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z354,Z4826,Z354,Z354⟩,⟨(R u56 Z1220 56),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6402,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3538,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3538,Z3538⟩⟩,⟨⟨Z507,Z4967,Z507,Z507⟩,⟨(R Z1439 u60 60),(R (R Z5600 u39 39) u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R Z6622 u123 123),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4224 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5126,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5970 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u56 Z2843 56),(R (R Z7069 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1125 86),Z5263,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1951,(R Z6224 u122 122),Z1951,Z1951⟩,⟨Z3333,(R (R Z7402 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z385,(R (R Z4851 u39 39) u103 103),Z385,Z385⟩,⟨Z1307,(R Z5407 u84 84),Z1307,Z1307⟩,⟨(R u108 Z2222 108),Z6454,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3616,(R (R Z7585 u92 92) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z541,Z4992,Z541,Z541⟩,⟨(R u93 Z1490 93),Z5642,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4428,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z944,Z5152,Z944,Z944⟩,⟨Z1785,(R Z6024 u123 123),Z1785,Z1785⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z7173 u16 16) u80 80),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R u86 Z285 86),Z4756,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1154,Z5297,Z1154,Z1154⟩,⟨Z2030,(R (R Z6298 u16 16) u80 80),Z2030,Z2030⟩,⟨Z3399,(R (R Z7426 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z440 65),Z4897,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6516 u92 92),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3656,(R Z7697 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z561,(R (R Z5021 u39 39) u103 103),Z561,Z561⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5688,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,(R Z5197 u84 84),Z988,Z988⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R Z3022 u60 60),Z7261,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4785 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1193,(R Z5343 u84 84),Z1193,Z1193⟩,⟨(R Z2078 u103 103),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3465,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z486,Z4926,Z486,Z486⟩,⟨(R (R Z1409 u92 92) u123 123),Z5558,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2325 109),Z6570,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3739,(R (R Z7785 u116 116) u123 123),Z3739,Z3739⟩⟩,⟨⟨(R u108 Z600 108),Z5060,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1568 29),Z5737,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4172,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z5102,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5817 u39 39) u103 103),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u56 Z2792 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z188 u84 84),Z4620,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1010,Z5246,Z1010,Z1010⟩,⟨(R u109 Z1905 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R Z7349 u92 92),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z360,Z4831,Z360,Z360⟩,⟨Z1235,(R Z5381 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z6412,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3566,(R Z7512 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z511,Z4972,Z511,Z511⟩,⟨(R u29 Z1471 29),Z5607,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u128 Z2469 128),(R (R Z6664 u116 116) u122 122),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,(R (R Z5130 u39 39) u103 103),Z883,Z883⟩,⟨Z1750,(R Z5988 u92 92),Z1750,Z1750⟩,⟨(R u56 Z2850 56),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z249,(R Z4735 u84 84),Z249,Z249⟩,⟨(R u86 Z1134 86),Z5272,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1962,Z6254,Z1962,Z1962⟩,⟨Z3351,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z392,Z4859,Z392,Z392⟩,⟨Z1323,Z5511,Z1323,Z1323⟩,⟨(R u108 Z2270 108),Z6462,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3620,(R (R Z7637 u92 92) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z545,Z5001,Z545,Z545⟩,⟨(R u93 Z1494 93),Z5656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6771,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4444,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z955,Z5160,Z955,Z955⟩,⟨(R Z1813 u103 103),Z6040,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u86 Z289 86),Z4761,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1169,(R Z5327 u84 84),Z1169,Z1169⟩,⟨(R u56 Z2044 56),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3427,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z455,Z4908,Z455,Z455⟩,⟨Z1376,(R (R Z5534 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6534,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3677,Z7733,Z3677,Z3677⟩⟩,⟨⟨Z565,Z5028,Z565,Z565⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5701,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u113 Z2558 113),Z6806,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3938⟩⟩,⟨⟨⟨Z141,(R (R Z4521 u39 39) u103 103),Z141,Z141⟩,⟨Z993,(R Z5203 u84 84),Z993,Z993⟩,⟨Z1841,Z6102,Z1841,Z1841⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7295 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z331,(R Z4789 u84 84),Z331,Z331⟩,⟨Z1198,(R Z5352 u84 84),Z1198,Z1198⟩,⟨(R Z2082 u120 120),(R (R Z6336 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3491,(R (R (R Z7458 u16 16) u80 80) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z492,Z4936,Z492,Z492⟩,⟨Z1414,(R (R Z5565 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3759,Z7808,Z3759,Z3759⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5064,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z5754,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u56 Z2647 56),Z6848,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4117,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z671,Z5072,Z671,Z671⟩,⟨(R u93 Z1593 93),Z5773,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2719 113),(R Z6861 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z162,(R (R Z4557 u39 39) u103 103),Z162,Z162⟩,⟨Z998,Z5225,Z998,Z998⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7301 u16 16) u80 80) u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z347,Z4814,Z347,Z347⟩,⟨Z1207,(R Z5358 u84 84),Z1207,Z1207⟩,⟨(R u109 Z2121 109),Z6354,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3505,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z499,(R Z4942 u84 84),Z499,Z499⟩,⟨Z1421,Z5580,Z1421,Z1421⟩,⟨(R u109 Z2412 109),(R Z6596 u123 123),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3764⟩⟩,⟨⟨⟨Z35,Z4205,Z35,Z35⟩,⟨(R Z773 u80 80),Z5108,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5831 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2831,Z6949,Z2831,Z2831⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4629 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1065 u22 22),Z5253,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1934,Z6194,Z1934,Z1934⟩,⟨Z3321,(R Z7364 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z372,Z4840,Z372,Z372⟩,⟨Z1278,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1278,Z1278⟩,⟨Z2209,(R Z6426 u116 116),Z2209,Z2209⟩,⟨Z3585,(R Z7533 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z525,Z4980,Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),Z5619,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2505 49),(R Z6692 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4295 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z926 86),Z5139,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7084 u92 92),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z275,Z4742,Z275,Z275⟩,⟨(R u86 Z1142 86),Z5280,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1969,Z6264,Z1969,Z1969⟩,⟨Z3373,(R (R Z7415 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z402,Z4875,Z402,Z402⟩,⟨Z1350,Z5520,Z1350,Z1350⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6478,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3639,(R Z7664 u122 122),Z3639,Z3639⟩⟩,⟨⟨Z554,Z5007,Z554,Z554⟩,⟨(R u93 Z1499 93),Z5667,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4476,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R (R Z5171 u39 39) u103 103),Z979,Z979⟩,⟨Z1819,Z6056,Z1819,Z1819⟩,⟨Z3015,(R (R Z7197 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z295,Z4773,Z295,Z295⟩,⟨Z1177,(R Z5333 u84 84),Z1177,Z1177⟩,⟨(R u56 Z2049 56),(R (R Z6313 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3454,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z471,Z4915,Z471,Z471⟩,⟨Z1384,Z5542,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R Z6548 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3716,(R Z7746 u123 123),Z3716,Z3716⟩⟩,⟨⟨(R Z586 u16 16),Z5037,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R Z6823 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4019 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R Z5077 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5795 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6887,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z166,Z4563,Z166,Z166⟩,⟨Z1003,Z5229,Z1003,Z1003⟩,⟨(R u108 Z1855 108),Z6136,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u128 Z3245 128),Z7310,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4818 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 Z1211 56),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2144,Z6368,Z2144,Z2144⟩,⟨Z3521,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3521,Z3521⟩⟩,⟨⟨Z503,(R Z4947 u84 84),Z503,Z503⟩,⟨Z1430,Z5593,Z1430,Z1430⟩,⟨Z2435,Z6614,Z2435,Z2435⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4219,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5116,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7054,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4655,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1082 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z6212 u116 116),Z1943,Z1943⟩,⟨Z3327,(R (R Z7399 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z380,Z4848,Z380,Z380⟩,⟨(R u93 Z1292 93),(R Z5398 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6436,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3613,(R Z7572 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z532,Z4986,Z532,Z532⟩,⟨(R u93 Z1487 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4401,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z5147,Z936,Z936⟩,⟨Z1762,Z6014,Z1762,Z1762⟩,⟨(R u49 Z2895 49),(R Z7107 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z282,Z4751,Z282,Z282⟩,⟨(R u86 Z1146 86),(R (R Z5287 u39 39) u103 103),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1974,(R (R Z6293 u16 16) u80 80),Z1974,Z1974⟩,⟨Z3393,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z406,(R (R Z4882 u39 39) u103 103),Z406,Z406⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5524 u39 39) u103 103),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u108 Z2283 108),(R Z6500 u92 92),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3645,Z7678,Z3645,Z3645⟩⟩,⟨⟨Z558,Z5015,Z558,Z558⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5681 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2528 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4487,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z984 u84 84),Z5182,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨Z3019,(R Z7216 u92 92),Z3019,Z3019⟩⟩,⟨⟨Z308,Z4777,Z308,Z308⟩,⟨Z1186,(R Z5340 u84 84),Z1186,Z1186⟩,⟨Z2071,(R (R Z6320 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3460,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z477,Z4923,Z477,Z477⟩,⟨Z1403,Z5552,Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z6558 u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3733,Z7772,Z3733,Z3733⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5050,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1565 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),(R (R Z6833 u92 92) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4159 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z722,(R Z5081 u84 84),Z722,Z722⟩,⟨(R (R Z1631 u16 16) u64 64),Z5802,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6937 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z178,Z4600,Z178,Z178⟩,⟨Z1007,Z5238,Z1007,Z1007⟩,⟨(R Z1867 u116 116),Z6154,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7339,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z356,Z4827,Z356,Z356⟩,⟨(R u56 Z1221 56),(R Z5375 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6404,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3540,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3540,Z3540⟩⟩,⟨⟨Z508,Z4968,Z508,Z508⟩,⟨(R u29 Z1468 29),Z5601,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6656 u116 116),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4227,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5127,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5972 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u56 Z2844 56),(R (R Z7070 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4706,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1128 86),Z5267,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1956,(R (R Z6234 u16 16) u80 80),Z1956,Z1956⟩,⟨Z3335,(R (R Z7403 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z386,Z4852,Z386,Z386⟩,⟨Z1317,(R Z5411 u84 84),Z1317,Z1317⟩,⟨(R u108 Z2224 108),Z6456,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3617,(R (R Z7620 u116 116) u122 122),Z3617,Z3617⟩⟩,⟨⟨Z542,Z4993,Z542,Z542⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6766,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4436,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z945,Z5156,Z945,Z945⟩,⟨(R Z1788 u39 39),Z6030,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2952 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z286,Z4757,Z286,Z286⟩,⟨Z1155,Z5298,Z1155,Z1155⟩,⟨Z2041,(R (R Z6300 u16 16) u80 80),Z2041,Z2041⟩,⟨Z3417,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z441 65),Z4904,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5531,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6520 u92 92),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3665,(R (R Z7699 u92 92) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z562,Z5022,Z562,Z562⟩,⟨(R u93 Z1527 93),Z5692,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6793,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4516,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R Z5198 u84 84),Z990,Z990⟩,⟨Z1834,Z6088,Z1834,Z1834⟩,⟨(R Z3023 u60 60),Z7268,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4786 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1195,(R Z5345 u84 84),Z1195,Z1195⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6330 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3467,(R (R Z7453 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z488,Z4928,Z488,Z488⟩,⟨(R (R Z1410 u92 92) u123 123),(R (R Z5559 u39 39) u103 103),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2326 109),Z6572,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3741,(R Z7803 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u108 Z606 108),Z5061,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1569 29),Z5738,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2613 113),(R Z6842 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4187,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z750 u47 47),Z5103,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1659,(R (R Z5818 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u56 Z2794 56),(R (R Z6942 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z189,(R (R Z4623 u39 39) u103 103),Z189,Z189⟩,⟨Z1015,Z5247,Z1015,Z1015⟩,⟨(R u109 Z1906 109),(R (R Z6176 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3317,Z7353,Z3317,Z3317⟩⟩,⟨⟨Z363,Z4833,Z363,Z363⟩,⟨(R u86 Z1241 86),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2177 108),Z6414,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3572,(R Z7513 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z512,Z4973,Z512,Z512⟩,⟨(R u29 Z1473 29),Z5608,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z6666 u116 116) u123 123),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4283 u39 39) u84 84) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z905 u22 22),Z5131,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1752,Z5990,Z1752,Z1752⟩,⟨(R u56 Z2852 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z258,Z4737,Z258,Z258⟩,⟨(R u86 Z1136 86),Z5276,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1963,Z6256,Z1963,Z1963⟩,⟨Z3352,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3352,Z3352⟩⟩,⟨⟨Z395,(R (R Z4860 u39 39) u103 103),Z395,Z395⟩,⟨Z1327,Z5512,Z1327,Z1327⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6464,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3632,(R (R Z7641 u92 92) u123 123),Z3632,Z3632⟩⟩,⟨⟨Z546,Z5002,Z546,Z546⟩,⟨(R u93 Z1495 93),Z5657,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z6773 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z958,Z5164,Z958,Z958⟩,⟨(R Z1814 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2965 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u86 Z290 86),Z4767,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1170,(R Z5328 u84 84),Z1170,Z1170⟩,⟨Z2045,(R (R (R Z6308 u16 16) u80 80) u92 92),Z2045,Z2045⟩,⟨Z3433,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z459,Z4909,Z459,Z459⟩,⟨Z1380,Z5535,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3689,(R Z7735 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z567,(R (R Z5029 u39 39) u103 103),Z567,Z567⟩,⟨(R u93 Z1532 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6807 u92 92),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3980⟩⟩,⟨⟨⟨Z158,(R (R Z4523 u39 39) u103 103),Z158,Z158⟩,⟨Z994,(R Z5207 u84 84),Z994,Z994⟩,⟨(R Z1843 u44 44),Z6106,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z332,(R (R (R Z4791 u39 39) u84 84) u103 103),Z332,Z332⟩,⟨Z1199,(R Z5353 u84 84),Z1199,Z1199⟩,⟨(R u45 Z2084 45),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3496,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3496,Z3496⟩⟩,⟨⟨Z495,(R Z4938 u84 84),Z495,Z495⟩,⟨Z1415,Z5567,Z1415,Z1415⟩,⟨(R u109 Z2360 109),Z6586,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3760,(R Z7833 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5065 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2652 u60 60),(R Z6850 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4124,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z5074 u84 84),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2731,(R Z6870 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z163,(R (R Z4558 u39 39) u103 103),Z163,Z163⟩,⟨Z999,Z5226,Z999,Z999⟩,⟨(R u108 Z1849 108),Z6122,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),Z4815,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 Z1208 56),(R Z5362 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2122 109),(R Z6360 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3506,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3506,Z3506⟩⟩,⟨⟨Z500,(R Z4943 u84 84),Z500,Z500⟩,⟨Z1424,Z5587,Z1424,Z1424⟩,⟨(R u109 Z2420 109),(R Z6606 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z5109,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6950,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4631 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z5257,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1936,Z6200,Z1936,Z1936⟩,⟨Z3323,(R Z7371 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4841 u39 39) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1281 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6428 u116 116),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3589,(R (R Z7554 u116 116) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z529,Z4982,Z529,Z529⟩,⟨(R u93 Z1484 93),Z5620,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R Z6696 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4296 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z927 86),(R (R Z5140 u39 39) u103 103),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1759,Z6000,Z1759,Z1759⟩,⟨(R (R u56 Z2864 56) u64 64),Z7085,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4743 u39 39) u103 103),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1143 86),Z5284,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1971,(R Z6270 u116 116),Z1971,Z1971⟩,⟨Z3375,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4876 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1354 u92 92),Z5521,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u108 Z2279 108),Z6480,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3641,(R Z7665 u123 123),Z3641,Z3641⟩⟩,⟨⟨Z555,Z5011,Z555,Z555⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4481 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5173,Z980,Z980⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨Z3016,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3016,Z3016⟩⟩,⟨⟨Z300,Z4774,Z300,Z300⟩,⟨Z1180,(R Z5334 u84 84),Z1180,Z1180⟩,⟨(R u56 Z2050 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3455,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z3455,Z3455⟩⟩,⟨⟨Z472,Z4916,Z472,Z472⟩,⟨Z1385,(R (R Z5543 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z6552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3718,(R Z7755 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5041,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1556 29),Z5720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),(R Z6829 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R Z5078 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),Z5796,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z6932 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z167,(R (R Z4591 u39 39) u103 103),Z167,Z167⟩,⟨Z1004,Z5230,Z1004,Z1004⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R u128 Z3246 128),Z7311,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4821,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1218,(R Z5368 u84 84),Z1218,Z1218⟩,⟨Z2146,Z6386,Z2146,Z2146⟩,⟨Z3524,(R (R Z7479 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z504,(R Z4951 u84 84),Z504,Z504⟩,⟨(R Z1435 u60 60),Z5597,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z6616,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4220,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5119 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨(R (R Z2838 u103 103) u120 120),Z7056,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z5261,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u46 46),Z6216,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3328,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z382,Z4849,Z382,Z382⟩,⟨(R u93 Z1293 93),(R Z5402 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2219 108),(R Z6444 u123 123),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3614,Z7574,Z3614,Z3614⟩⟩,⟨⟨Z536,Z4990,Z536,Z536⟩,⟨(R u93 Z1488 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6736,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4417,Z87,Z87⟩,⟨Z941,(R (R Z5149 u39 39) u103 103),Z941,Z941⟩,⟨Z1763,Z6016,Z1763,Z1763⟩,⟨(R u49 Z2913 49),(R Z7112 u116 116),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u86 Z283 86),Z4754,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1147 86),(R (R Z5291 u39 39) u103 103),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1975,(R (R Z6294 u16 16) u80 80),Z1975,Z1975⟩,⟨Z3395,(R (R Z7424 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z408 1),Z4884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1358 u122 122),Z5525,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6504 u92 92),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3649,(R Z7689 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z559,Z5016,Z559,Z559⟩,⟨(R u29 Z1506 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4492,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z985 u84 84),(R Z5194 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R Z6078 u116 116),Z1828,Z1828⟩,⟨(R Z3020 u60 60),(R Z7227 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z314,Z4779,Z314,Z314⟩,⟨Z1187,(R Z5341 u84 84),Z1187,Z1187⟩,⟨Z2074,(R (R (R Z6325 u16 16) u80 80) u116 116),Z2074,Z2074⟩,⟨Z3462,(R (R Z7448 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z478,Z4924,Z478,Z478⟩,⟨(R Z1407 u92 92),Z5553,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6560 u122 122),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3735,(R Z7774 u123 123),Z3735,Z3735⟩⟩,⟨⟨Z593,(R Z5057 u84 84),Z593,Z593⟩,⟨(R u29 Z1566 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),(R (R Z6837 u92 92) u123 123),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4160 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,(R Z5083 u84 84),Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),Z5806,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2787,(R (R Z6938 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z180,Z4602,Z180,Z180⟩,⟨Z1008,(R (R Z5239 u39 39) u103 103),Z1008,Z1008⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u128 Z3300 128),(R Z7345 u92 92),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z357,Z4829,Z357,Z357⟩,⟨(R u86 Z1229 86),(R Z5376 u84 84),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6408 u92 92),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3559,(R Z7490 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z509,Z4970,Z509,Z509⟩,⟨(R u29 Z1469 29),Z5602,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6658 u116 116),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4261 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5128,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5980,Z1737,Z1737⟩,⟨(R u56 Z2846 56),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z244,Z4733,Z244,Z244⟩,⟨(R u86 Z1132 86),Z5268,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1957,(R (R Z6236 u16 16) u80 80),Z1957,Z1957⟩,⟨Z3337,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z389,Z4854,Z389,Z389⟩,⟨Z1321,Z5509,Z1321,Z1321⟩,⟨(R Z2241 u123 123),Z6458,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3618,(R Z7634 u92 92),Z3618,Z3618⟩⟩,⟨⟨Z543,(R (R Z4994 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1492 93),Z5654,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z6768 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4439 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,(R (R Z5157 u39 39) u103 103),Z953,Z953⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨(R u62 Z2953 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u86 Z287 86),Z4759,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1158,Z5302,Z1158,Z1158⟩,⟨(R u56 Z2042 56),(R (R Z6302 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3420,(R (R Z7430 u16 16) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z446 65),(R Z4905 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5532,Z1369,Z1369⟩,⟨(R u108 Z2290 108),(R (R Z6524 u92 92) u122 122),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3672,(R (R Z7706 u92 92) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z563,Z5023,Z563,Z563⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5693,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u113 Z2554 113),(R Z6795 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4517,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z991,(R Z5199 u84 84),Z991,Z991⟩,⟨Z1837,(R Z6092 u122 122),Z1837,Z1837⟩,⟨(R Z3024 u60 60),(R (R Z7293 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z328,(R Z4787 u84 84),Z328,Z328⟩,⟨Z1196,(R Z5347 u84 84),Z1196,Z1196⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6332 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3488,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z489,(R (R Z4929 u39 39) u103 103),Z489,Z489⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R Z5560 u39 39) u103 103),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u109 Z2328 109),(R Z6578 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3756,(R Z7804 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5062,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1580 93),Z5742,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z6844,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,Z5104,Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5822 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2796 56),(R (R (R Z6944 u16 16) u80 80) u123 123),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4624 u39 39) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1042,Z5249,Z1042,Z1042⟩,⟨(R u109 Z1917 109),Z6178,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3318,Z7354,Z3318,Z3318⟩⟩,⟨⟨Z365,Z4837,Z365,Z365⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5383 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),Z6416,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3575,(R (R Z7516 u92 92) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z518,Z4974,Z518,Z518⟩,⟨(R u29 Z1474 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u128 Z2475 128),(R (R Z6668 u116 116) u123 123),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u22 22),Z5133,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨(R u56 Z2853 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z262,Z4738,Z262,Z262⟩,⟨(R u86 Z1137 86),(R (R Z5277 u39 39) u103 103),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1966,Z6258,Z1966,Z1966⟩,⟨Z3357,(R (R Z7411 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z398,(R (R Z4868 u39 39) u103 103),Z398,Z398⟩,⟨Z1328,(R (R Z5513 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6470 u116 116),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3633,(R Z7661 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z548,Z5003,Z548,Z548⟩,⟨(R u93 Z1496 93),Z5658,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4451,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z959,(R (R Z5165 u39 39) u103 103),Z959,Z959⟩,⟨Z1815,Z6046,Z1815,Z1815⟩,⟨(R Z2970 u60 60),(R (R Z7193 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z291,(R Z4768 u84 84),Z291,Z291⟩,⟨Z1171,(R Z5330 u84 84),Z1171,Z1171⟩,⟨(R u56 Z2046 56),(R (R Z6309 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3434,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z465,Z4910,Z465,Z465⟩,⟨Z1381,Z5536,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6538,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3707,Z7737,Z3707,Z3707⟩⟩,⟨⟨Z568,(R (R Z5030 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5710,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨Z2575,(R Z6812 u116 116),Z2575,Z2575⟩,Z3983⟩⟩,⟨⟨⟨Z159,(R (R Z4524 u39 39) u103 103),Z159,Z159⟩,⟨Z995,Z5222,Z995,Z995⟩,⟨(R Z1844 u44 44),(R (R Z6110 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7297 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z334,(R Z4794 u84 84),Z334,Z334⟩,⟨Z1200,(R Z5354 u84 84),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3498,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z496,(R Z4939 u84 84),Z496,Z496⟩,⟨Z1416,Z5571,Z1416,Z1416⟩,⟨(R u109 Z2362 109),Z6588,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5066,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2682 49),Z6852,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28733 ok28733)
