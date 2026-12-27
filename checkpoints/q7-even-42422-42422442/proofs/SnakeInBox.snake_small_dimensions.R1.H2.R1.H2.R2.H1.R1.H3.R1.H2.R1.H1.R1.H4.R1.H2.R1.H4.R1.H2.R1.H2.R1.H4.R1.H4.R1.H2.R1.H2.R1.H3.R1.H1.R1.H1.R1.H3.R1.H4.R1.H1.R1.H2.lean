import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s23226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319805012) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 94566053838892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027423944) (lf 135254426697816) (lf 14027423944) (lf 14027423944)) (lf 16443416757)) (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 891797947766325260) (lf 1433647) (lf 1433647)) (lf 53332287348809) (lf 3195157)) (node (node (lf 96217938911367) (lf 116560447045686) (lf 96217938911367) (lf 96217938911367)) (node (lf 516139) (lf 8560036922513145774088) (lf 516139) (lf 516139)) (lf 1925349) (lf 3359067)) (node (node (lf 118209782145159) (lf 6715371534432717832222) (lf 118209782145159) (lf 118209782145159)) (node (lf 128106595147973) (lf 936839992024809494) (lf 128106595147973) (lf 128106595147973)) (lf 128108608430249) (lf 13087653934))) (node (node (node (lf 1597579) (lf 116557896908816) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 95665968119854) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 972891881875374148) (lf 1744981) (lf 1744981)) (lf 135805928259766)) (node (node (lf 900812294115631236) (lf 100066161770526) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12282405043) (lf 882795697320525860) (lf 12282405043) (lf 12282405043)) (lf 778323) (lf 3195173)) (node (node (lf 114908697059465) (lf 13691191372) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341855) (lf 8560181037701221892104) (lf 8523341855) (lf 8523341855)) (lf 7047258181) (lf 3260777)) (node (node (lf 10478164980977407000588) (lf 819742001116659742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035209) (lf 8560036937906308562980) (lf 128107132035209) (lf 128107132035209)) (lf 62129722466349) (lf 878288799225069596))) (node (node (node (lf 13221568645) (lf 7527028265980833103888) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 7896161336625625464904) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9002984002601856041108) (lf 13872496543862660726840)) (node (node (lf 42334217805837) (lf 11275075624) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 16375832692) (lf 99517816152213) (lf 99517816152213)) (lf 6510321693) (lf 3375413)) (node (node (lf 29139004465157) (lf 1032312) (lf 29139004465157) (lf 29139004465157)) (node (lf 125908377215173) (lf 91268994875406) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3449251)) (node (node (lf 1286289) (lf 86869875228702) (lf 1286289) (lf 1286289)) (node (lf 1679437) (lf 135251071254566) (lf 1679437) (lf 1679437)) (lf 8523751535) (lf 954870333990141982))) (node (node (node (lf 4765048839) (lf 7822239221555506102288) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 8053981280) (lf 59927477723173) (lf 59927477723173)) (lf 119311441649815) (lf 3285391)) (node (node (lf 7527046280383705464964) (lf 109962840309806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 1108016360619688046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8523604055) (lf 3162439)) (node (node (lf 1237015) (lf 819740902544556060) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1071971070053826574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911047) (lf 878296495001272336)) (node (node (lf 95119098552453) (lf 92366493712424) (lf 95119098552453) (lf 95119098552453)) (node (lf 130305886822541) (lf 13960249412) (lf 130305886822541) (lf 130305886822541)) (lf 7986896979) (lf 107213927350316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087211632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 7822239238048180518958) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912656949392) (lf 114362363183160) (lf 114912656949392) (lf 114912656949392)) (lf 69827109511283)) (node (node (lf 9740205152083120300036) (lf 109961632350236) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594852366) (lf 1107970729880502284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 66526426865737) (lf 3277079)) (node (node (lf 783713206245908618) (lf 12214796342) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466539) (lf 13959757832) (lf 1466539) (lf 1466539)) (lf 1990887) (lf 3375457)) (node (node (lf 963870385950048390) (lf 756691606870229022) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 114912455614601) (lf 13959872534) (lf 114912455614601) (lf 114912455614601)) (lf 1049465172316979368) (lf 13691805772))) (node (node (node (lf 872488965) (lf 9664659472) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 7896026217641687826484) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327403610133) (lf 972891882009591878) (lf 64327403610133) (lf 64327403610133)) (lf 66528440393833)) (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1071947981182058534) (lf 16308953267) (lf 16308953267)) (lf 1810643) (lf 3211559)) (node (node (lf 14026940553) (lf 14227996756) (lf 14026940553) (lf 14026940553)) (node (lf 680003) (lf 9395699724) (lf 680003) (lf 680003)) (lf 7852564549) (lf 3342701)) (node (node (lf 14832345237) (lf 7896125284738862252062) (lf 14832345237) (lf 14832345237)) (node (lf 8560226109437932765320) (lf 127554355527716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307900154029) (lf 900827138327379996))) (node (node (node (lf 11074183301) (lf 774698309201002512) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 954875279644983372) (lf 1400875) (lf 1400875)) (lf 65426915254343) (lf 2007261)) (node (node (lf 112710479093899) (lf 95669054717996) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517749035156) (lf 130852286480440) (lf 99517749035156) (lf 99517749035156)) (lf 14832804045) (lf 3178809)) (node (node (lf 99516339626131) (lf 7822176177757792567324) (lf 99516339626131) (lf 99516339626131)) (node (lf 8412670170696942895236) (lf 108861181181966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274567) (lf 3359103)) (node (node (lf 352291) (lf 774711503340535848) (lf 352291) (lf 352291)) (node (lf 12249124504285601153036) (lf 972891879862108198) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040935654) (lf 774711505823563816))) (node (node (node (lf 13355786375) (lf 900799097828081680) (lf 13355786375) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 1269883) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122609976533143) (lf 3350935)) (node (node (lf 1171471) (lf 11677728814) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 6124994647185017716744) (lf 135801968320663) (lf 135801968320663)) (lf 8523603999) (lf 3342663)) (node (node (lf 47830836371463) (lf 918820094346887196) (lf 47830836371463) (lf 47830836371463)) (node (lf 57729259987013) (lf 91269397528596) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959) (lf 900827137522073616)) (node (node (lf 99517413499013) (lf 7822230229749414133804) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132620) (lf 118760544075846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880243) (lf 107214061436974)))) (node (node (node (node (lf 1335429) (lf 86871082516496) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 819750798149206062) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 134154378182712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 66528440279127)) (node (node (lf 92918464454789) (lf 10469769244) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384938639) (lf 10403086356) (lf 131403384938639) (lf 131403384938639)) (lf 14564376788) (lf 3473693)) (node (node (lf 9346855575561) (lf 13422559304) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 972852292208754696) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3490145)) (node (node (lf 237595) (lf 783713203023888414) (lf 237595) (lf 237595)) (node (lf 119311039013061) (lf 130851950936086) (lf 119311039013061) (lf 119311039013061)) (lf 15906726091) (lf 786499))) (node (node (node (lf 2483134469) (lf 6420178585559972954128) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 98964503199796) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400518164) (lf 1044953874765250648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 66528440164409)) (node (node (lf 24740957888523) (lf 10604232734) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 1007672) (lf 31339638464533) (lf 31339638464533)) (lf 1827019) (lf 3375405)) (node (node (lf 10134659219) (lf 14362214486) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 127552744914956) (lf 1728707) (lf 1728707)) (lf 16443580645) (lf 3457393)) (node (node (lf 10551960965571011592206) (lf 954849990877544478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 1044925280483213348) (lf 1663051) (lf 1663051)) (lf 15906480301) (lf 107212853674012))) (node (node (node (lf 1105927) (lf 7822203192758487072784) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 112158240014412) (lf 11611234443) (lf 11611234443)) (lf 47834326425623) (lf 14093884496544902529086)) (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (node (lf 134152566636692) (lf 1044943975603830854) (lf 134152566636692) (lf 134152566636692)) (lf 14832738461) (lf 3522875)) (node (node (lf 117108525670533) (lf 7822203199355556839452) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217821732469624815622) (lf 130851414065166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798663) (lf 3473791)) (node (node (lf 1400995) (lf 7896017203845363302440) (lf 1400995) (lf 1400995)) (node (lf 130305886871749) (lf 1703992) (lf 130305886871749) (lf 130305886871749)) (lf 16040902830) (lf 107213658914856))) (node (node (node (lf 11208417415) (lf 918813497277120528) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 698136016963354636) (lf 130303739125925) (lf 130303739125925)) (lf 8191327264458147414166) (lf 3383707)) (node (node (lf 3154255887) (lf 112162266251316) (lf 3154255887) (lf 3154255887)) (node (lf 135252212498582) (lf 738665109437841416) (lf 135252212498582) (lf 135252212498582)) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 10256777044238822162438) (lf 963856089681149980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259986953) (lf 114359141859348) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642341) (lf 107212048367632)) (node (node (lf 8412526040113757855906) (lf 819749698637578284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449698319) (lf 15839395948) (lf 7449698319) (lf 7449698319)) (lf 66528306159669) (lf 918841538581725238)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 963865985285799982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 1108019656671526968) (lf 16309215443) (lf 16309215443)) (lf 113038991888536552793096246)) (node (node (lf 756683911430455428) (lf 92369580261406) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130853629116558) (lf 114359612391446) (lf 130853629116558) (lf 130853629116558)) (lf 761939) (lf 3408159)) (node (node (lf 149534722326536) (lf 116561923440716) (lf 149534722326536) (lf 149534722326536)) (node (lf 4228309023) (lf 7969876220142187741192) (lf 4228309023) (lf 4228309023)) (lf 8929278100447367282850) (lf 3309923)) (node (node (lf 1269907) (lf 7379517371482252951582) (lf 1269907) (lf 1269907)) (node (lf 119310502109321) (lf 8560262110191096102934) (lf 119310502109321) (lf 119310502109321)) (lf 1941613) (lf 1597560))) (node (node (node (lf 4630814725) (lf 711647913478176784) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 963870384271835190) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 1099005866386817128) (lf 134704470204565) (lf 134704470204565)) (lf 66527500640313)) (node (node (lf 24740957921293) (lf 100066832859176) (lf 24740957921293) (lf 24740957921293)) (node (lf 93089501971846011145191444) (lf 14496784472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663131) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 983136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 936830095883141134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3162487)) (node (node (lf 14966579343) (lf 86868935573534) (lf 14966579343) (lf 14966579343)) (node (lf 15772262603) (lf 13960003622) (lf 15772262603) (lf 15772262603)) (lf 7584211051) (lf 878296495940796446))) (node (node (node (lf 4764803079) (lf 6715425569931664982032) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 116556689178708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 135804250415315) (lf 3162371)) (node (node (lf 112711552835717) (lf 11543707692) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 127557308735592) (lf 65424767508503) (lf 65424767508503)) (lf 794719) (lf 3195205)) (node (node (lf 954848892909928580) (lf 7822230220953321111580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127008023044231) (lf 936856484162600974) (lf 127008023044231) (lf 127008023044231)) (lf 16577798375) (lf 878287698908119056)) (node (node (lf 55528894341157) (lf 900812290893873192) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 15972810808) (lf 114912724033677) (lf 114912724033677)) (lf 202317723713640) (lf 878301994438541356))) (node (node (node (lf 1122313) (lf 79173293834256) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 747682759690207244) (lf 129753983303844) (lf 129753983303844)) (lf 9076798001593970114710) (lf 3326217)) (node (node (lf 96216999387275) (lf 12080513076) (lf 96216999387275) (lf 96216999387275)) (node (lf 1405189058262908968) (lf 747672308692598792) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 193520556802136) (lf 3391829)) (node (node (lf 118209782145171) (lf 85769960816668) (lf 118209782145171) (lf 118209782145171)) (node (lf 57730333745161) (lf 1107999867475509268) (lf 57730333745161) (lf 57730333745161)) (lf 66527500509225) (lf 10603749406)) (node (node (lf 1368103) (lf 954857687458938924) (lf 1368103) (lf 1368103)) (node (lf 1504253957554880526) (lf 127557845188696) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16443662549) (lf 109964249923656))))) (node (node (node (node (node (lf 155655) (lf 10939662432) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 94566456492076) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912656949392) (lf 130857453863016) (lf 114912656949392) (lf 114912656949392)) (lf 134705544077493)) (node (node (lf 79791760605864921497911300) (lf 95667980976156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 114359612309516) (lf 61026049777679) (lf 61026049777679)) (lf 66526963769431) (lf 3277077)) (node (node (lf 6420178585566483398790) (lf 117659958689846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516123) (lf 9127264264) (lf 516123) (lf 516123)) (lf 1876163) (lf 3391835)) (node (node (lf 819742003734659206) (lf 7379454321087469649950) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 110514274869385) (lf 10066788374) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521) (lf 12080930868))) (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 95665565597742) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 1044949475913433156) (lf 46734814781461) (lf 46734814781461)) (lf 135805928128694)) (node (node (lf 9597722763) (lf 109961766567966) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 11141341222) (lf 12148170899) (lf 12148170899)) (lf 778315) (lf 3309861)) (node (node (lf 14026940559) (lf 13691240524) (lf 14026940559) (lf 14026940559)) (node (lf 565315) (lf 972891877848842248) (lf 565315) (lf 565315)) (lf 7047258149) (lf 3309929)) (node (node (lf 10478164998020038606868) (lf 819742002056183838) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107668906121) (lf 11006312484) (lf 128107668906121) (lf 128107668906121)) (lf 13429720636300764741676) (lf 756694358065217564))) (node (node (node (lf 10000375941) (lf 7822176171160722800656) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 109958679756872) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9003002017000365523092) (lf 13872496542763149099064)) (node (node (lf 95117487743115) (lf 11275206696) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 16509747227) (lf 134702322573477) (lf 134702322573477)) (lf 6241820749) (lf 3391797)) (node (node (lf 46732801187861) (lf 7822131141761518780444) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289221) (lf 936839991487938574) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3187075)) (node (node (lf 10604478608) (lf 86869875294238) (lf 10604478608) (lf 10604478608)) (node (lf 59928551661581) (lf 972868784883171366) (lf 59928551661581) (lf 59928551661581)) (lf 69826572574767) (lf 107212987695134))) (node (node (node (lf 9597689991) (lf 819734304535265296) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8456634464) (lf 59926403915789) (lf 59926403915789)) (lf 135804250415255) (lf 3293443)) (node (node (lf 7527046286980976582794) (lf 112161863598126) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617327796375) (lf 78074452492296) (lf 100617327796375) (lf 100617327796375)) (lf 6376054815) (lf 3211591)) (node (node (lf 30238650327059) (lf 7822320292945868685340) (lf 30238650327059) (lf 30238650327059)) (node (lf 1035945575395639430) (lf 1098992667818098702) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911015) (lf 878297594512916496)) (node (node (lf 125905692598437) (lf 92367030583336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898132676) (lf 118760409858116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577896691) (lf 107213927415852)))) (node (node (node (node (lf 1106053) (lf 13087260784) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 7896026214343152943150) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 118761215164472) (lf 1728595) (lf 1728595)) (lf 69827109511271)) (node (node (lf 92918464454791) (lf 112160655638556) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594819598) (lf 738675560569667598) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 66526963769417) (lf 3375389)) (node (node (lf 783713206245908614) (lf 12214845494) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466523) (lf 118756383326216) (lf 1466523) (lf 1466523)) (lf 1892547) (lf 3408225)) (node (node (lf 963870386419851398) (lf 756691607272882206) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 128107668906183) (lf 118757322850326) (lf 128107668906183) (lf 128107668906183)) (lf 128108541313192) (lf 14228676692))) (node (node (node (lf 1409359877) (lf 9664708624) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 819754096281436212) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135043605) (lf 1044949476047650886) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393785)) (node (node (lf 13624270987) (lf 10603986974) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1107976778201088038) (lf 16308920467) (lf 16308920467)) (lf 1810635) (lf 3260711)) (node (node (lf 936828446616682632) (lf 14228062292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1614019) (lf 108861046964236) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3285391)) (node (node (lf 14832345229) (lf 918821193455861790) (lf 14832345229) (lf 14832345229)) (node (lf 8560262138234951729288) (lf 130852890460196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906676941) (lf 918841536836894748))) (node (node (node (lf 13221666949) (lf 6715398548333900709904) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 963882478497087564) (lf 3154485291) (lf 3154485291)) (lf 48934106488855) (lf 1941725)) (node (node (lf 112711552835723) (lf 98967589650476) (lf 112711552835723) (lf 112711552835723)) (node (lf 134152566751396) (lf 114362363895876) (lf 134152566751396) (lf 134152566751396)) (lf 1810645) (lf 3277113)) (node (node (lf 117108525670547) (lf 756690505747988508) (lf 117108525670547) (lf 117108525670547)) (node (lf 8412670172895966150788) (lf 13959806990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3383707)) (node (node (lf 417827) (lf 7379481348182792060968) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 1071971071664439334) (lf 114912724082885) (lf 114912724082885)) (lf 131407344877742) (lf 878297596123529256))) (node (node (node (lf 10134610055) (lf 900799098767605776) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 135250333098102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 135804653068439) (lf 3449251)) (node (node (lf 17043571204107) (lf 11677859886) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617260679318) (lf 7305586267904576503816) (lf 100617260679318) (lf 100617260679318)) (lf 14967038111) (lf 3375433)) (node (node (lf 47832447049751) (lf 954848890426392604) (lf 47832447049751) (lf 47832447049751)) (node (lf 40136939708425) (lf 936839991890591764) (lf 40136939708425) (lf 40136939708425)) (lf 9076870068535266164902) (lf 918841536031588368)) (node (node (lf 125906229502117) (lf 810742497369554988) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854107422429315212) (lf 127556637229126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643) (lf 107214061633582)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 918829989548884014) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 135253889826872) (lf 14430150867) (lf 14430150867)) (lf 66528440279095)) (node (node (lf 110510650499205) (lf 10469900316) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218677297294) (lf 747682760361295894) (lf 96218677297294) (lf 96218677297294)) (lf 14564376776) (lf 3490077)) (node (node (lf 1224988445433233416) (lf 13422690376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094074909) (lf 1044909887320424456) (lf 4094074909) (lf 4094074909)) (lf 1925283) (lf 3514795)) (node (node (lf 253979) (lf 783713204097630238) (lf 253979) (lf 253979)) (node (lf 128107132035269) (lf 134150485868566) (lf 128107132035269) (lf 128107132035269)) (lf 15906726059) (lf 1597536))) (node (node (node (lf 4630618117) (lf 6715326490739862650896) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 7896125297933001785398) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704738771141) (lf 1071975472529522776) (lf 134704738771141) (lf 134704738771141)) (lf 66528306077785)) (node (node (lf 42333143932939) (lf 94569274638376) (lf 42333143932939) (lf 42333143932939)) (node (lf 64325255864357) (lf 13154607172) (lf 64325255864357) (lf 64325255864357)) (lf 1826971) (lf 3391789)) (node (node (lf 12013707411) (lf 14362280022) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 129751768203276) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3482023)) (node (node (lf 10551960982613777399830) (lf 963857189192777758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 630859) (lf 11140530214) (lf 630859) (lf 630859)) (lf 1067481769849749676) (lf 107212853723164))) (node (node (node (lf 1006706695) (lf 783705507516235792) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 112158642667596) (lf 15772000427) (lf 15772000427)) (lf 65426781003799) (lf 14093884496544902398014)) (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 1107994370387132486) (lf 1499191) (lf 1499191)) (lf 1810589) (lf 3350935)) (node (node (lf 117110136348821) (lf 7895990175650529263644) (lf 117110136348821) (lf 117110136348821)) (node (lf 127008023060679) (lf 134149948997646) (lf 127008023060679) (lf 127008023060679)) (lf 7986798631) (lf 3506559)) (node (node (lf 1466531) (lf 810740298346299432) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 14496235576) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281) (lf 107213659029544))) (node (node (node (lf 13355901063) (lf 954842293356625936) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 698139315498287116) (lf 130303739125901) (lf 130303739125901)) (lf 9076798002144061571222) (lf 3178761)) (node (node (lf 2080497675) (lf 116560312827956) (lf 2080497675) (lf 2080497675)) (node (lf 66524279136309) (lf 7969732104954111623176) (lf 66524279136309) (lf 66524279136309)) (lf 1585320401457348696) (lf 3359055)) (node (node (lf 10256777044239291965446) (lf 963856090218020892) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 57730333745221) (lf 972891878654148628) (lf 57730333745221) (lf 57730333745221)) (lf 66528037642313) (lf 107212048416784)) (node (node (lf 8412490009117514285188) (lf 918828888426643500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375923727) (lf 15973613678) (lf 6375923727) (lf 6375923727)) (lf 66528306044981) (lf 954870335600754742)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 963865985822670894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 936857587298123844) (lf 14430134419) (lf 14430134419)) (lf 135805995245751)) (node (node (lf 900799099506311300) (lf 94568603549726) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1044920335768289302) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761931) (lf 3473695)) (node (node (lf 79724190736521) (lf 117661435084876) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341879) (lf 8560172030501967134728) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 3342691)) (node (node (lf 1269899) (lf 7822239229252087496734) (lf 1269899) (lf 1269899)) (node (lf 128106595131529) (lf 91270471270436) (lf 128106595131529) (lf 128106595131529)) (lf 62129722712141) (lf 1032227))) (node (node (node (lf 9463472261) (lf 711647914015047696) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 100063075106870) (lf 128104447385737) (lf 128104447385737)) (node (lf 9003002018649834406084) (lf 1108013065641574504) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312)) (node (node (lf 42333143965709) (lf 109962437656616) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593337380) (lf 15570526312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 999920077649821850) (lf 3408175)) (node (node (lf 1220629) (lf 1032288) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 82472901722126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676901) (lf 3342711)) (node (node (lf 999886538786652302) (lf 86869472444446) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758980235) (lf 118758396592166) (lf 13758980235) (lf 13758980235)) (lf 62129856929839) (lf 878297595452440606))) (node (node (node (lf 1543626759) (lf 7822230214356251344912) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 116556689244244) (lf 1417261) (lf 1417261)) (lf 119311441748119) (lf 3187075)) (node (node (lf 112711552966797) (lf 11543756844) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 1108004265991782488) (lf 30239992635415) (lf 30239992635415)) (lf 8523620447) (lf 3260741)) (node (node (lf 954862087519248530) (lf 7822239228152575868956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1035945575462789314) (lf 936857583674245134) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257863) (lf 878288798419763216)) (node (node (lf 88255274378863047984037892) (lf 954855486422417448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306960662733) (lf 16375513144) (lf 130306960662733) (lf 130306960662733)) (lf 202317723697256) (lf 900827139401121836))) (node (node (node (lf 22541129293831) (lf 79173293899792) (lf 22541129293831) (lf 22541129293831)) (node (lf 129753983303820) (lf 10403020812) (lf 129753983303820) (lf 129753983303820)) (lf 1777753) (lf 3408145)) (node (node (lf 96216999387271) (lf 12080578612) (lf 96216999387271) (lf 96216999387271)) (node (lf 516157) (lf 7305658325498614562824) (lf 516157) (lf 516157)) (lf 942181) (lf 3539285)) (node (node (lf 100615985488007) (lf 85770363469852) (lf 100615985488007) (lf 100615985488007)) (node (lf 12101532535098123534344) (lf 90170020102166) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 108807751488355205487820840) (lf 13087522846)) (node (node (lf 30239724216359) (lf 963864886311043116) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262754990112782) (lf 129756868477016) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 16443662517) (lf 112163273179212))))) (node (node (node (node (node (lf 286727) (lf 13087146080) (lf 286727) (lf 286727)) (node (lf 96218610196615) (lf 94566456623148) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027423888) (lf 135255500439656) (lf 14027423888) (lf 14027423888)) (lf 1103514964915290292)) (node (node (lf 9740205152082650513412) (lf 98966515908636) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 972862741059141644) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 53332287332425) (lf 3162391)) (node (node (lf 711647915559436422) (lf 12214599734) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1007679) (lf 107761266884616) (lf 1007679) (lf 1007679)) (lf 1876131) (lf 3473755)) (node (node (lf 963857191810515078) (lf 756691605259616286) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 119311039013063) (lf 107762206408726) (lf 119311039013063) (lf 119311039013063)) (lf 128108541542600) (lf 13087719478))) (node (node (node (lf 7158066364012550996100) (lf 9664462864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 95665968250926) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327403610181) (lf 1098992671441977412) (lf 64327403610181) (lf 64327403610181)) (lf 1112522164304265398)) (node (node (lf 11476770955) (lf 112160789856286) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 891803996086911014) (lf 16308936883) (lf 16308936883)) (lf 104576584825608356753915930) (lf 3326245)) (node (node (lf 9731940489) (lf 117661971955796) (lf 9731940489) (lf 9731940489)) (node (lf 581699) (lf 1044949471886901256) (lf 581699) (lf 581699)) (lf 7315693637) (lf 3342697)) (node (node (lf 10478164998020038606860) (lf 900806794409476126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8560262142083443769540) (lf 13959987236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093) (lf 878296495806578716))) (node (node (node (lf 11074117765) (lf 756683909751963664) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 109959216627784) (lf 127554691580040) (lf 127554691580040)) (lf 9003002018649834291348) (lf 1040507)) (node (node (lf 112709673787531) (lf 11275272232) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 16510050422) (lf 134702322573461) (lf 134702322573461)) (lf 6241820701) (lf 3424565)) (node (node (lf 10182981046450943836164) (lf 711654511487467548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412670172896167502018) (lf 9529917454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449944167) (lf 3219847)) (node (node (lf 303139) (lf 7895981175048344272936) (lf 303139) (lf 303139)) (node (lf 12249124504285601153092) (lf 1044926379994841126) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7584210991) (lf 107212987891742))) (node (node (node (lf 10134560903) (lf 819734305474789392) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 8456700000) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 118211661586583) (lf 3318163)) (node (node (lf 7527046286980775231620) (lf 116559910174766) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 936826796945555464) (lf 135801968418983) (lf 135801968418983)) (lf 1040479) (lf 3260743)) (node (node (lf 47832446984211) (lf 7822338307344378200092) (lf 47832446984211) (lf 47832446984211)) (node (lf 1646665) (lf 1107999867072856078) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 878301992559493136)) (node (node (lf 99517145063557) (lf 7822203208151649861676) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117504253868195217548) (lf 127556503011396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662515) (lf 107213927465004)))) (node (node (node (node (lf 1138821) (lf 13087260792) (lf 1138821) (lf 1138821)) (node (lf 127004935774343) (lf 819750796135940142) (lf 127004935774343) (lf 127004935774343)) (node (lf 5839167571) (lf 127557308317752) (lf 5839167571) (lf 5839167571)) (lf 69827109511255)) (node (node (lf 110510650499207) (lf 116558702215196) (lf 110510650499207) (lf 110510650499207)) (node (lf 96218744414351) (lf 10403037198) (lf 96218744414351) (lf 96218744414351)) (lf 12691900403601495457864) (lf 3391773)) (node (node (lf 783713206178758790) (lf 116561655005256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1400987) (lf 127552476479496) (lf 1400987) (lf 1400987)) (lf 1892515) (lf 3440993)) (node (node (lf 7896026205551422750854) (lf 7822203200455068467230) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 119310502125705) (lf 127553416003606) (lf 119310502125705) (lf 119310502125705)) (lf 128108407095464) (lf 14362894422))) (node (node (node (lf 2483101701) (lf 6715317483540607893520) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 963869284357554228) (lf 31338833158153) (lf 31338833158153)) (node (lf 102762974726248130400632852) (lf 1098992671576195142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440295513)) (node (node (lf 7453250302387237781643) (lf 10604118046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 458779) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810587) (lf 3309863)) (node (node (lf 1204243) (lf 14228111444) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 13959790604) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3375473)) (node (node (lf 990878240020267148) (lf 918821193858514974) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8560262142083443769480) (lf 135250937036836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906676909) (lf 954870333855924252))) (node (node (node (lf 13221798021) (lf 7379481334988652527632) (lf 13221798021) (lf 13221798021)) (node (lf 7181033515) (lf 963882478899740748) (lf 7181033515) (lf 7181033515)) (lf 65426915254295) (lf 16376496348)) (node (node (lf 95117487743109) (lf 100067101294636) (lf 95117487743109) (lf 95117487743109)) (node (lf 134152566751380) (lf 1107993270875504708) (lf 134152566751380) (lf 134152566751380)) (lf 14832803997) (lf 3359035)) (node (node (lf 117110136283283) (lf 7895981168451274506268) (lf 117110136283283) (lf 117110136283283)) (node (lf 1630279) (lf 118756785979406) (lf 1630279) (lf 1630279)) (lf 7449927751) (lf 3408255)) (node (node (lf 1351843) (lf 7822203205952626606120) (lf 1351843) (lf 1351843)) (node (lf 130306155323595) (lf 13153894456) (lf 130306155323595) (lf 130306155323595)) (lf 131407344877742) (lf 900812295390167080))) (node (node (node (lf 11208351879) (lf 7822338300747308433424) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 10402988040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 135804116066455) (lf 3482023)) (node (node (lf 25840603766799) (lf 11677925422) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252212596902) (lf 6125057697579801018376) (lf 135252212596902) (lf 135252212596902)) (lf 14967029918) (lf 3457353)) (node (node (lf 10256777031044682629126) (lf 954848890963263516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57730333745223) (lf 9932570644) (lf 57730333745223) (lf 57730333745223)) (lf 1908841) (lf 963877532305375248)) (node (node (lf 125905692565637) (lf 7896026213243641315372) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898083468) (lf 14497218648) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1108019665060905138) (lf 107214061682734)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 954858786031042606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309199059) (lf 1098997064119550008) (lf 16309199059) (lf 16309199059)) (lf 66528440148023)) (node (node (lf 110512261111941) (lf 10469965852) (lf 110512261111941) (lf 110512261111941)) (node (lf 130853629149350) (lf 10403102742) (lf 130853629149350) (lf 130853629149350)) (lf 14564360392) (lf 3522845)) (node (node (lf 149534722342924) (lf 13422755912) (lf 149534722342924) (lf 149534722342924)) (node (lf 4094009373) (lf 7305793433487435923464) (lf 4094009373) (lf 4094009373)) (lf 1990851) (lf 3539297)) (node (node (lf 1286299) (lf 783713205037154334) (lf 1286299) (lf 1286299)) (node (lf 114912455598217) (lf 135249997512726) (lf 114912455598217) (lf 114912455598217)) (lf 16040943819) (lf 917571))) (node (node (node (lf 2483200005) (lf 7379409277394614468624) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 918834387998048310) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307415701) (lf 1098997070293794904) (lf 119311307415701) (lf 119311307415701)) (lf 66528306077753)) (node (node (lf 15944059559941) (lf 95668786282536) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 13288824902) (lf 64325255864341) (lf 64325255864341)) (lf 1728715) (lf 3457325)) (node (node (lf 14161191059) (lf 14362329174) (lf 14161191059) (lf 14161191059)) (node (lf 97926090784102505085681668) (lf 972891878117277708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638241445) (lf 3539313)) (node (node (lf 10551960982613777399822) (lf 963857189729648670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 876619) (lf 107763280150566) (lf 876619) (lf 876619)) (lf 1957999) (lf 878294296917508126))) (node (node (node (lf 1543577607) (lf 783705508053106704) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 112158642733132) (lf 11745452171) (lf 11745452171)) (lf 65426780905495) (lf 14093884496544365527102)) (node (node (lf 95118293049477) (lf 11543511084) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 118761215164443) (lf 31339772698647) (lf 31339772698647)) (lf 1826911) (lf 3547567)) (node (node (lf 117110136283269) (lf 783712103512260636) (lf 117110136283269) (lf 117110136283269)) (node (lf 118210990497927) (lf 135249460641806) (lf 118210990497927) (lf 118210990497927)) (lf 6912794663) (lf 3539327)) (node (node (lf 1351717) (lf 7896026211044618059816) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 15570108472) (lf 121510062301381) (lf 121510062301381)) (lf 1657386792662171752) (lf 878297596391964716))) (node (node (node (lf 13356032135) (lf 954842294296150032) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 698140415009931276) (lf 130303739076749) (lf 130303739076749)) (lf 9076770979996205891734) (lf 3211529)) (node (node (lf 2080497671) (lf 117659824472116) (lf 2080497671) (lf 2080497671)) (node (lf 66524279136297) (lf 8560027915313891016712) (lf 66524279136297) (lf 66524279136297)) (lf 193520556818524) (lf 3457359)) (node (node (lf 100615985488019) (lf 963856090620674076) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166948361) (lf 1071971070456479764) (lf 48933166948361) (lf 48933166948361)) (lf 66528037642281) (lf 10469531676)) (node (node (lf 8412526037914533249156) (lf 7896161321232462676012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449665551) (lf 16376266868) (lf 7449665551) (lf 7449665551)) (lf 66528305913909) (lf 107214598438966)))) (node (node (node (node (lf 1204363) (lf 109960827043856) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 963865986225324078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309182611) (lf 7969885260326791331908) (lf 16309182611) (lf 16309182611)) (lf 135805189939383)) (node (node (lf 900812293645844612) (lf 95668115193886) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1071941933532561430) (lf 1466419) (lf 1466419)) (lf 1007709) (lf 3490079)) (node (node (lf 9731956877) (lf 13690994764) (lf 9731956877) (lf 9731956877)) (node (lf 4228243487) (lf 936857583271591944) (lf 4228243487) (lf 4228243487)) (lf 7315726437) (lf 3178857)) (node (node (lf 1286173) (lf 7896026205547059920926) (lf 1286173) (lf 1286173)) (node (lf 128107668971721) (lf 747687701855387684) (lf 128107668971721) (lf 128107668971721)) (lf 62129722712109) (lf 1032259))) (node (node (node (lf 10000343173) (lf 711647914417700880) (lf 10000343173) (lf 10000343173)) (node (lf 92919873962120) (lf 100063611977782) (lf 92919873962120) (lf 92919873962120)) (node (lf 8117540287063797563540) (lf 1099009164921700462) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543863466164280)) (node (node (lf 42334217707533) (lf 116559507521576) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337364) (lf 15838961772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321749) (lf 3457327)) (node (node (lf 29139004465171) (lf 983152) (lf 29139004465171) (lf 29139004465171)) (node (lf 117111747322053) (lf 936831195394785294) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845) (lf 3375481)) (node (node (lf 1302685) (lf 86869875097630) (lf 1302685) (lf 1302685)) (node (lf 15772246155) (lf 127554489745446) (lf 15772246155) (lf 15772246155)) (lf 7584211047) (lf 878301993499017246))) (node (node (node (lf 2617434119) (lf 810727105280507920) (lf 2617434119) (lf 2617434119)) (node (lf 24741897609229) (lf 117656200806486) (lf 24741897609229) (lf 24741897609229)) (lf 135804653084887) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 98967723868206) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258007) (lf 1108013062084804712) (lf 65424633258007) (lf 65424633258007)) (lf 6510338079) (lf 3293509)) (node (node (lf 954862087049461892) (lf 819740900531290140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 963880284776317062) (lf 972891878251495438) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257831) (lf 756694357259911184)) (node (node (lf 88255274414891845003001860) (lf 963862687287787560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306155323533) (lf 16509747256) (lf 130306155323533) (lf 130306155323533)) (lf 1990771) (lf 918828892922937388))) (node (node (node (lf 40133315338247) (lf 86871887822876) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062944631225090188) (lf 85221546852364) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348821) (lf 3457297)) (node (node (lf 96217938927759) (lf 12080627764) (lf 96217938927759) (lf 96217938927759)) (node (lf 499755) (lf 936839991085285384) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3359063)) (node (node (lf 118208171532423) (lf 85770363666460) (lf 118208171532423) (lf 118208171532423)) (node (lf 12101532535098123517960) (lf 91269531746326) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 108807456308923179341512744) (lf 11275624488)) (node (node (lf 88858040197222780681601030) (lf 963864886713696300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1504262754990080014) (lf 130856380121176) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16443547861) (lf 112163273244748))))) (node (node (node (node (node (lf 548871) (lf 13087260768) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 6715425586424339398702) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027391120) (lf 135255903092846) (lf 14027391120) (lf 14027391120)) (lf 2023543)) (node (node (lf 9740205152083120300038) (lf 100066027552796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142328842320922066958) (lf 1044920335097200652) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 66526963769429) (lf 3211543)) (node (node (lf 783705509597364358) (lf 12214730806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558540946620442) (lf 108860778528776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925351) (lf 3318163)) (node (node (lf 963870386419851410) (lf 756691606333358110) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 128107132035271) (lf 108861718052886) (lf 128107132035271) (lf 128107132035271)) (lf 128108541542568) (lf 13423370312))) (node (node (node (lf 1089541) (lf 9664593936) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 7527091336166825705524) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933972254741) (lf 8560262135479863541828) (lf 48933972254741) (lf 48933972254741)) (lf 135805122822326)) (node (node (lf 13624254603) (lf 116558836432926) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1044926383417786406) (lf 12282388627) (lf 12282388627)) (lf 1827037) (lf 3162407)) (node (node (lf 14026940557) (lf 14227865684) (lf 14026940557) (lf 14026940557)) (node (lf 614467) (lf 8560262102494514708488) (lf 614467) (lf 614467)) (lf 7315693605) (lf 3195245)) (node (node (lf 10537312397) (lf 900806795349000222) (lf 10537312397) (lf 10537312397)) (node (lf 7969930299079227113608) (lf 118758262374436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061) (lf 878300893853155356))) (node (node (node (lf 13221601413) (lf 756683910691487760) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 954875278705459276) (lf 127554691563656) (lf 127554691563656)) (lf 1761367) (lf 2007277)) (node (node (lf 95118293049483) (lf 11275321384) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 13959913528) (lf 134702322458773) (lf 134702322458773)) (lf 6241755165) (lf 3424567)) (node (node (lf 10182981059645083369476) (lf 6346436651858344083484) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8412634141899923931268) (lf 107761669537806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986815079) (lf 3416479)) (node (node (lf 319523) (lf 774711501327269928) (lf 319523) (lf 319523)) (node (lf 12249052438445024641036) (lf 936856485773213734) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8523735087) (lf 107212987940894))) (node (node (node (lf 11208302727) (lf 7527172381168909221904) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 85221547401228) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 135804653068487) (lf 3326211)) (node (node (lf 7527046286980976582788) (lf 117659421818926) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968418967) (lf 936830095480487944) (lf 135801968418967) (lf 135801968418967)) (lf 778271) (lf 3293511)) (node (node (lf 30238650327047) (lf 918820092333621276) (lf 30238650327047) (lf 30238650327047)) (node (lf 48933166964805) (lf 82473304375316) (lf 48933166964805) (lf 48933166964805)) (lf 16577781927) (lf 900809545336029200)) (node (node (lf 125906229469349) (lf 783720901618548780) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707800064226900869260) (lf 13960265798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577880275) (lf 918841538044854318)))) (node (node (node (node (lf 1204357) (lf 85771570872336) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 819750797746552878) (lf 100617059360903) (lf 100617059360903)) (node (lf 5704933395) (lf 130855843250232) (lf 5704933395) (lf 5704933395)) (lf 69827109511223)) (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971431) (lf 972862741193359374) (lf 131403384971431) (lf 131403384971431)) (lf 119311441764553) (lf 3440925)) (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (node (lf 11946770586) (lf 130851011411976) (lf 11946770586) (lf 11946770586)) (lf 1990891) (lf 3473761)) (node (node (lf 1269787) (lf 7895990176750040891422) (lf 1269787) (lf 1269787)) (node (lf 128106595147913) (lf 129752439291926) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 786467))) (node (node (node (lf 4630585349) (lf 702640715162943504) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 963869284760207412) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762974708232082422267924) (lf 8560262136579375169606) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 66528440295481)) (node (node (lf 1155085) (lf 10604183582) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1269816) (lf 1482805) (lf 1482805)) (lf 1827027) (lf 3326247)) (node (node (lf 1543675923) (lf 14362083414) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 118756651761676) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3408241)) (node (node (lf 1302559) (lf 954849990474891294) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443753096) (lf 972867685371543588) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307497500845) (lf 107212853608476))) (node (node (node (lf 7231862348606289805445) (lf 7527055287578597376016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 112158642536524) (lf 11745468587) (lf 11745468587)) (lf 65426781003847) (lf 14093884496544902529118)) (node (node (lf 112709673787525) (lf 112161729380396) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098977826827436180) (lf 114362498113606) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810637) (lf 3391803)) (node (node (lf 99516339626117) (lf 774704904257503260) (lf 99516339626117) (lf 99516339626117)) (node (lf 5839069255) (lf 127552879132686) (lf 5839069255) (lf 5839069255)) (lf 7449927719) (lf 3441023)) (node (node (lf 1368227) (lf 7822230227550390878248) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 13288128568) (lf 114912724082829) (lf 114912724082829)) (lf 16040935598) (lf 918826693899681832))) (node (node (node (lf 13355835527) (lf 918813496337596432) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 114359612276744) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 2080514063) (lf 11677974574) (lf 2080514063) (lf 2080514063)) (node (lf 135252212596886) (lf 90169080578056) (lf 135252212596886) (lf 135252212596886)) (lf 1585320401457348696) (lf 3391821)) (node (node (lf 10256777044239291965458) (lf 954848891365916700) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 48933166964745) (lf 118757188632596) (lf 48933166964745) (lf 48933166964745)) (lf 66528037642343) (lf 107212048302096)) (node (node (lf 6641602578041397330052) (lf 819749696624312364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033746447) (lf 15570960488) (lf 5033746447) (lf 5033746447)) (lf 2007157) (lf 918841538447507508)))) (node (node (node (node (lf 1204359) (lf 95667175669776) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 954858786970566702) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916691) (lf 1108004263508508728) (lf 14295916691) (lf 14295916691)) (lf 69826975031351)) (node (node (lf 110512261177481) (lf 10470015004) (lf 110512261177481) (lf 110512261177481)) (node (lf 130853629149326) (lf 891797948437413910) (lf 130853629149326) (lf 130853629149326)) (lf 778333) (lf 3359007)) (node (node (lf 149534722342920) (lf 13422805064) (lf 149534722342920) (lf 149534722342920)) (node (lf 4228309039) (lf 936856483759947784) (lf 4228309039) (lf 4228309039)) (lf 1990819) (lf 3195235)) (node (node (lf 1302683) (lf 7896017198347805163550) (lf 1302683) (lf 1302683)) (node (lf 128107668906181) (lf 972891878788366358) (lf 128107668906181) (lf 128107668906181)) (lf 1071986469458493610) (lf 1597552))) (node (node (node (lf 4630683653) (lf 7822131135164449013776) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 963870383869182006) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704738771093) (lf 1108004269548552280) (lf 134704738771093) (lf 134704738771093)) (lf 66528305946681)) (node (node (lf 24740152582149) (lf 98967321215016) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987297813) (lf 1704091) (lf 64324987297813) (lf 64324987297813)) (lf 1728667) (lf 3522861)) (node (node (lf 12013723795) (lf 917600) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 81373390077966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3309941)) (node (node (lf 10671546511) (lf 963857190132301854) (lf 10671546511) (lf 10671546511)) (node (lf 614411) (lf 108862791794726) (lf 614411) (lf 614411)) (lf 69826572574827) (lf 774708756708950046))) (node (node (node (lf 2617319431) (lf 783705508455759888) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 116556286525524) (lf 15772016811) (lf 15772016811)) (lf 103367511432038939215151126) (lf 115457101795695841518534718)) (node (node (lf 112710479093893) (lf 11543642156) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 118761215451224) (lf 65424767508519) (lf 65424767508519)) (lf 6510338135) (lf 3178821)) (node (node (lf 810733704834072708) (lf 783712105525526556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 127007083520135) (lf 114358739206158) (lf 127007083520135) (lf 127007083520135)) (lf 16040927463) (lf 13087408144)) (node (node (lf 29140078370853) (lf 819747497601056808) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 15838576696) (lf 130306155323589) (lf 130306155323589)) (lf 202317723713644) (lf 878300894926897196))) (node (node (node (lf 7305658333200028598407) (lf 79172891181072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 738675560435449868) (lf 95119165653132) (lf 95119165653132)) (lf 9076798002144061472918) (lf 3293449)) (node (node (lf 3154370575) (lf 12080382004) (lf 3154370575) (lf 3154370575)) (node (lf 66524279119913) (lf 91268592222216) (lf 66524279119913) (lf 66524279119913)) (lf 193520556818520) (lf 3342675)) (node (node (lf 118208171532435) (lf 85769423945756) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259970569) (lf 1098992668220751892) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121) (lf 13087506460)) (node (node (lf 8412526040113556504708) (lf 954857685445673004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1504262754990112838) (lf 16510484598) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 112434528969722038816768052) (lf 918844288233209928)))) (node (node (node (node (lf 1335435) (lf 112159850332176) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 95665028595758) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 8560181070686570725444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135805928259798)) (node (node (lf 900812294115631238) (lf 98966650126366) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3691421747) (lf 11007123492) (lf 3691421747) (lf 3691421747)) (lf 761883) (lf 3178789)) (node (node (lf 9731956873) (lf 13691125836) (lf 9731956873) (lf 9731956873)) (node (lf 8523341871) (lf 7969885227341442498568) (lf 8523341871) (lf 8523341871)) (lf 7852597349) (lf 3211625)) (node (node (lf 10478020865789331144716) (lf 819742000042917918) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119311039013001) (lf 7969741127546529169444) (lf 119311039013001) (lf 119311039013001)) (lf 62129722662957) (lf 1597566))) (node (node (node (lf 11074084997) (lf 6420223621556246741008) (lf 11074084997) (lf 11074084997)) (node (lf 127554691580068) (lf 100064014630966) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002018649834406036) (lf 9076897081329353392216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466033208)) (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593222676) (lf 15973179502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510321741) (lf 3506479)) (node (node (lf 46732801122323) (lf 1032304) (lf 46732801122323) (lf 46732801122323)) (node (lf 112713432342661) (lf 90169483231246) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3424633)) (node (node (lf 1302673) (lf 86869472575518) (lf 1302673) (lf 1302673)) (node (lf 1053954476615417994) (lf 130853024677926) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856897071) (lf 918841536971112478))) (node (node (node (lf 4764917767) (lf 810727106220032016) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964965) (lf 117656200872022) (lf 59926403964965) (lf 59926403964965)) (lf 122610110881943) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 100067235512366) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 1099009161364930670) (lf 65424633159703) (lf 65424633159703)) (lf 778327) (lf 3342661)) (node (node (lf 954862087519248516) (lf 819740902141902876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1035937878814244998) (lf 1044949472289554446) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577847527) (lf 878294295977984016)) (node (node (lf 99517413531813) (lf 963862687690440744) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629957) (lf 108864805060676) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395) (lf 918841537910636588))) (node (node (node (lf 9740061023700435124228) (lf 92369446043676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983254668) (lf 882790748511567884) (lf 129753983254668) (lf 129753983254668)) (lf 66526426882133) (lf 3522833)) (node (node (lf 96217938911371) (lf 112162400469046) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007677) (lf 7969741112153366380552) (lf 1007677) (lf 1007677)) (lf 1892581) (lf 3211609)) (node (node (lf 118209782210711) (lf 6420223629252828135454) (lf 118209782210711) (lf 118209782210711)) (node (lf 114912455614661) (lf 7305658333195195957270) (lf 114912455614661) (lf 114912455614661)) (lf 108807751456828358694338600) (lf 13087637548)) (node (node (lf 88859811084653856798556166) (lf 94565516967980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724066449) (lf 134154915053656) (lf 114912724066449) (lf 114912724066449)) (lf 16443547829) (lf 112163273293900))))))
set_option maxRecDepth 524288 in
private def p23226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14625c8c5d10ce51a8604186a1171f1d1433a4b8d8ba21c725c3c0830dc31b843a1867288cb005c2324b85849e0a4a5bdcbf50c522fda5b3c32b073201041a44b498a32179c25d473f872e161239cc5570b0d19ae335873e8e4b0c8c19b47218e861b8236dc1c503b51b2e032809a8d93155c2c240358562148c01a81dc8d4b14841b9857e8153093c0548102878f04c40ac40e7876612fc1e340e381c60034073468189920cf41f2465f83260c7407b81b482bf17f42fc851882b71914306864e8143056c007815e813f0284005809e8cbb002432f865c8c6316541df44fb89ea1954201c6930e110d8e2308402866b2fe45ea8631180905160a28bd30c5e30020a2c6390c5a2f72085c535046e162203ec52303b5001e1968724800b015402c8005170e001402a8007171101ee21b8490800f001402a805716fa001402a805700b201440038cad167e0e145c684fb1715001e0038569065a001402a805700b2014c0288b3b195a2e441b1838506fe0a445c28c97000a015403e8b8b088e05145b38053167601440878291020e02a400e800d021606e454a807b05cb0b94187407b85de11cc150841302b9001e2b481cf065a0014087805500ae01640298051167632b459f8363070a0dfc5c6844717162e140038107043202a4002805500fa01ec5c686db16ce2a5419a4007800a01540298b3b00f601f4146800709f718e45c140078a8a2a540e78c85000e1a040a283c3084a2dec5b38b8f17260124163853703ea080c18781331989001602b8059000a2edc002805900a613ec5a446618aba086a27dc051021e001402c8ab509f5196e054828d020513ee3528c5083531b24365865b0cc21ce4390861909f615fa002c057000a06a45dc4b698a62161a246c1b7030a119600e81048353001402b805303522d02201c3850925001e0038001091906a6002810f00ae01440db8b3f1902100c0828cc3003a0614234846d08ca12ec5dd8bbd178218b402881b7021e041400e8185088e001403e805700a6070c0d48b69028a2ed265cc2a9061d30ee15082ec982730ec6058c0d0c5a304a61dccb9186218c461d4cb98c7218bc61b4b4788c20d8a002c053000a2d2c0878c5100a600145a58ab7051a2d4c002805300a233321aec13103110016087805300a232e4546800506ba2d1a002c053197215a403d807d065a014465f836308da00145aa4cb9821e014c0288c5119721a9614686a516a70b8c1874403865a2d4a1eac32b039a013401243cb882612ea1aec37f065a32fc1ae84ff0a0e11a423283d509760f2c1df800d068d0f561ea8402976b0cb45da8aa316820dfc0db8105198632fc1ae800d09fe11a423283470692132425d4ccd821e1a945a54737849e09da332c6650e6d332e641871e999315040268346998f1c1c36e4caf836e060c00e8102828b109c00180010289320e3a286a098a306dc0844b5388c20e141ae4b3f870e2cde2ad8cbe8e4b11841c28360866b01545c680791706091c19a8049084210945c982c702ba1bfe099830e8db7109c19a8b82800b001c0028001070a0e1c5a68b4f0a42151c657862d017a15fc38f865f0d421b640ed8339167e10842138425166e2d4c0988049058e0572352c1b718a11a062a28521000a000436d857f017a1c940ed86698cd21a92056c19b01590cd600380010a42151431c8334891b148419ac57f19060ce20a2c48d066a1bfc3a280bb0d020512662c5e50559330e055810499830cb41ae4cbf865a0d7a656cb87065a32b265ec561197715a414a4cab865a32aa65ccc811519328e0f080248d2f328c34b4cb78b6a0a5a65ac3f9196719b434d46718ce21a5a628c105003a060a37acc510de932c62c785c8995f18b42a38c84995b2e1c5be8cab8ad20d7a654c1cf0439329e09b8182994b04c40c146f38de6328e3a58708994305440a58024993f093c14b4c9d899210f264dc32d06c53266196856906c5325e0e785690439325620984428db7151464246838e961bca0a3c1470db61cac3414c938e8a1b62648c56904351bf63a586fc991f1a34385466d8cda1bd2646c7470d6519c6338870909e9322e45881bd112d322636e87070d45321e26783ea8d8b16642ed4335800e000419a848d0db21d1437f468f8d8a1d043474c85800e000429083370afe320e36c87450e3d32060cb819b020931fe2ba8c0298fb15d40eb8ba898eb183c63a4c7b8e92175a63cc55f18e6188263bc24f052916362ac85848b17162c27f858c98eb15d46364c738a12143c2e44c7189fe14042e44c6f8abe1882636c5c118d217643a4c7490e961cb24ccc321133131ae0aa834308891cc6336873098d3191427285c10c9d319e0e881d3061d3196127827a98c716c43264c618aea176262fc66d0cfa0452346c7470d1931760ef82768d871d1c3614769865e0cc425d47678ed21d9c0124c5b881a115a62cc2a118af093c1874c558a7a0d222e8c7430d4d173e2e785070ba1314e0778c448213042400a810a989f313c32a4c518e661d42627c7510d7b1ccc35e46b98e961ae2626c1310049312e11985da989307941214c458c8a3112623c74b0d2d311627381930b820c8432a81b518871d4c34ec7130d391a4e3a587488cdf19bc349467b832202e40d281150d1a1d1c33d4c4189b213d227cc3b907c513de27c849709ed) (ReplayFast.packedGroup 6 0x80602e82d504010fb62a5822b03fd0f9e1f384ab07d9351e2b18ca89a8b0abc0504b4780be2d1a6a1c70909e5029613985930149350615082c89a7f159c10c4d3d84ae146269dc4390695029605282589a7324f424189309a6f31c439c4d358aae34ce29785869a6314c468c4d2d80ca0262684c539069533e60328c3899c7120c4114ce18bc63492100c5210c72080231ac14d0271147e28f86350afd14a62948338995f0104299834698d7156430c47198e322e8a5cdc4b507c9243e11c85888e9710e43954747877602b23a1c483121d15f6290857c8e7f33bc67d473398e21b2238dcc731a491c665d4822917351c4e16981868d4f018467c416d80be05b233dc2270d4d0cde18a867a86470c8c19b471180d632ba1ecc32b07b1021e16b80868e0f0cac671470580c234220e2c32519c101f60e2807c82b713840ad47038a661cfa380c4c918d5068e0c881a2836b064c0da41dd838a07720d2c1910349067e0c8819e834306440d0433b86460cea0d9c193036506c60c981b083fb071c0fe4351864a0d420ffc1c703fd194632286508caf191432b46538c8a194a327c6450c9d195632286548dab0dcc69646958daa1a5233fc6d50cfd1b4e38987108ccf1b4c33346798da619e2331c7070cc51b9e38386e68de31ccc37846ed8e661bb233ec7330cf919663a38658860f1d1c18346ef8e8e1bba367c74b0d9d00263a1800889fb1c6c27e46f78e3213f2252c70509491b3e38084a48cb31c0c25244118dee1042183c6cf060d002632c80088cc7198c00446678cce0022697c0651a2933ee0308cfa98330dbc60c435f865a0d7a606c1cd1819076e29381da8c630cbc318465f89ce197a01ac22f0069001e039800682171574085465b80da196a09cc199027109660e882588433073c10c4217839e085a1dfc32f077d06b60ca81ac83ef07340fb41f5839a07d20f8c1cd03e107ce0e681f2842b073c10a434b86560d2a156c1d30559107e198841e83df07340f741bb832e06ea1a3c32b068d0d161958344992f01d464b4cc986563322631c4cf18c50f661ec8346891b0c2417642018a96071c246820098ab0dcc62a4d2d806e3152695c561197d341629c8d048d5f1b4c3574337806602f419b4d298132349e00681069a4b157c30f4d218abe34825c6c58f0a3112365c6857e85f3019408f848c8353152416c862f08aa06a417c4d238e161be63a386f898ab0c8c2908c54968f0c945a34d2199d6187a19cc3230671347e0e382009a3b04440414cff834e055a64cc02b01092d1e22583508e8b0cb42b48b468aa701d464c436180e60d82043c22700ae154c315808689f7136c27d4727890a24aa355c7450e4d17de294842b0bed04be02c812f05be11543558cfa99ef00f404e4c918a6632420c2c1b70309324621a8cf68d9b1d2c36683068e77156c67f46198bc6187a2efc1cf1921021e04385df0c321cec3574d1b886e1252330c1cf0cc1111601e80988883110425484449a230184688434986560d2268cc5590b0d345e25a84b108dd345601d81250131344e01d812501351a163a186849a0b0cac0238d049a2315446778087838e021a687c5330b0d0d862ad832d07160d82686c1b70209342e285850d0049342619282df19c233ec677ccef0dcd341e0db8b7a9a0b0f841a34cff8a6633fa681c1a70086037a680c1b90209306602c85508e771b4c39d47178e8a1c5c27e46dd8a5e199610f85868437073c10d40898cca1b72043c553183100060438001011133fe1c0858499ef0cac67b4b8f84ae0c3a36ccb8f0db133f60178ce699ef012c67b4cfb838e15541004cf7872e0d22353c1c705aa080467b86a699f30c940e3855504020d4416984470c4933de3a18673010d33d60d38043078d1546192855108920d42679c43502b133c664986e299df1c1c3564ced89620f8a675c50f0b9533a622f845b0975339e1918529084a0ce223bc8770b8221ea23ac475095e11da655c07519553396209847299c7178c29e851898ab109c19c472b86563152372c043034e3312344c2df0e5505b6192835102da1a243724ce18aa211541a84677810a189e3838676823700ec08d8626806b071401a472b838e1caa1b0c46106c1337e007800b0305337600581848e57152c02e820086b70cb41ad46ab82e21aac344c72b0d110d7e037835e99b707940aa82d0992301d4648418b872614cc2c241878316005c0c3497f81de03c44bf4cd98262055a35ac7330d691ade36a86b6989f15242bf4c3184960a22606c54103ed18de05180dc8c6718cc6068637186130e60988184981b18cc60646378c6e30e261ac0f1182317145b04967851219146274755817a259a359c7550d65076e0e2803104c6076a319c633186a18d460546338c7218cc6084cd78bc631ba66ac13102b9334e0a982cc99a3028c081462781460382311c6230a12189a667cbf117e6174c5f747558e8e1d3210ec1cf0ace087213ec10704a2028c13e46d18eaa0c1c36a86d08e831d3c363c7410d8d185630a860d1215333613c827f04a2037a662c0a301bd32b60cd819501bd321620a85ec96f7028c082433596f62fba0a2c145066930fe0e882510049306616b8200982f006428c4c05980a18d43198c16980b306431c8c3e97eb0c940308350976f0a841874bb5809605625c9c1cf0ac6)) (q (ReplayFast.packedGroup 6 0x4bc55b8abb153e076c351862714da0e441b08527156a0dc41e14527800e0d7c48c436195762a7c0ed8c830e3e1a7c2e882630a4e29b42a1836106e22ad469585690aca2afc5518241158a174c02b8d1f1392183c2bd4361953e0f0c536412f809a2a7c55e8a7b03b61a8c313869f0ba2012c548804114da009c0cb8ab706c2062c55a855d0ab22a8c5628cfb025e0b4c66f8a9486c30d846b28919952a2a340888e368e8b01045368ab912320d941b783790e8924660208a6d009a2a7c01383c30a4b08b455743c39932076a040ca7b157a141425c84ad096e0ccc29283c307d635bc1318a9f00922a440408ab9087a109c48c4081807e29b4013808106ca0ddc1b58745966e2aea040c7250dbe19e40ca888b0172020402c805700aa2ad45518745152935be25684b906660fac53d8abd061a09ec6b74b37966e2ad2695c3851a5538de02a807e9c6b06540cb8e318252070a36cc6d9010538be0cd819705220432716c10f02090bf626e82fc8243066c0cb81209adf0f0c46747dd8aba08623dbc10d15191416186827b09720664256819b032e2af453d8e2d153e098c3ee83e907d60cac01281cf0a1a1edc5518505043e38bc0ed8ab50d3e155403085d103fe0a0408680f7151914160e78aa30a1a14143e482251ade2aea3eeca9f04c606640cd87dd07862adc559832b004a073c2828aa3068e0e541c98a6d0482088c3e44e2d94f62af4186827b097206640ca84ad033607341ea8e31004a0fac559821f065a0f0c2928033156a1f7c3d580b90ed638d43fb8725012e1b7c53686791c5938d61b4836b157608ec5364e318332066c7184e338336065c0868c810502043c5c84e3183e6073428180248fbb06640cd87dd0fbe0092717ccbf07060e0412041218242040a716c059010538ae06081a49b1f12fc06081a51b1e385a714c5390a6e10ea713c595097538960e881cf0525388e0bb817d0049388626d86450322130432c4e1f88ea11e420984949c3b104c247843c9c370b1c6fb4e1984aa0a5a70bc4bf079138562fd85ff0a31384e26d8d931c23100c2794967849603c44b34e0f8a1213fc3024c9b875e0e9c2ad8c9a92cf0c7c2e389669c1b13046fd4d938636364a705c4c11bf6382664784f29c0f1364702c4c11bf6380e64784f49c0306d434b84f68e2b13dc08a867f8cfe1c523a5c1ad0e960f9a6ffc0d7035937f625a84b108e50bf60da826d8d2e13ca134c26d05fa09a26fdc31501720692611c40707cd2c966118b2506d630aa6fcc203053137de29f81f69beb10343674df384060bc26f8c48d0529115e30684569bdf05ac5ca4ded8ace085a6f5c41b027137a603682149bcf0c8427486549bcb2f5c3238bda9bc70c440eb82f7057d378629d81f29bbf04cc0ae4ceb8a1233aa6eec6450c1e0a7c3688652996f03a465b46bf85121a7435f4ddb8b8619426ecc29f05e60aea6ebc6b9051113be25e848709dd37560f88dd38a7e14ec3264d9389b6364a6e1c487085911fe125826a87930ecc1e44457881a11fc22b4c7b8b82139463d4dc18b3219326d4c20f05d51cbe2708dc0894713946e140cd98f6175c2518da90e5d030e06680c29ba3139c1908dc29b9f15742c24dcd8b861952061c0c30049372e0ef823c9b9312c41f44dc78aea2f526e2c20905d50f161d983c485c307e417046fb8d26195234ac6950df5370e2e086549b8318343294dbf84ee36f629d81f49b7715d42ed4db983be36d46dbc64704f136d60ef82ca9b67104c23847418e820b826d8c2f517a936be1d983fa9b5b01b40124dab8b8631ee63d86549b531bbc1e44da799660fea6d2c6bd0509368e24184f69b430c843298d9f988606d26cec5c70ca9366e32a86f507f5366618482789b2f097c1834d958c2e194a6c9c60f0ca5364607e82969b1f1bc43484d8d877e12ea0f7c04903dd2dfe0b0860705dd2bee101829295d714d40f84ae98cfa1a6a02ecb7f00ba018402f8ae880bb2dfc57d805d15d52dfe02a805700b22dfa370c05706de155404286e106a1362e29a8d89807e07ca626c06b1899361e2aa81fe9af32edc302418580d6061264cc6a30c4e31566bc80848a5314c439c44c380de34aa252c02b19321b6462a43b7885614a20e3cc9300ae071c01785210cba0ce439283b709860fec33684a49b0b152c31c86a49aef01140f945418a8235da6c1c30f1b0317941564d7f809214fc16381f49afb1504026834a8c63029c3184d7b8a1e14043024d1d8052014c68e4d79800a00026bbc04d0691341e08e8d0687b30dfc1ec4d758a4235d2686c06b1a191d2e025874a87b3011c1ec4d7586721c94261840d07921bc42524d0d824634326a7c2371a9d14ae159852a9ae714c42c2407380e62cda6b8c52d0e4935962ad8d649ad3153c01481111ad114ae29581dc9adf0e4c2c44d6d8772165a6b5c2a105dd35462138d509ad30a0c5c8c083172207fa6b3c39d0b1535961c3835e9ac715a410c4d618dc20202693cd270135357e01b82b103b9357602e82d51a3d332e29f81f4989f00e41b481dd1996313a6adc4ff03e50276033809c9ab300e42968d5905621b7c33481dc9ab3109c19c4d578076026a6aac03f0135354e01f827e9aa314b436d8c890671353e2ae8535043608640fa8c5903e535362a081f49a9715040f94d49807e07ba255c03f0131) (q (ReplayFast.packedGroup 6 0x11413c46a580860372350c1990336073c03a80248cf314b401c86a10db519a611980008aff13a40da456995760dc455a454780ea358a2a2c199032a33ca29bc589102514ae29786c88a4f048c084444b88961b82291c52301e2263a291c0ed11cd144e6448724884300a40178a7e87ab06540cb81c286bf00b40148a76868b012470d418b80b22e1c60c41218aae1722086c30d0336065c0868cbb06bd01fe33a807e8103157c658404f809e158c2af8aaa809f2b842b38aa8806b32c456440338c8e32c456f40318b1e2e4a003c08114f6048455d8007155e18e40188a6d005208cc1bc8c550cea189c6498c830e4600cc195832d15662ad42a486a4806718e401a8ab30a42339c6c286a500662b0455185430a8a2b1429b85e3039e2e3455f40358332066c1ea8035153e009429181cf0afe152c551403182422aec0038aaf0c7229ec040830d009e0d140e681cf04ee2a7c551823f0062148c117854b08421f342bf87c90e3e1c740608c9303161c9455a838315650d160908abb000e2abc040804f068a11ec0cc81950336065c012832b065a144c71883a48a27048455d8007155e02040278345156e109e094809a868b010401f803d15662a7c548822f1ab1013e1b9804f068910860ca81cd0f46089454f434586ca0dcc19dcab3156e063629c833a809f010455940338a8e18b42bf400782422aec003857b0a49001e0908abb00660c8c0278027157229ec040830d000e0d942828a6d06ee0dc45598ab7156a01341eb8277153e0d140c681dd0d46189c29380558a0e16ca003c50502422aec01980271572020453680070842015455744218b12020a191c5210a462acc0268a9e80ab189c3918ab700aa15142a48abf1a562ad202ac51f078500d6026804b153e00d4548400780b2015c02a8ab515462a542b48007156d013e01980271572048455d8a7b01020c3428d84ff0a7214ec29b8ab304ee2a7c56084270a2629b402783770646108419c86df0cd214ac5574589832a065c08781c286472aec5368377153e065412383230d4635140ee4323832a189c6638725156e0c8c041805900aa2ad40038a9486470c8c05d89468a272b0454f8ab3032a12b418584b7007a2a4422182cf08560adc4e7895913d2024405c885a884f2a7c5598ac1095a0c2c25b823114da00f45488443059e10ac15b88f28067066c0cc8ab9084e00941968ab5156e048455d808106c22acc1b48e3514da01642908a7b0066144c21083390dbe19e42bd819b032e34740418e2d1519144e55c8ab702422aec04083611566066c0cc8427004a38d45368a7b0c8e2b04289857b84662aba289c32d156a0da471a8a6d00661124548857b076d11260cc819502b1109e0408ab706c22acc0908abb14f60c340e68277084e0ddc71a8a6c884f2aec0e68a9f039e2a8c11281951c6a09043e687c90f4602e4060875d07fe1f3a1b0c53907220cee1eb8346831b10d42198a91056e2b02090cab714f6066c0cc8121031a00941958ab300660cb455a8511025e0204297830d03b62ae41b3833b04ee2a7c2d9852d07821c9436f8679084e29b41b08aae884f06640ca819b07421ea43ed80b902521d9a1b0c059045a021219dc32d156a0cac5598ab906ce00cc28a8585074229b402c8587043e08dc5578aa3067634443398ac50ba21c84353433b844e02120c6c121025e02040c68ab903b6063455c830d039a09dc2898121010214bc25c84ad06760f942d9433b839a2a7c1858c91072e2a441a4843315820b3c15b8782831b29ec0e68a9f00620c3413b8513024204bc040852f031a16cc1e08ab706ca073454f8393070e2acc55a852d03161b5c392418d8a5e16120c5c1cf154601842aa81cd153e06640cb85d10e422d1c1a88a95088e06341698aaf044233ea097c1990336342a090c08114f60c34013812f1566048410f833b14da0d8455c83751a66155c2ae855b0ab22a8c14a8ab5158a015c0c58d6118310d8619d8a6d0242020455b821f0a5e0e742c48aaf0aba089c551433b8242087c097808106762ae41d1858a86772acc01e8a91095a12dc23d8427087a2adc23d852f096612dc1d085890ab6156455a8ac508de0d9c2248a40824304bc5598027010214bc1868361157204842c7874514da00fc01e8277153e2a442d9852d084e0f0419d86df0cd2357c55747458242155c040852f0022004c2c7851906c22ae40978ab3004e29ec1ba8ab7167e2ad462a855180b20dd433a867319261c8467e85511582178c562457b8dbe19e462a4121825e2acc1b08ab9024229b41ba8027010229ec62a8675192633f41e1c647158104861b08ab9025e2acc040852f14f60c3425684b7007e00f413b8a91087a109c55b83a1024215744874121957e0c340ca8aa3052a04845468283139a27944a88091017221421b0c12f156629ec18683610aae15742ad8abf15460a5455a83c30a4b29b4282ce35156d0f0e030819b032e0dac6b487b686c3020455b81db8a5e0e742c2412f810214bc0268041153e29b4292812f072e1614186819b032e155c2ae855b157e0a5455a83f50f6d062e0cd8197021e04440818a8c825f01045368027157204bc2ae855b0ab22a8c55a8ac508921b82097c18b156d02062828081156601340208a9f14da1494186827b0a0a2af453d808115661d140268041004e) (ReplayFast.packedGroup 6 0x14ec0fa851f82a206b2282c3210ca512de10182ea896713846ca44a5898a37ea225c4e9188e1a4c0d982d90ca50cee263833a8843135c26084f28803137432284f509f61c242da8c47193e03a40da43f3863626621f6c4f307bf100c32943d988fa316a1e1c30906ff077c13c4361852a0a5c0518dac86bf3664165435d80da087219dc0bb03490ce6022827503ed0c8e1e883df0975090608e86e483b7139c65a81b0838f04cc6c0418f809634ea0c6c5670435062e032835c82cb2d1c6778d5c806706640cd8032821b163c2b085c8800314140008a6c80af00e429686da809f08dc38f40298036305a000cab7157a013c0148ab5021a0164000852f0a4a06540cd8165156606341ce8057157200bc55a8059096612dc00385890106062c3398551158a174439085590d4e161c551820900e211c4312418d957a00040278165156600bc0148ab5021a0164292830d032e10041e08589010619d4649852b1ae22afc54f83f502162a3414a852682cb0e4c0c6410d86ca0dac19d404f80022af40058007008e2acc027836b06ea2ad455b8ab90ab6076a027c04f156a00a60008abd00522ada027c00b000e010c5488045153e011c55980270a4a0164557804f0cee1a8a03ec11d16f5013e2968d5e806b20640a1880e8053156c29783870b09000655e802900020d9468287668003000455d4033839a01140124001805201e455e8195033600cc1968001004e00bc01686a1006a013c072807d04ea2e92000c0290066000455e8ab3156e01f629c83d8800300a42928abd032a066c000800b00a22adc02bc3dd0e3a0394087825b04ea01f2000c001006604342928abd061a2a8c02b854b0e8a38cc149410d800200cc196802900f21494186829515462adc55f805702ca010c0228a910482129455c8385021a1d744e54165957a0f742928199032a066c38e802501ca043c0e6825b00fb19e454f400180660cb401486a1008a000403e810f00ea01e41868c81052e091c2a3407d865a1a84022804300ea38bc5488ab7021e149455e819507ba34ac071825b00fa014c2528ab880fb2a2c6a88a8e800300a4019832d0d42010c5488525006600a429080010cea324c64183390daa0cb435080450a42065454f8ab7157207741c281431111013e55082450e3d00ce0148525157a06540cd8ab500b2059401980830cea324c641807d009e0394023804315662a441db83c280fb149455e825b04ea01f454f4033832a066c019416580b22af40ca819b021e0594013802f006a037a0b2c10f157a059438e8ab682cb043c2a48a69015e14940c78195008e01141918ab3153e0594071825b00fa1a7c3518721198e0d4439283b309be35d20b2cabd009f0f7455b403587ba0f845654033804e00bc0168ab3153e0f8413a80e48053001c019806d154600cc014835f0ad22aec29b854b000e01ac028800b0b12149455e80830ce6189c2e8872307da00d455a8a9508962adc2e28ab906c215f45594035800e01442a5858900d62a7433d8ac880530d7c2b48033157a163c003806b00da0d7c02885890a4a0fcc01a8a81154a2a5c01480830ce617441f6868905021b8456940358a4a1624003805106be00cc036806b157a163c1bf83f30016013c01a86e101f60f52027c0e90a4a065c01480830cea19cc2e88721009e2a4c1f682810a4d013e2a4835109be0c9455e858f0b6a14940c781c5168e114402783ed19f60a040b286e114d62b6c0e383611599013e2da8abd009e32c21f9cad1150e2a9c54d80290aaa1c140418add0ce61b7c370437f957a163c003803300d601b41af852506fe0fcc2108ad1154e2a6c38286e115b910861af803306fe001c035805100161624292851f0d5a189c3738083084200a40158a8114ea29cc2a28549168e2a1228fc52506be00cc1bf83f3157a163c003806b00da1b8428f8aa5152e1a24569451f800e00cc035806d00a2162429280350052020c3398721152a071456243f3800e01b402882810a3e2b4455283f307d9147e00380510b12147c5438aa7005215545c8451f800e01441f983ed15450fce00380510b121ab4313853701050dfe56c8371159d00d65438a7514f22a241b8870480670d7c55a835f000e014400585890a4a2aec1b8837f00e20fcc01480830ce6189c3908723151a001c0388abd07ea00cc54e858f0ac61722019c051038a07e40278549157a00d40278525157a147c01943f38a920dc455e818f14ce29c453a854f0cea19cc649872106a22d1c1f783f3150a2a0c1b084211aea29fa2a7c66914f90dfe1bf8537805229ea1bfc3710a92001c02885890a4a020c339872106a2111c2e8807900ee065c551871319f50d7e00380790a4a01d403786dd048214dc00380750dba01bc18682930016149455e874506fe0d7c551437f86fe06321afcabf06be001c02885890a9e1ab431380830ecf2aec1bb8ab28a9f153c0ff875d85062a3236ec00700de0c3403a829300a2149455e8ab70e8a1b7455f8ab315462a3455d8a7b06ee35a236ec37f0db91d162c785610b991b761eb8cc88a6f04ac29b4525957a1b74292857b8af62aea36ec6dd0aba14145368aa3044e2aba38fc0450e3d17de5518a9f044629b2044c0890bed1c7e29d827503e51c761ee8cac8dc3157c2e646df850217440ff46d7861a06540cd80df01c6)))) (q (q (ReplayFast.packedGroup 6 0x26ee4bd80b91405200e57c8aed045e2c023f4c4a708791d160788114819b0c7c2e180cc8c7b173c2b544298c7a10a432046a389ca366a324c06300ce0a4a317c309058609e21afcac111d109060888b0283f7043c0fd81df06be093c6dc8c5d04f20a942d685b10c8e0b441208d03052e0a4c010803086bf07ec0ef835f054236d41648db90c0217ec2ff86490c8e0c340e8825304fe33d457082ef04161464401861f0fd2201c3b4831f09d61d143e1435f83f6043c0ef83d518ce0d7c2d685a70b62191c6da895905a20a9462e80431a060054010862e86bf043c0fd83d518ce077c1e1827906be09fc1648a750c0217ec2ff86a30086056401180170c5f14644dc8a67043a15744dd8a0d147e28ec51e85c317b2301c3178c02937724dc474893b1272183c2e18c06937308fc11e8581013516ee18b85ba83f7043c0fd83d518b223040fd824f021e2adc0e982a5137626e40de89e90522158c10d801b00e22b8c0dd8031094e2af413c49e994d6093c64f87a90a162aea4dcc1fb137627a455b82a5049e043c0e184d31372158c10d801b157a09e42d68030957b0a940f582c3006219324ddcab703a629ac1278c77052626ec5328abb928e07a413b827901b209045454a658a1614442e449b99372327c0748abb14ca2af42be860f167529965668a6495772aec59d82f5159b311453049e9849e15744f487a89377093c63b89bb13d226e45508a65157b371c53149e98e7234d44f449bb95762a844dd82f5133d2aee53282f5147d2ade1278589061d2a46009802302b107ee0fd88c092ff111401e801702b1085e55b890483f7085c0cb81fb054229d4474897f159a299c49c893b126e170c63f4a678ac6172a4bfc1fb11d20a8408782ed15c206dc0bf8a9115b634844bf8bb305062f624bfcd2115ba24ec49b85c3177d07ee4748905156e07ec0788a66842f043c0e18195042e0a8418788e915762b4432d8acd12fd2aee08781c3032a0a841878ae115222abc0788ada842f2aec55b88e9157a2ecc38e8216959b15745664b558aba161a5a6c01504292a16274832105420bb4570860702c22a120d0c0bb03410636033818c968f16d46f34a83864213a45418de694db1a6c33e80ef022d15ee2bd8a6c937326e44cf89bb0aea36c25a0c93b1156314c49b4b3b933e28ec3c18c44966f0da458e4ae3801600540f5827904ee16bc06f4aa186422a82570c2a105d509c6138830e95bf00ec04c497f81e2275a10bc1f9042e37b410a8de90aba01c4474897f01e22b82566cacd0b0d275e5718adf168925fe4eb897f1676299c16c8b5495a3019c5684ae195c6299c56fc233169d2b76690822715c60a0c5874adb96822b8c1138b4495a702a4668827a95a3111468a809903d20b2418482768d5b13343564acd83d614c41654acb8ace01b410c4ac98ae6176255dcabb14192b0649b88ab0e8a24ea55fc41f09752af60fd8aba89c7138c19084b302d62a0a55dca3b133e28fc55cc31d0e892ade17a89389523019404c81e915212ad60318d28956700ec13b4aaf80d602a2550c24f052631dc07485b5154215fa555c2970526158c554c06704352a9e5978b0b02222d32552c06704392a8e0338d468e8b170c3a28aa19886379a54fc17b1b892a762028bd0953713843134a9781aa09da373c4cd0dcd2a5600582149527094c13c4a91807a0b22547c6070a092a3610882ea895b12b46e080008ca3194431785d88b77183c6ed428983ca0b22126c24d0b760a22545c64705a12a262728d9c950f177c23a4a858a0a2a0e62181b2950314145bf81b294ff12a425a83ea94fb07541684a7b83a623ca53ccde7196e15fa53bc4a71b9129d6129830e8e8b13a43a247cd81b61f32539cc5f0d3529c618e81b494d706641518c56928f04044a34a69829e37fa533cb451bd22eca36fc0ed063a1b7a520c6b50d211a8e13786a293d307ac13c49e58292053c01249cf8bde18fa4e6c309058209da4e4c249061d2666184830d0f45090e102808f0485259e497816b1155256618482ca928f03fc0124919854a17b2044c089006d201616582cd009207ca401c803100a1462487c3eb07220fa2479c2a30049216e62b8c67054a146235fc65f063a1afa3e7cdd70d151f3626881ac8f93095401247b7840a040414c47a9852a1d7414b429b84aa0a6a3d1cc671a7a0c3a3c1c0ef133d1d9e02286368ebb01b410d474b854a0c3a3a2c0ed03690b3e15282ce8e8713340d64725861e319c12985188e470944083427d84fa1c8c03783ac8e47018c13e4721808e0d2a38ec06704291c4e07784e703691b9e0a981ac8dcb02f41e446e184a635b236fc4e303691b7606d827a8dab05ac27181b28d5b054c06d81ac8d4f079c28c46a3834e0b22350c1df048d1a2612782788cf713443a54679863e36aa27dc64509f51486266852082cb15540b24677862a363a334c4bd1b8518b62968c4e8c4f0c7c6e643d989ae0f62312c4e512cd00ae0158e368afb13a46d0456989161d0a208c3290821154618a85248a0b13a428244b3863612ca1dbc0391ae107160308d86806f00dc1db405f80be07122a7cc050c5218bc3168c14867314ec19c41c7858a071a0c7c53d031d152e0268d4a8a9308ec6c54545873632ba29bc04d181914ae6e884031881149e25f84f48a4b131c71545218e3e) (q (ReplayFast.packedGroup 6 0xbcc3a085048e6b311c349895c8d0b003c66244e18d26128a0b9c1e30c0905be270873480071a140b9800302dd301e63582448c53050c3144b9383c2036413f46518d161a4434987310ca12a4601d80de8e9f0a9c17741c58ba20712170c60f05c11b1e11f8a9104890b8618d82f3053e064c27485050afa37743a780e904921b1c170829282430914090829896ff16d414a4b478bc6188227ec5f10be613f2145c5ef05152d162e283fa9683002c0834b338d26189a520c0e914cd149623f8a410a492b6e2f18e0f0c412b361018acd0d3a1d4c2828de70c0e16d46f84acd864213a42bf81b301d20584558cafb061212da556c417082a0ab2548c03f1bed2a360fc82849513080c2468df3036e2bea542c13d0282199a53cc20f05250b8e171829294070a9c18742bb988e1a4c402830912b90a2e0ea82ba850f0a2c180828693e714d413f49c9863e2a224ddc55d0eb925e618984c50286068a4aec32114f11b5618c86d4900f0c6c25147c3826e0ab23c1c68d03451a3e0268d4c8c531a3c15e452d84f609e40228cca85370cc4195843a8483011402182c883f71704272860d0d26193a0eecb2904822d120cfc52d03b902e60cf810f07aa319c0fd80b905420c3c12a829b09a606f431484b704060d7c17687830f8606b40a4802516fe060438d47c3833e080c3c182a105da0d7c08783d5061e09545c78c67034e0b3470a87c30abe005c5bd82988f870a840128e150abe2dfa314c0b9054207ec0cf829b021e0f541878255171e319c28986288f071f0c54288068c5307ec15084d30c521d5635a864c8c53134c0d68149029e0a840cf8793004a38541078b7f0abe0bb2252c3c70f9d0a6e150810f038605ec1ea8b8f18ce18a435284a5096e080c0db817f02ea0a6c17646a580263854337c2cd00920b2a314c2a104222b8417681b70abe0a62252c10f05420c3c12a84a50f9e18a435a864d099e19ba314c2a10c0217ec2ff8a91078e2a343d144a58d4a255205cc0b9037a2d02144c1210489085e102808f047902e610b810f07aa067c0fd81c3094a02e418482a5054618a432582890f0619be3aa866e8f07319c2d585a512ba06e43c1876903ca1464168820712ef00f411e495d85260a5c3e4ca6517251e0e0dc8769128d19be087840516590a2607189f30b560a22314c10f0c9a133c0718755126e235459985a1123902e625281fb11aa224405c89c8894b18040fd893711aa2244482893b124e0c6c25282618cde128a10bc19f03f6085c13084d311aa1e0c5ed864d0b321ad418482a50f922ca405e891d0b5624e43148c6f168d18a614a87a916aa159c5ea862917b91f260d3871f05a11e0e0fd821704c206f446a84d3033e043c32387c90a260c2449c8b3b0b6a335c3c18bdd0c1e24ea3e4c1ad068a267a289c1a712a9098610b81fb033e043c1308acd0a262ca2130c1fb042e2ab4558819f0bde37944ae829d05862e8c3e4893b04c2097c482893706361b44251495d821e235444880b9165225e402189548a2726ec28987c9017225744bb8c7512950a262cc800115b60a244ff86370e9600c414949ff8042004c06e49ef89d20c840d949c78c02132c326444b8642112a2bfc3210afd1f264ff8a0313de271c63a8a008a2f1f3c01f82c8891324e449384891221143666f86ca85370a6c28b850d0c3d0a6e14d861f0a2a1f243a5429b8a16157c14d8024980b09540648746980716d45ebc0e905312efe247841317230cf464e417b82f636a25c6c0ef0af92e1e0e881cf05292dfe1078da900d60a625a3c21717b62f5c5ee8d350c522f5210bc2171181267e5eb8ba304c62ca23c1ca3f133e1e0c6f3832109d2367a59dc297052a01b45bd4b0184622c0a3e7c2c90f9e07ca57cc5b50c9d1cd630b86568d6f1adc39a4aed851a0baa56dc9f315b52b8e209848f15bb132419e843a95a303bc539871285bb1a4c5a386450632064c62386930afe0b740748ad10d992b6e31b8289052d2b461248296959b27cc4bc4ac194760a6255bc17b02ea0092540c94f00e20a4a389c3190e250b7618d84e90a0a0b740d949f38086011416842898612095406e80430511253e4a7829692f318dc06e801504aa38644a7c2930ac6086a289ca01017225e20eec51303b90f2e26483ca8eab1d544a780bb13e529f656f803b002a0372534cb0916960444596475581721d52531c4d114d1293e2228adf035928f63468dfa943f160411f4a0d8826110c21f848f1a09264620d84ba86bf053c144419f833e0d7c510899118a6287a4dec60119a5067e0de819e92ab1f3c6bb82c8900b13a41908c470d262a023e7c2c90a7e0b3235fc24b0d7d1a9e0a98cd305a20a94353435f937a0d7a35ac2cb0a762012358c23f048e019c654419f833e25540fd86b1129d067e0c887cf11d22adc18a80b90496067c506829d054228f43668645093a298c6fd86910d6a11fc2cc85a10c9a133c52749c9939228324bdca4104d51ac6312897a833f0c5434586b1033e29f41324a0d862a0b2c16681d5027628340cf4a7d827629f255ec06301312aee27581ba8f9f224430081fb11d203c446a824b124e24ec49b84a5063e170c3e74ab783f62352533c4eb02fe06ea51ec317063e28fa35fc5c50d7d28ee2b386208cdf19bc3a94a0d948209924f4c22f177926f618e831f1379) (ReplayFast.packedGroup 6 0xcbc19580d09b9304740034dc78aa21e226e2c5110a06133c2d94dc389b213c26d6c32f065636b26cdcd9b09ed2bd657a870a9b830c8437d4525862a1492615c4f709ea121c26e87c493ff136c26e87c6925730dc6148bc90e0a2e5a33bc5a10ced1fbe197832b13fe133c1f240d189a203423d6c4c1097a1eb23e9c32d06561f4c59283690faf0dc458b47d3865a0cac60d837718550d9e1b283668fa324ac38547a78fde1f5c2a887a68f9716d41fd47b5837a1d6a3afc50b0a06006c00980990b0e08a43e987cb0f6a1d7c55c87d08d2b25e434a842c86cf12541b340d181a20f926dcc45d05dd3536197832b0b62034c6434d3b899610f2680c19509a61da260fc2a10599307607481b097970c7c37d4b37988e06c2593c23b03e92c6e5e583f516852c160938006948b29145f443738252101a1b3c36706e60cac5f04367960a0d9c1b98d4c960b2c141958b1b166d2c8600d80211a010dce1b9812900260d9400d809b06e52c6e5fc836917c50dce195832d06e60dd4582c36506f3142c281858486eb30741b7837906ea307a1b6c36706da2c6a1b9c32b065a0d94285850306e634ec2c28b2686e7140c2858365065a2c141b383730b0a2c82582c32b160936d61b98b2086d70dac614492589ba0c644924d4d865a2f9a59bc32d17d10dde1bb8b368847108c3674cf781de15fa14dc4c905352e2e243878a970f04941d44a618f32120c3c64a45980211545c54a438b1e164c14b405589fe01524c4c06719ed051e2158037056a051a3f4c4130fd236ca2bccb871a9915de2bb89870ae626222bbc5770af226fa4f0cbef045e2f424ecc9d913c629842bb8a4493b3290c4f0857313b1290e2ba8579148528460e084048e7f01bc08345558e7e1552507c55b0489282e5078a0b0c1a2842044c2b501112e6e5cd844285c70c241714db18b8613ea35fc0f70d7d2fd611a8ade884f019421345558aaa2fd26d6c4c907d536ae26e84f5080614126d4c31b07bf136c1ef4da1899210ea6cfc8c31132204c62988c69b3b17046208d9b8bae1cc43874d958982203a6c7c40309ed35b62d28d6c9b1716ac2fe864c8e5f0c843974d8981ee369a368c64504961b443134d8789ae120c2794c158626068a5f2c06d0fb92f7e18f83ec970f2f941bb837117bd068626381a085570aac60a430d861a00042cc827a805b00b45d24401864210021b0cb8706c130360cc8c0c9b0b0c7c3dd46fb89b61bec2794d779b2622c2393c48b0e4d0a0e1418bba9aeb0c540d24d7189b613744c54d6f9b2626726b4c4db09ba135c4db4d6397c22c241b58be69ac314f41a54d5f80e230e2538c0ed14e1356638584f49aa3005400580dc924b249427a4beb9282122c48b472187c21c825f2cbe506d62faa58fcbf9161608cc5e94b19983a2c6458f8b269a9b2c345828369160d33ce679875287bf0f7c27a46fb8df61c226a5c01d001e038209ac13502b134f60e68d3c9a8f134c3264d459afa0ea2695c06d1a5534fe18482a10f512ec664b8244903b2ec440e4635882e18d2617c4c1066d309e0ac82d0983b3074613836b185d34f60e882789a77307458c8b1f86d22c7a60ec37106ee307269acbd3161608b45d34d338b320002695cde91a7e35aa436c4bf097a21b2694cb09044e2ee2690c5310a6a0b2a68ec4bd1c25259626084bf097a25924a4c4c1097a252268ac4bf1c25344670a864c87db136c1f64d0b899e0f8a55fc2a3054a2afa671ca7b059a0b2c0e689e4978b13441f14af1839a2bc25dec4dd0ce206c25d8c48b10512e8606780248c6b0a8c31a4b9d8a763622136c4dd04da06c2301c6030595040e006800b02052c4e671882895eb1a340d24af1839e08f2495c68d0aa11c8629c8720924b1a5c0d9480389ba09b40d94231890e2232115c92b0906121c492422995ea08a411582250462200a114caf5046608a4401422b95e208ac5ce4af595ea2c4c110822d10052c4e5e2822316252bd65d88ba1044e2bd2581c8bb09162312495c93308fa24aa57bcb0317662ef41198af69607342c58682291605342e115822717a933f6035806d15c133ee0ca88f398ce23cc1874cf38da613d2141c28317f932ee4578487114d320e5fd8b2f04c62e9a640c4871179257627a8697036915a646c848311a512062b489330902245235dc693188e093c4ae46b38a2a140c302447f88fe1acc3134525818216842924657832e32ec0dd46298bea18a2142c5c309d2064c14f831b0c8a3204125874d0d321aec32b8c8305090af62f782bc92cf259c4824cef8a7607da5b2cb6519de2d5a65dccbb061d33be16b8b42967b0b5459e4a9783c22a5a65dc2e719752d060068b4099cf0034005810499a7007400b810296931da45a44cc7855a0c3a65dc137196f17a41564c7f89ca03c463f451f899a035428f4cb586260b82659c1ad1afe09da0b7c31b02dd32be6598dae993b13ac6724c99888a00f400b815c99230f842204c89809209da641c2df036528fe18c8321147d32061258311060d31fe2e38dae98eb13fc29d86b0857b04ec15e4c5583c23152314c3130c5225e22dfc5bf0ade176262fc4bb015702ac1df4c5b803a005c08347298d5e1ca262ac0d904ed17ae2f5841b0559313e2d8852d18c50ae609d82b898330aa41764c17840631da60ac41d0bd93036155830e8e83))) (q (ReplayFast.packedGroup 6 0x4c626475b8026338a392c0130e491d660098d108eaf004c53d4719802623ca36cc01319f51b4600989e48d67004c55b46a780261a9a332c013128d189e009885a8a93004c3d14519802626621b0c01306c100ce00980328063004c01845158026388a288c0131c29142e0098ca08187004c0614503802630fa0afc01302bd13860098518804b004c01243eb807e2c9a1dbc13119fd0de62ae823915510da61b48a190b8228721b4c5c70b8a29721b3c03d0d950cc6009827b04f2028c651432f8026093c1508c5914d6066c1868241004a33f453c432d86120b22195c1d704d1086e00980c5174107d6009853b006104160098033000d00b60078cdc804711ec239822a80432724621865e80371384384401380421e4c00d89ff09ea1c2434186930f2e004c0168a651a9a008c3e387bf0c4e07d43dd402380421e4c00d89ff09ea1c246238797020a197c011410580421e4c01684010f3d008e34987ed0b821e32010c013005a1e4c26084bf038235343d5401b837e004e00987730f26004c00d876b097e1dbc0168a6509b613d438486930d06189c0fa87628037004c00d81bd0f2636540cb876f099e1dcc3b4877109b613ac27a876d03f61c2200dc0130ede00b4532801b065e0cac0108105193e1d8c3ad85c516c210140e184d101b616c41f54013802600b4532801b0042008a009c79f0026086c404802d037a1e4c26d819714ca133c3d88769098206e427a8c9f0e122ccc3f5429b85f6069210dc79309b600b453287970f12149c38486930d06189c3c081f5993e03a42e08dae81cb130427a401394ca00b4010801b002606f4011c105193e07d2009c0130f2e1e4c072879309b213d4384869318d21e7a009c013004607d63cb879f0ef62ae43c040238f3e183c01141c589b6189a011c6070f3e18343c240138c0e00b45328c9f049e31dc0e18197002600b41278a65193e305c011830e802703a43c9802d0a16140c196801b00260cc410d81b9036e35ac23c81f514c209dc057871483670c7c6d840238046004c28a82ad18ba0f0c2d88cc48073136c27a402d8f260714016877f0eee381c3ab402d8efe1e4c01c84c1005a06cc385868d09960cac19883151aea068c057813b0886371c3238dac836731043c94039838a1dda016c02d00720ffc1b38786807306fc3c981c50f5a0de4384870b188e1a4c34687b309b600e43d083210a0a06cc30381611ad61e9c14d8dd10f5d0a6e4bc878a807300e4251831b06421ef20e2c1c1076e134c14d864d06d21acc197832b07d606542888021038a0a8433282590a92144a0e2c1c11a020da40de81c48ccb140c28a8d788a93134c14d8369065e0cac1f581c11a02299400d81bd00fa37e40e2429b805a070468084d306d2065453285110046004c01083dd035a06f4590815d0c8e15240e282a1061e37e412c41c58f260a6c23d84f70e12311c3498039038a1dc44068cf70f891526532850b0a06006c00981f30d6a34fc1508ca90ebd0ede202802c86f313d461584dd0f810da61b48a1100590a6e28585150c420a6a1b4c02d0382101c0de8195099a1da4197832b066213b42478e1d0876069c3238c8685370cb4011801b030611d427641c58f262e2c27b87090d26071425e879f1b2614ac3de41c59002364c3f9411b97522c341168bd481cb13043bb40d1947a1c2a041c7191b0a08844f440599b26014e20184ee809f0c7c3684039901620246c987f4805b1e5c07280390fde133c016403981ca046c0578793065e0cac0688bc50eae16643cc803908f62e2c323829a80731e4c19687151b360fd45f3402d81ca0cac19783e302360da41b283c114ca0cb40878125023a0ea401c802d17e500e6196832b06d20ea428585030cc900b619581c5009e2e9401c8549174a0164016808307ea19d45ac8c93076d00e6196832b18362c745ad83b70072014c36c41c5865a2f9c532832b06f207142a4c3f515c9071601781c486f30fd45ac41c580b2020c2e28b1b038a19ca1b4c7870a16140c1b485850fa50da6072811b0036344a08dc32f06560f946e283e681cb144428185b317e20de4072836902350de6072837882371f6c3fb85a10ff103962888503065a004c19585b301ca0ea408d8ba503e6025c5f887590a922fba3acca6517e51526009802101c2174c3fd87e10ede02f4596411b81ca2fbc5328bf30a920cb419580e50752174c3f08263165a2f9c08d83f51695152628885030b662fc2072c0e506560cb41d38549174a144428185b30a16004c0108587012e0384596877f04c62fc2072c0e508f6140c285858700260084070879309ee1c2438586930d1a1e943b587730ec21dc46eb8d930aa21d943ac8acd0f691e963c987a51c1a2cb405e87ff0ff61ff43d584db1b2606f431387f10f7e2b343f347a58f261f843f287df0fc62cb426d8d930176189c3ec87a50faa2b340de87b89baf1dac3b987610ede1d8c26d85a10cf103960e083a308f61e4c07281bf01d213dc384870b188e1a346eb87b38f661ffc2a887e49baf15fc3d0c7bf0f4215443dc40e58026008409581c101c91a8e18f85c701e21a8a3adc75b0ec603bc3dd475b81ee03c43ad4d85976608945ea4be181fa299a3c6cde71b0a19521b4c32d06562fbc5f0836917cd1e1619683310f0a1e34275817f08f1373618d84fa81a3) (q (ReplayFast.packedGroup 6 0xa4a4a3c7af12a524ae5168d9314511fb601c891a8a5b093c296459f81aa00920ecc59f03b209a220bc7ed136d0ca620b832884d702f42d0826a91e71714618485b8b5a169c270480d8b8a36ba405cc73055920264ea89dd0c1e277a400c9971452112c51747ff8b42175a0d2c313034901664fd89f513fa27b426d80588ffb297c51c82f3145d1fee2ba82f70c851fae50e8a1b0c1e282a338c7eb136d13f626e867108590c9619284fc8ff30c945424667864a199a004c32500111bde19286f68e2f0c9438b4663864a198a32ec3250cb91fde3898a388feb314c51c47f38afe2ba408947f18bde378a3f7c2a70cc91bd663f86f513911fb64c781b313651fae4da860f13391f9e6b58d5f18751f963498a8e8fc7139c2e280f7195e197a3f0c4db0766197c07b85c71b4d1f461278c1715f616d40748dae8f3b04dc03881888f23093c3c0432982962e42193c7d10a4d0c963ce83250f221304194832709b638846ac46b38cde1aca3efc41912311f6e14f82f30c510c9619287908eeb13ac28a81ba864b0c943ba47d98ab214c42c347d5994a073a3e9c0c901ae0092298c5310a5e351a3bcc43b1c520d1a192c79d064a06f43bc4795897e33ca192c7951ba217043a8866d06491f1e25f8c408f8b104c266853d0c02271c0a986e71a0a110a3e0c1cf09a628346a3453d89a6104c3008153091e10fa192c325064e13641fb418f89b20fe2025c4d30a7a073c025818f069614e46a347bf897a350a3dec5730c751eee0c082f08f731804631444d889a141234ac5990bde351a24cc5f50d2910c62758db2885f10bc24c84308f6b03c407789928f67069c644815c8f6306bc34bc19d191506c607781b10d2e368a3d7c76f09361a8a3d6c0390f57323c25647a78b4a13823a4c5d90e92379a110c22117711e9625b8df304060c243038af905291dbe18f84fb8b8e13ea01cc4bf0071088e3b78b1104462eba3b7c221044e2bca116cb9f045a2f0a362c6c51a8d027611a809c803300643b7478b80321e2a3afc0190ebd08be00c822e86630064198421b8032086a009c01900251d6600c87588f4700645a446d180321b42359c0190d651a9e00c86a68ccb0064332451580321452288c0190a21142e00c850a81870064061470780321c1a0afc01902bd138600c84e0804b006401247a1897e24923cfc4cf0c990866122803f047d07360e6802504aa140c6ad82188f330a9c6f54797801e002c0c4405f824606e40e1403780be33c401b409d807e02723c5c19901860c323c3c9e117491dbe1278293041e1dbc061819914051dbe127830d19721dba3b2c7cd06df16c43b28c6286db0dbc1b6476980ce2fd20e9c1d30ed11dc601e8d2c89e313ac3b843b7801e13c2021c043076d16462678d8a87a70f4c2c843eb8a6a0faa370c5a90dc10c2e1858abe8d4b14bc63a401180221a923c2c10f035e367a3becc630b62036c3e687659afe09fa317cda308061cba164c76d0e11006616480188bef136c33c457b81e230ba256c31306750dc621680ed14e50dae07b8c10865f04ec3c142fb988e1a4c16bc57f1806379a0e8c0bd0e89073e26981ac803f007c0e782d71705073e16f87651765007e5ee8765172900660e781d10032074c1878195000e004400f812501b9073e0e881d3061e07340e785f715e21df2164c1d103a634f4699830e845f093c14b8195061e0a9c15481f5018e035401241a9984224ac1b58b228337080c61d40758332066c0128dc91c49008e1278a6b045e008c185830d04820b241668361039a077c019832f0a52192403a8cd70af62b1417d811d024e0a4c0388ad9158e2b3c5378a9906e206a217dc3d50047315c3c5862f18c6008a0f5c2fb15e9008e1278c590f0a315c3c583c304f2011463381eb0e9629ac1b0862f095a1e1c092811d024e030c149807500e2271c326873918de0d2c25484a70752008c24a8b1f0f27304c4624787849e31643c28c570f160f0c13c80450c5e1e1c0d5864c8f171e14117878a8f1b0a5c0188292895b1e1411784ad0f1709d454544ad8f0a316462b824f0e96319c5358279078618bc4e3864d03d601142568c63069612a425384d306c21e1c63781bf024a047409380c3052601d403883a908f22764244849512ce2e623c3ccc501be253a3c2c24f18ba09dc3c281e918ae1d5c62c894f01f2319c53586650f0d1e2631988c48f0b093c13b81e90e96319c535878503ea199407d8787845e319432581ad03851e1664f806d18ed12b65aa873918ed08be127822f139a0c34187407580de01d4149422f849e08bc13c82c1061e0b1c256462786da2c52117c5ad0c4d046e08d8785045e2c023c2caef04662e8a313c5990002093c3a58c67008629ac1b082750b1e189c3e48557170a020c11f866511322a8446340df802a002c06f47818b621b723bfc34f07f91dee12b8d6c8eef33dc34b8c40822f19fc08b477389ae1c823b8c41b02ee11ca278c01d002e1d6a216c4dd14e1103623e840d09e2348c21641f5849e07d23b7c24f193e07d61498c6503ea09da3b6cc470cbd1dae6c4865e8d2b13140a186948ed315642f484e08ecb0b6416a8bc085af2e5416b8b7c8ec7152c5ce83e68ec301bc660475f8b1e15842704721897a13ca0edc0ef0766076a29ec0470e420d2c29e864c8b23164405383be8027) (ReplayFast.packedGroup 6 0x14e629c88208b2716bc2d484e08a9f1c1c1d5436986d2009229cc487105100a630e861b005114ce1cb839d07cd14b642d82788a4718742b54521822e13da261c50300de11d2225c487144509f61a58d7d0a6614e413e4377964a0ddc3eb8c1a887313dc33f8118886313ac2098c9d086217e425d85650c42057c53383bd0e7d107e2c08ca90479105e1e68a68882b389c37043b782fa06dc28a83698a061d1a1b0c24f152d0d6665584c318ed035606a8345807a073a19cc359041a15aa162c15d004a031c0e742c1883217b2139c01d08363632134c7af1319098e063859e84872504243892c83df12f40f742178f5e23b20f7c4bf1491075642a818590760dac43b405380a627220a7c01f038504564978823003e045444788d31c0a136c49a4115829e008c00f882303860f54497824f022a32e40c28c4f111e24d447a87ad123506165448d25182d045608a85b118ca02bc44784c1126a3104384870b0d261a340d2892a822b223c49a87ed0e1204543498a4b1b2628ca0a7c01f104624bc0c284c1029e24d20c2c94712e9053e47381b312610456384870b0d261a34256892b145d035e1968db705a101ee0ef8c5d04fe016632389588063005c005815c803f24bc02c8d47037a35a4018807b039e208c08a81511152007c29084f7131e11ec115848101ae1e1419485fd0c0207dc3e9820f01061ce4635848d1675007e41181bd006201646a3807b039e04540a888a9032a061c311814f030a075427b847b045634e424083290bfa17e43e98d810a92084c00f87f483ab1c243498933126a364c48141859ad2263c6a587091b0206120a7c1cf015e18044a9814e82a3008c2964115815e05444544059904601ec0e781bd1ad2191c08a8599015e0754454852100b1045627b81ef045501660de807b0c8e00c40e7871f05a222a44118d6908960d140f74031837a208c03d8059125e00c46a38d69039e02bc10b80450a7e07dc06d826f131e1c2438786930cfa0454074824306e2239c57d89b28487105c57d87b2842f24bc6b481cf015e22a41b8824311ce098c27b898f08f6120406480d70652085c01242638e121c3c623867d023201e411e82030fed090e454849112a62f4c5b78ba709ee0ac4473870910022b345174059904606f403d892f006206544e3895309ee1c24623869300b20c240c2c693115224cc49a8d93100a240a02ccbb7136900c63238599039e02bc6b4818500b200c419c81ef0e1e1cc433e811900f2091c2b685db126107be27b898f08f632420eac67902a30dc44734031839e191c0c28059137a0b441db8cdb183e14ec0a882a5061226a41b0878d0b4a1f4c01885c900c6155c12241518c46166405786790a460dc41ee87eb17ed01662cc80af0922254c27b870b191a016419c815080b30b4460f81d504d201620c2c647039e065406d82730a460c3c0c282a7136505461688b6f174e2ffc15b88f4829f22a4077871480f70da40d381bd09a6208c0a8814f0c8e266403d8d7f03de090c2fe85f904c624bc21c85fd1afe35a44548521131e321c3c283bb0772142c0af821301061ce46358df084c706540c381c70c460c3c2a482550a16084c00f89028487254c64c8bfb165e2e9c69a8263138907be05c86e71152254c2a782c0829f05441b481bd09a6208c6a38243029e07bc162841f125e35a4454854f08f61204290898f0b56169419e878508761054270821101061ce42ac8df08a9f13dc290c709057624d220fc92f1a8e1664454841f1a721fdc34d873112ce175a20fc9b7125d0d163848c470fed0b16248895319322f4c5ff8ba71a6a0acc4e8414f86d205446a38243034e1b9c0a4814f0922254c6f0841e8487069c127802304ee14842a7415186d2069c0de81510c8e31941a28243040608f411f8cf918d637ca121c151037a069c1b4864700f631941a28243058a10e42fc85fd032a071c497830f0a920954103850b047a023c6118996858b254c3fe82c1125d090e0ca82c5061e2e3c12a82428583320c02c424389a61d643688207047a08fc0318557053105461b481a7037a06544118d4705821b9c0a58151030a33bc1218203047a33e41758df306120aa46928294848724bc6a386e702a233bc4db847b0902351c2698195048616ac19e843b155a10542a48207143d090e4d982550b26142c2d98531048526de27b8709188e1a4c4dac7b30fef33dc3fb418598c6093c4d98c1715f632e40c28d251be526ce49789a99ad2263c38486930f661cd449a42c186d206f4160854f08961ff610187fd048a08f4298804903ed1ff667c803d1bbe0baa225c953092224bc31184f70e121a4c3d98bd317fe30043fe844b0c5628da3d9c9b71ade26d22a7c195049e1bfc3d942c192a612446a3859906d2069c0de8195104602e40a4814f083e0b0418782550eb608144d984f70e121c3c4d487310a9d26ce25b8cfd00ca2a9a2a7c1870c46176c00f854f146d26a63498c4713660b5c52e441f9a8e06f4269819505960a9420f84ed09762fb44cec3cd080926661278cb28a4735a420b8523188e1c244c74523885a239a1b4c1bd1046148c08483690b9e2d4220bc9a9097e105a4cbc4090902124c5f6498f8fda13d425f8a4c8cf335a44d9898f0cf226da4b3c9310b8224d24a9c22b125d139e07784e719ee1704657479d8f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x17b404489b4889711b40a38aa70b62090c5c9827b0f5e0944225877518a632ea2e6c1bd0f9a337c6528cd500e2372a296c407008d0bbe184825305de121630d84e0845b13ac116446d880a011a20fc5e904e2351a116c1770a0608b21a5c41f048d02260de895d039d011e023834b0111108e178842305dd0f8e63184cf0b621cac1f184f9096a12c413984790c3618742708d7303c6091a211c2a704120da206bc1df01ad0dfe64b89fe869712540a38a6907321fd20d5c38b03550aa617882ef046e3662085c2f105de15740858309055214b2139ccab13fd06ae1c68bb08113011c24a8089035610941048181011e09a61aa8076835706ac4db81bd1416139a0d5c089015e011c1ea847b08be116c23081ab0386037c0bb827300762a4428180a7061e12ec32583c304d109ce02383d5011206ac0e1817701be1184057849508f607bc2c08ca9047a09bc18781df04d313dc385868d0b9e25940c78d81042e069421185f516c630b41fa8c3c842f259447e8e13144e1bd450341ef9a8a091a0d5c1ab19d2031c1e983bf04a60dfc38a4089808e12541ea8a69011e02540448a67038607bc03d82c509a61c541538db904e507be231817912ce30ec1624089808e11ec04489b7033a06f427b87090d26080425f84bd03de09a45234201933213f42734089808e12545348095074611ec2318089136a094413d8c5d0c8e0cd40c7c4f70e161a3410b8872811329a4047818e808f011c044814781b2283a09bc355041201da044c047090a29a4047809506d227b409b8bec808f2fb40238147015e01e404481bd0fe502260448485008e023c0a38425015e0f5404a807912ca26d40e18c41003a0944275870b0e1e1bbc33e811301e2080411d82790c8e254c116c6570bd611ba100c22d074a18cc19980e71425059653a827281131214023808f028e10945f68485008e0e3c1c18353028e0f541b286b103be09d4137830f011226dc0de8137997603bc5a5408988da33d409b8c13055a360428785dd0b9a022466780f11445051e2428047012a023c1b2821f088e2fb40a381db037a32ec0778b5716b605941698555168608d411c827f1a120e920b2cbed037a32ec077818f171208740b28b4283b726d40e18251015a13ac62e86571a2d063e0de87d4828f12140238bed071e051c5338cbb01de2d5c5af8639124223b43f1893c828f1214023838f07062fb41b2821f192e051c4db8b89037a32ec0778b5916ae2d0c1008b5e828f1214023838f069a2fb426c809502c211b4609814712ca26d46208251015a1c241d88683031e0fdc07882430b82112a0a3c1bd1976076c4904047890a29a45f68147074e0eb402385830695051e5348355028e109653381c304c6069c0bc8798828f0d541a983d514d20d9464b8245047a160c39d81df04de0c3c21289b7037a098c0d38cbb025a3034077860516b22ce45ab8b6315ca00bc0a34425992e111c6538177037a0ab46c089650a1e31042e6870904861a4c3d7844b18d217043d98c3d084a2752225c44b13c9283e06580db1369283623a8adb18c512165f68485141703c45a54a09995221524ffca0f10ab091442a823c8a6b091411e85350d9127ee281833084d3374413447f39976090c07787f293eb106c28185ea90a331944288278844b2e9c5dd822517f1265607780f1132927b600e800f18b61dd2113cb0b17a6089c5dd49e99a522f424c6c30f0bd632dc239422d874a27a41d64223931a088c11649e9808235824f2ca590f5e28524f0c06d00c609124efc4eb037605f404d8775014e29a24eec00d03c20efc28386b09327078411f4975849e36fc63244178f6a2ef44ba899287b709fc20b83da93b306dc0e149d59412373450b49d18b9e22d461a88c28e6f093c39b81f50e8e07846068024938b09fc13b859306120b024dbcabb03851bfe0cc86fe936b1dd40e149b3838606dc64e421d992e087423a48e180c6349a242c8e5090a23824c6c22315fd1f2664f8b85136631cc6388b8f0f910ef61298025077a26324d9c24f129e327c00b880a93531ed44838b3d1685172e71385ca9333322c44e81b311591d3e13d853b04ed05760ae85db0e9d265e67585cb0b261cfa4c8cca714e9263e26d88b08bd717ac187498d804a098c056497d8b9e30d44bac7af13811c9620c85eb0e49139e47588ef113a139c471496782f2140c5a9495d806232924acc63b05b2190a164c2c91881176e0c0817906d116a666f83c68b3f167c2ed85a892a7077c04a8c2692a31d2c27049478b9e1b82250c4a109dd24ae6c98a56884725bc3d789508677133c3ac42ff89b20ecc1fc41a18982064426c833b01760ecc0d082ff0846039a47ac34301b20f9a439ca3114b625e44be48558a6a1612428c045198920de43a887303662142400c19913210f6e1ed84ba86d30da406580248ffb00d441042d597920b5460547f781b61fd62d883e684fb2d0413e83a68fdb13646d747eb84f609fc02485028faf13744ae47b3984a2f1c58b808718111cfe129827a81132ce45b18b5701122d6238fcccf0f6a2d2a38ac5a71af6351a383c8ed090e2392055c595015519fe23c8cb714ea0efa33cc18102f200922f6c47908ea387c25a890e8bb717b424385da8bdb008442845db804221522d7c2d9103516a643d848710e9167e41b84871075) (q (ReplayFast.packedGroup 6 0x32643c3871f04432734138404b88ea1f643c3871f074a36f429e804a807f13ac53381bb0e3a34b401f8ba504422f4221bc765038505ce22284ab05a1037e0238a69086a051c5348bd113d205cc5f787dd16aa14c406f4435808e274220bcd2f1aa634b2081c1b702050dc61d4868f023500362038047001a04242758c5106e2027c4f48b0307c713dc384869307c5040e0818711155e01ac5db8ad319a236fa1f1c8c3116a071446343718a8e2b2c70f400d808e027c203800c8653299c54a8774801b29a405780470b162f445f781730652065c27581bb028e2c0c5f6849508b6132c275844b0976003402283d315260efa194c3290f0a15da194c9cb06e2260a0b9c233161104de247813682af07845594047808e042402381b707aa055c031817304fa316c083850313f6028c13b8cb9046a216c15ac61d05e109f60f0803b04ee09fc18482eb041608b62d682ee82e7011c0db84eb07aa055c03188e1012a316c083850313f6028c13b8c5d0bd609c465b8473035611e20abc04702e6055c10ec10904030f5420984eb037a06dc100848f15c626cc23885e30aca316c5a0806f0b2627ea100c0c70bd209cc70f41578212042e1ea841309d606f40db810b091e11c44d9806f18b62d044fd8503198a09dc62e827102ae191c65b844107020802085c1b709d60f5406382010bd2042a100c1b7037a091c12281e103c6082c662821c818f0dfc0638e1e82e7011c08981728153334c5048cd10152142462e8cc683a71064310411382120804089817f18b62d042e785b10dc227ec03689e1153e0bc42c181d28403044c084817f031f16c45c9840707c5044e084811307221c441ea84eb037a316c0ac818f0356318c06b8d811c1e2d1c18784790a061c942c189e0831f318c06b8adb0986360a089c495022505ce0b98047031e04241ea81bd02fe10145a08cc5040216042c1821d85de32e410bc85b04f508065a08c5b13c207bc1a985030401003e0bf800f03c2091c2c0858305de08061988cb910b5063e023810902e60e44023871107aa13ac0de8965198a1014100847b035613dc0f7870b0e1a15b42c085830d1a19ac03d8725031e11e410b86070c76190415a85f5182a2232100cc5b072209f4037834b0a06077c4c64173892a011c223840902260b4c6288b89000608040e18cc509d601ec139847508e2186c30e84a910b619340b98ccc840306f40844003843e096c01381e10206091c11e8ba5035e15742c2851b0db6000c34f411386fe1c4423a80c786ba09142ac8854808f011c06381130402123c047809506d2007419489b48403044c063804703b7132420983d5028e101c0d684bb0776076c4da85b111e9076e26481ad03b61f3421a87f683b7104c21e85db013506b62d88a76833b0d4c2914113833a299c06380470826044c247808f012a0f540e18425099a1b9c0d6850b02961fac12883bd1c5232e413b84e1046a0fac1a9861d0c79044e0ce8a67018e01e402384130812076c100847b09ee0f540e1870f099a147c33e809b04120bc4175861b0c3a117418485cb10b6193413d822d015e1ed408942018386147c04d82090bb60bc417584b10c36187418485cf0c71076e533827506ce1d0c0e1419d818e011c10e847b091e102402084eb08be11740e1819d0a3e026c03381db082e10dc1008d47097e166421d899516ca28d221dc5f709cd105e03c81cf015e10e2020c48f07aa132c20984bb00821b2c04d89b7002a005c03487c50cfd01060068041007a27741df84430a0e35ca10ec047018e173c20284cb014e12c427581c30876023c20b821d03b611ac0d387c11c3a191c2a28cce88d7073c28582510159105e27585cf099605842358ca50f82387432385451826333c52884bf082d10ee20984cb087a026c032806700d211d40ed822d0ef2351a116c6470bfa163466741db8f6a26a45ab40a78826132c21e85db0136029c2398db30aca0e0c5a3843a814f0f5426584130976176c21e81db014e1dd44c883be83b7104c265843d01360f5403d85dd0706076c11687d48bbb132c2098e1d087604c432387ea887b010401e843c8bb701940348db2818f011c06385dd0847318c2d88b930bb6108c30e894702bd177606380470826051c5348589080e123c571833d1722071c53a813782be0d4c2c083aa818f011c06385dd080a29a413a8137084918e6265885b0c9a165c0af45dd881229a413a85dd195a17a41788209084917a6265861b0c3a216c42a864d05ca094c0af45dd8016109213ac1810849031e02380c7072210145348cad0996173c29681a71a06037c1a5801d04a2077c13a830f1b021932296c4cb091e104c21f843d0c8e14b41d6858102be2d1c1298d170b2d14b664b873b048911b644e850511dd031e023840914d202bc1b980c7136e06f4273837112f9031e1ea840914d2104c265844b0386069c06387c50f8217f42fc8347087a33a41df87c314e9112e27589df09750dce00581e11412091c2ae823c808f11b4023815d8b622e4c6318a67028e070c3e6807b0e2a09fc707815d03c61212044c5db0845011e236804701120dcc1cf8389011e02540a381db06d206f43e68149194a28321b9c08906e6011a1c8c00b03c20d2a044c46d008e14b40a3844b07220e141ce82470d42078463184cf0b62321c56d84b10776) (ReplayFast.packedGroup 6 0x1e410f825b038614342e7881d01aa13dc01a809b0e1e1c3424a80510dda19ac2098041096211740858543067215b411d837b06fa2e9402b869f0ba22c6c0ff8d1f1712061416f8d5d0c81042e24a8409021608fc66481651a36205c19a818482cb134c22181cf0c8e057c1378596821714c42c24035806a2e5c16a884a810f021c0858405192e05942ae8ca900e2003400184d9038605dc029c48f10da20dc414881700a620aa0bbc00d074e11d41998b471a8e166440f84d9097e13d438586ef078905960f7848f0759042e04382450b0215b411e81df03c2078c001810b001a10141ea81c30b9e0564007826908ea11ec24784f7058a1c5438684e10cd60aac2f78817030a190c31d85af1711003e0068161001e207c41387e31021042e11e808706aa0414122838b0b02003420280030386173c269810b02b237f40b2859f0a5a069c2354165806a302c61b8b9705b2212a0accb47083e1882085c469194e05940c14087801a1014001808701ae325c1b9810b0d4a078c12385311999042e1a38dcf06ed035e4348867109a1f8c41a40c799920dda043c0030a6a00342028827102e0dac408403585062d72007c84f10621e844254003832e00d404381bd000633140638063013627b428189fb0b9e32e413b874f18ba169c270823507d60672001c08702fe0b4c01a8197001a111c005827d001e042c40e8409092a000c5cb4087806a13ac0cb81bd036e021c66280c701ae09ec62e85eb0b4e192c62f40d780c61c8a063c03501d20034085853909ee1c24341881f104e205c2e287ec810f021c04a88e0810f0e44063403589d6065c00681bb14ce06f40bb817d1b2a0d9c1db8405061e173c043809b055a056441b80d7006a195c6c08b7116f22ddc5ba862b08ed0ab624780a6810f065c187808703be0f0c3a586a1047a157442d4087832e0c3c27581bb02fa05dc533844719b2195c6c082ad0a1232a442a852d0ffa2dc45b58ae716f2021c5bb43b782ae0eda1b3c4eb037605f40bb81bd14ce065c12982510a0610141df8367076f0e441b9436783c2003404a803b06ce207413f807b0c960edc67484130ffa2dca1acc7090d2631a20e9c1d308e90b3e3108b47059d0b9e1cc858682232c1c0888b2a83d32d3c5868111166100e64d283f3134d0036006824f007216c463286dd03d2088606c824f07aa051c0e187ef061d07a601c800d049e16c436e827918ca03641ea81470046070c08081b709d617ac33286ff181a05461278c63099e313c29f8605082a2efc27083590136387c2c68207048900e600681e90b12093c65c84170386008c202830f09a60a9c11780e919ce00a4323885b0422187415a8c770442058403580ab021a155c4ba82c519d2104c237863309aa00e45508bbd097e295201cc9c313561f4437980388053093c65c8417038608bc18782a709a6008c6328d4704f22cec1108b7b02a214fc302829105ce00a42098e2709aa10c45508923097e1f4437984f4886322c445287950f4908be5c2820f045d105e0de8a6702fe0f6c1b0c85b056b084415a41e9801a008c0f48361193e11942c4824f1676319413b82711b0231dc6738975046a081c11b806d0e9e070c20282c5082e123c3198430886f12fc20043f387e6128a1b0c1e9001a008c2c48c5706c211944054361801a07a40e18b850ac61624011824f080a31cc63887c90b9231bc42d81f506c2081438a82791a9e1da420b848f182610c649e88af18a6250220bccbf068e0ddc451891318a6245a0f4c00d0b12093c01185eb09d606f40f483e3993e03fc1db83db849e21421dbc64b0b4e36320f4c1bd09d600342c4824f004617ac1db80ab18ae12ec639864b03d10ede275800d0b12008c0dd81771016315a1b8c24f193e051c0dd817d0e6e253a110c2210386098c10787ba8443299c0bf829105e108560358ca683d30ab43428c6480bf166436b4047841e2e1201fc4750ace34c42a7400d87aa00fc0068047080a07a42098bbf15c613246bf821506de12ec0a381a700bd0856202899d079e09fa0f4c03f080a08840068047039a04240e181470ec907362028c630b6227b40f48a6702fe2d0455a821517ca01b4695811b039a313a10ac2f11a622bda0f4c9ed080a0f540f48103156a37a457b839d1aca34c423a41e9837a26dc0a3817d076e105c13f821503da2bdc0f48e0f0b0d08861108109032e314401f800d008e101463184cf06e2123c218437180de0f8a110c03f001a011c2028147086e0f5427581bd13da06ec1db82210b62105a110c22108262efc02483da844301bc27b8aa70e16116c34683db03d222dc43f89791179041e2098d3a80df3204462403f808e00fc55a800d18a201bc4f480a38a8e2f94695837080df00fc023800d0212314455a81971682316c21c82210146041c03783ad074e0e64687443988f60f8a110c2210732161c21ac52f13e50e661a9855908e908861d6806f0a0609ec13b82711b7a0b0c3c440df894e33b2025caf70a8e0eb201fc3d5086a037c0068047007e070c02584d10f9a051c5278771035a01a41108bed08ea176c3038cbb171a090a110c48f07320e8c64c83e704421e1a025c04701be10d401f81c300f2003421d80af007634bc56f8069087211ec2e7804a887700fc0e183d50b9e073c06a84450ee201a4025848f0746))) (q (ReplayFast.packedGroup 6 0x6fc04fc4bf013e1c243e3409f8d26311c04f865f139222c204fc89d11d614ac47740898e4e2454243890c807f265401f405f89ae017a043c47d0ee501b6001811480d701ac683405f897a103202bc13b0f9d012e25f82c8808b20ac0e888da808723242a88882808338444e4403b91b2364c46640318da2073a014c1f7009201140e7401780760d12007c23f1aaa0912006c01d049e32e420b40038006008c00784cb0006005c020824f001a0f540e18cb90f0208bc20280e90052012c323885b04220ad463b80310aae33a43194041849e065c0de8cb9082e16c402040178006093c00b80430f02070a021c00d0006005c021404b90ee21ec622883a8087204440f84371055005e00784130006093c0cb84eb008616c4627830f18c631943448b930bf236040e383710196145400b8150808713ac00781bd032e104c00184cb09760f8c018cc73015618c40fa401d8002017c186400f8006008c001824f001a00c4007801d18c6313c6bd8e0f0b92305a00ec031038600340018031001e093c0ca822f1972339c23282c5005201ac1b0400f8a72093c00e882b0f0221b40074031801a14e4001824f032e06f4187801d14ce32e415384170cca3154627401d9b2a007401884db09e61c2438586930d1a201c42c886112f220b2020c22118c9003e200800e807f215c07b883c807b20a4709881a806321ec43a885f105e1f6c432400f9076384c41940038006003400784130082151c265803d0062123c01f8067087a026201fc48f0b9e151c02584050b62318c3708bbf138e00fc021836e8097151c02583a706822d52018c03d0b16027c40e8407023613dc58f87090d2600c4664843318c500c6018837710d207144264041801e104c001800d0b9e132c01e8041013e2ad4247843d013234b41aa8abb136e11d429e877d0fb210140ea8083199618ca020caf70b16123c02085910b622efc2c389c706de010c1cc403d80ae1df46ca803c80af211441f8841108e014625f81b2801f0f54001800d00a2015c036800f039a021c0818ab50145021e5338b4d065101b602b8051001a14e4001806d156a003c27581cd03760194255808307462fb2036c05700a2000c006800f039a27a2007c1c30efa21b40074057801a000c4094051801a14e4001858b013e125458f8812808310144f4403d908a20fc0d98846806b170c5e540318af221aa00ec86310f2384c43b400f801e014402081b30fc221ba007c839106206cc41e4003803a003c0018031012a018c62d85b113f500c60188108803b003c001801d021206dc018806304fa026a018c2010225007600e88e1001d0076007800306fe0dcc00e806d06ba2824097855d01521a8427581b713ea11e200ec23d10aa077c631821d1c1d003e001800f08460572007c00f0062000c04a808f06d2106c00e8147136a27b43e68149194a052c2d88d4715b600d423c8475073e06b201ac38907061fda018c003001e00d41c885cf0dc216c463180570062077c19d820d069500c663180311c1e00f202bc33d026d00f66548015136900c663187cd0f020944018820d0a16383a018cca902be00c201ac003001e0e4411e824503c616042e785b10dc2318c0af84e1168e179401a83d5061e09444da4035899e036c2e6803508ea17b4258890e806b0e1c1c087f6801f000c007803514ce082402b809b038600f43e640578416015c1748423031d015e04480d903c2091c6b989c4806b003c001803500ce026c2d88b92806b003c00180350aba015a01ac00f0006003435085b1006a101c667886310a621e443b885d0b8e0bcc60740358ac6051c4cb400f8006003c01a823b0b62051c13f4035800600d400740579ae6318a01ac23f1326077c04d8015136a1f340ed8030801f08f40f084070006051c2d8827b18c6094433d89b48007000c084800f000600d402b8095011e0f540e18425014e021c105823504ee09fc4b3822c810f023c2128053010e078c0ef83eb0b9e067427040a794ea0a9c1de4087847e09fc2c0885a80af00d400780570416082411a80870b5a344c05340879aae09fa02bc00d0006035c2048035001e014c04386070c3a173c42d81d5091613dc384869300ae333c41c850510f1015e007861d001a000c06b840900ad021e24682f102ae1b2a029c61b183100d60078003006a082c0298087048e160c053827505de09e42cc885b000232e2053c27704fe0c24177864710b60ba416040878412082c0f181e1020a259c1778cb9061e138415383bd0385014e00780350416000c006840901ae32ac02980579ae616142e7800f00060034297843503aa351c13a848b1b2a0aa4028860717be0102029c0c7048d00d60078003047a09140f181e1006a1604029827504d21092029c0530c36138442d873e80a730642468216806b003420483470b1a0bc406b80731ac5003e001810900060034043800f154608e45528035080a0754609847b091e21b402880411c2606cc431405190a620c42958856808321e441e87e310e100d6033809b007600f40e781c2801f003402084d900a6000c04380410b9e023c202800d0386014400784d9006a14e440f80a7097e12c427a846b0e1602bc0d386ef0fd20ccc07340518b9e000c0438041001a10140e183d5071e0e341a9823f02b2304c0ea4041810e0034001840901ae) (q (ReplayFast.packedGroup 6 0x986241888e84a715444694251899e18044e3841306463252125c7af11f908ee29c87c5162508e626d882a846b18341f6422f892208ac5f6420d898212f44b641f19c1215420efc093011a009201bcbdb179a2e0c5b68bcf006e2f720b3c601138e0b2c2cc800104e10026004800d01a616c4632893b11d227243a9869d037e197c455416398e21ea2095c0f91c310026004893681430a84690858716aa156461d4009837e0022027cbd515d62e8a004c8d51156013c0f880a1127600340e089051272224418a84e305ba24bc34586eb0e5a1cf42e080090c02271c571859903be2442004c9390c1e15f407985050ea61a744f780e9062a249c2628d75034602bc05f800911820bd40b34009924e058c49c860f0f1e043c10f80090256244424485730f7a10ac1be412b812e0ffc095404f814228fc482893b11d2070444883151272170c12584e9032616ec541804f0ea20b6c6d241f1814207c449d88f7120a0c44170893883e3028411788f7120a0a1447440a1814224ec5668939118215d42e087488143028411784e9064223a412585c3150619540b0875115c21af454640a18382083449d8acd001a23dc49c88c103ae0bdc050859103e22e8a050c8f711220284493814316d908be35f8a208443088438c422d8c022b8a110c4cf0c0205541a18b9a843b16ac3ac42178b560cea106c6bf11d100a62698dd30051069e36183070492069a100c309054a1e320fcc1d7175507de32386b482a31f940a841cb861220120b3c575085101fe32e807e805716f42dc83248013059c004802a839307240e586cc83eb185c48441ef89be37d20efc5730ba905be476860d11cd039e44a860d111d035e3378134819b077c1ad40c18aba0a6200ec6d50b8605ba006c91d126e24e40608825017223dc49d80cd01ce23a400e81ef11560034482831b037a224413084ac801b247449c80c1104a24ec06680e711d200740f788ab017223dc49b800d125e13943068c690b821d343a8868d0cda12b46d780d7112107be127830f053a02e447b83210e6a2a8434581f9095a22440e689050c1e1d020e6c24f03c632e4108820f04c6216c63240e792720304412893b126e2ae445585c3063e02e447b891d037a224425686511539033649b89390182209448e80b911ee23542d080bd039a230449d8311019a23a40f788ab037a224407184c7066e039c59480e904920bcc57d8904819b02f42d080cd08fd07be05c88f7157223a456682e1120907366dd86b7065503060df891d115607044488939126e1f8c47480c111aa24ec62280e90032241465a802311ed030626385a10181033624b80cc8183154406081cc83db0f4c09541df8ec2077a0f1c24f1405078658c83750c4d077e2b08cab0531076e1d7855b074d07561a983aa83a3074405e80bb1101074640780c11029073634886f10791071e2b7857306a106ce26586010ea906b612a802482df1a743a9816e834f09e4145864c833b010c0a7418f854226f20c2c66b139d060e303815683030c0413540d781d208ba038cd6b187600b40388c390f9d035632283b30b8231a425183f7089e0c0c32c40438086248c021891f09b60354001881f119e381444581bd18a6229206ac04301aa06fc2608043114a14ac48f40d181a213da021c1830302000c02184d90a4e1c2c387868d0e6206f42a8889701ae17043ff41838302000c02184bf11ae310438486930d06236c2e088070fda29044664181837e010a0bbc17f0f49051e0cb8a6702fe030e5db828d15c1029e0f282468087029c4588043014e000c44d88ad0b4212fc6ce4043814e22c402180c3014e226c05384db064e05da061c8ad116222bc06187090d26364c450801901d217040a34177838221f20b2c8d90aa2225206bc8d70aa2224a053c4dd097e029c00184f501ae1c2c49f882b11b61bbc2d086e481af029c25f84dd09ea1c243498dd10eee209a053c4dd02ca149c385868d01ae010c26e81650a4e1c2c34687090d0612fc0e08897014e242c18c87d701d2327c6398c9f03ea02bc0d2802311f9029e127801901d203ec3c583b307f60c3c65c85b5054e029c63b416582ca1c24021870f0e621c2c3468735049e1a4c0e0850502ee154444988950b42183c6dd8887159a21fa0bbcdd111ad059626e852682bb378c0b08b370d8105661018afb0532095c246861d0b91055e1018df305da058460e82e282a31a4c62389ef05ae0584543414b888a145a061c4bf018500260048672829303e407d8024814f084405341478e121a0c3f6412f900e2602089c6c3057d042e2d08dba8213266c70989ae802306040bc80110049040e26d8e110c9d035e06b88da81cf1544060897a81af15440e088968087010c47180d70086207c3d7892281af010c47180d70086039c52981bf092e126c2e2876b1359039e02182c9037e229206bc04311c61dbc2608021114a06f444540d58382222a063c8d9090e2342061c98f09e902ae457848b1145029e061885b04f609fc129850303da1382051c9610aa227c204fc14d02aa0092022c5111231010e051809f080a000c25f81bd01c6011426d804309e901162e78045014e2892022c04517e62cb42e280bd1409011641788490a4a21e2021c70f0cfa1c2c34687090d26010c4e48044815323bc32f88b0814f255c33b89e68147) (ReplayFast.packedGroup 6 0xfec2a683510dd21abc0ff816d1701021e1b2810101fe03a427581af010e0254012812d10020ec41fc83fb0a9a05b45c44087820203fc0cb8247020a0912039c0e900f601cc1d189bb13d101ce03d87870956152c04385df07510126036802f036e003e0cb84eb055e000c55d817d028e06f402480a902ce0224157800301ca2d74007807318520fd43998c32801f003c655814482cf104c1e58601138e0f446d0414581122d7427b8ad515ae30a438483ef09b20fd46198c7318de11bc609840b041a1b3a072c94f061206cc0448bec81532aec26784eb032e33a424a83bb04a205543ba4049855e000c0a381bd045a01240638bec80932aec0be84cf032e1184674846308b60eec1dc8775067e012404a83a90b06160402284e08093253c0a2830902960ea2017c407009202a41578003157605f40a381bd078201b41b2822d018e03941c983a1028a087c0b38b0b17c62e9c017819e828b34dc330829881cb01b40de82af0006051c024822d018e02a455d817d01ca087c0b38247047e0e541c48095040e0f1c167814517f22f8c5f4862d174d059e267819703ca1dd412a8747061e0f74088c2c30c99039611684cf129e0c2412b875502961294288833f03a902a6157800300922aec0a384cf037a01b40cb847b06c633a41dd83b9079a0f3c20387750eb20e741cf80a901ca059c57b856302223654414881b1c2620aa088c1e903ba044411983f5161d059e27b87090d26230c4638807117103964eb807a8153081c6244049880e08b40368049037a0abc00180c7028e02a2063c539018e381c00a40a989d60abc0018101080e03fc68680a901d2039403d8b1f02960e2425582a508ea28ec04140e589d60abc0018101080e02a407f80e9032e03941c48087048e041614681e50e310396275847108ea106420d8a3b04321992054c399167e074c2384049837a0abc0018407073e0e7407484cf032e021c148828d0ef60124187864d0eb20b0c103811b00f5021e1228af700f701ec43f40498ef611ec203839d070a03a426784eb032e16642d583cd0976106422c84e10ad6081c27b870f0e62012403d8087105236ec413408789b207147038dbb11b101ee4098c2f1165012644988970b82366a01fc13b0092046c4a4803590fe068c18a88b2803b09543a3401584622252001c03f00f6000c00e82a1088e00d430089c7183e0b2c29d87e7010e00542d980550a1e187a043c2a102cd00d622380e5038200d411580a90e12021c210888c81530a846238805015100d60e0803481cb0a840d581050e12021c07281b5031e225c4078ab9112506d64948821157224b2082cc47100a1b7c41540f79b0e149c490401d800601ec00e803e80830104453401d81ee070401a801d09820414241890909c62502082c31d09ae13cc401870902d61a4c4838a9b121500d645688af116221f4241803481ef111c0c384d7035604146238709010e010431a80e5003a149c06d86ad01ed039626b80e4835722b445788b10906363c54d41058daa10b440d4015854213244e386010b221d542cc85a5183e19bc165814d0fce04145708c39002a09640008bb6820b08241058025020a0eec27687a281ef1b9c3e98a6302a61b9c4e386010b2216941ee83e105a207cc3538441092606ac0e5401d912e224c00e888681b723fc271892280832404271892c807f01ec001803f008222a406d87e31261036e48d80f701b50106001807b007e22a4020814f89820b22020c14f038225c435f894c807f00fc020807a81ef1ee40e3404181ee0c7426e81b50d3a1d4c0208043038e08b44e48bea838f0084121404189ba0c74700403f80f6000c020803e806b130401a4041838222b40218041045a271c055859904d1010665d8041098200d44584041931e25140208942807f070c3e288a7097a1f1465d898f09e61c2434989c91382270c4d8803f038d09d62608271897a2232130c4c1097a250a0fdc26112e5045e26084bd12d5036e3b6870909ed01ee46e800311d6227403d88ef0382220c052c4c10a5501ee03d819d113a23b431788ee80f723b40e180a50f9a036c03d836e814b298c0ca81170c02271c2c887c50dce054c2d283dd014a0f8406482d10db21d2c22081f309c2124c1ab81cb8b02023c1d44117832a227426e870711ca1c84384869308da23bc30788df03962eda05ac61d041630ea03dc0db00f5000e0df8003102e23bc47588ed09b606f444184c11c0a13d4464870903f601b2042c5c102b5000e0df8002800b130426b84f50e1e1cc4241867d0e121a0c07885c5101a1d1408b8c610bb2175c1fd877f016a0014042851d076a19d435585a284df183430b8a2a8497020c6a48af68007000c125881884d71c2c04341c78b8a136424384ef0e121c3c35c86830e6220341fe8d9b050e31842ec83fb00c215c42b981c7076a155437183170d5623cc2d142698b8a366a0f3c1e70c0508d623d8add090107164498e0b11ad068624182348007000c0d0411781e2045c6e141a1835e322c0de84db112622542fb81c50b321d4c4e386d309de2232020c4bd0081000e0df84c1000609a426087af1882248c384870b01761a343778e17034216644e3892c8007130400182698ede20aa001c57b0f5e250446d800300da318c24186010b9e24fc24885c517f9098e241860d0205)))) (q (q (ReplayFast.packedGroup 6 0xc0ca8a630016119409c8135011d04e667e81ad176d04d60058cbb0476090c629812f8eee12f4494408f94c62af415780030016023c32d875d09fe15740f9811b09ee1c2434981190259023e5318abd099e0abc001800b011e0a5418481f70eaa1f3c28982c71b3e08a411185330b1504b64c5812f130d023e69b8af709ee023c38441198e6a231a047cc470289019e15780030016133c03382a103860f545318c05171e19e4558806915c1019e15780030296298c6028067052e0a643bd8309011e081410385110eb5023e15780030ef6301453184cf00d307dc3e7875904261b42033c2af0006052c6028a630b6a055403381350526095c14481190f3e1d6c047806900ca04e208cc079055e000c09a800b0bfe17ec66b812d00ca13dc01887090e1e02bc349867d0232051a033c14b0b6a0554531806682ab002c65d823b0486379c3a9869d19ed019e26782af0006019c3cf87550b560802033c2af0006002c2ff852903e613dc3848c47028a020c033811a8297002c0e141479022209c6e8882a828b22644098cf7118d04e624a808108e904d614782050db104b614980c30612146411f8561058e11d46f58495004a0456102808f01860912082c2970532084c28c40778116081403b40ff898212fc44540fd8f061c2a072cb1903c20dd41b68db481bb0cf41ff83a4814f0ffc2a583a9024a1d8a048c091014d030e14c82930aae1462054c6930966240204fc72109e613044b140998c2a07d44a0406780ce12ac4a784450659021e18a84c1034501ee102808f00ed01760cd820300ab1c6c14c400f8b02160c270400b837a0174005800f088e065c1578003004606fc02a81b701861014311809901c612441158c0b166a30dc5cb81d105b223fa02ac00b055e000c02e800f088e06fc0118405045e271c52180550b6617240f38309052d01760de800b055e000c02e800f01fa101408080e9032e008c03d81b70186021c30089c702e601543ae89e8810f111c117405d80160abc001802300ba271c0d98a4300aa16cc18482a102c5017600581bf001e111c248822b006f10145f6400b801601741578003006e021c04cc6350cca180466d4087801e111c115849100160abc0018037037206f4011819700ba030c07484d70c46133c27b87090d06021c3a5830f06160ec41dc83fb0b6a0a54103821d09c1021e267821f020203f407481970612095c14680730cca18dc043864d059a04d425d83b1079a0fe45e48b97186e0d3c3824087899e191c2ff8511010e04e416389b8810f12d453f83e906920e5401a407383ca25dc196403780160abc0018023032e017406180730c6a19941a18155037a03f4074800f088e06cc30089c70b220c2415287010b321694270847b092632f41b2807b088e188c26b8037010e36544158d9d104d021e27b870f0e62148462581c480e7003c22386230456124415780030016040407e80e900ba135c01181bd037213dc384868300f6021c26780e9088e01cc184830b052a0ec43e540738296089a02ec1b7001706fc0078447055e000c005805d03762ac431184af00e618d430089c70b22336c48c82350b4a13843c6820704aa0a640128557021a09140478493148901ce157800300ba003c223800b1562188c248822b00e60c2414980878aa62912039c2af000606ec25384af001e111c5588623032e2e3c1878073040e1d6402285ab0a3101ce223822b055e000c55884910c460a642e485611489017600582af0006003c223808700ba01cc0f381970c46180418782cd190a05340c58519031200d410385350f6d021e1508a8904062bec14c825519c21aca039c2af000605840de8023001e111c11584d709ee1c2437e808700e6208441484571055021e223822b09ee1c2437e869309ae021c2598896810f256c4b0845712bd01ce223822b09ee1c2437e84d71c0e234446d845711b100d610385810489002e00582af0006008c0d989c70b220802005c00f088e0abc001802300e606ec2538035055e000c03981bb0962129c043800f088e08ac2488623186e2e5c0058455019a30a2039c2af0006008c0438073054206f40ba84a5048219bc32383e7176a152c6a04073855e000c0078447004606f40394087801e111c15780030046027c0dd8407094e12c4005803585420bac6b5875504221862005c1bd055e000c011800b006a02644bf864906121f3a01ac1bd055e000c011800f088e08ac27b870b0d1a124401a80a906120a5c4a78d371aa2021a054c1bd0046065c5c7830f0eaa07dc3e7875904aa17bc09d82c70aba037402f811b154e210a01ac2af00060a4c14c830904aa34dc3e780dd163e04ec5538d950069002e005833f129e0c240fb8241190d027e00782af0006008c223822b092206f403982a1014205ec252814b0482021e58f8aa7102501ce3cb84a500bb0c243ce4049963e1d8c112402f95ee046c2ef854b0751003e0df800f00860452007c115032e13ac157800300da00bc00780ff020201740de80c717da065c27582af000601b4017800f01fe040402e80490929017604f8250809311ec157800300da00bc007810101fe051c26781bd035e065c140836509ee1c2434184d9009201cc043838b072e0e8c2c1858100ba0a44146877b12a1017610f80e9047a01743b381e507ca00941d8812d07f2) (q (ReplayFast.packedGroup 6 0x149c48d80db114900d6384870b188e1a4c3468033006a026406d86d50a0a028a01ac0431236094c4474033914a21f42a8889a805f000402186230016061c0ce8099005e120c4578def121100be000800b033a02640218d6900aa13da008c0fb1b91001e12a80f9077603140564001855e000c0208007138e18042cc85a5000200440d9866f059a0c3c0a68255004a03ec0458205024100464e3859900021644184820101f203ec091811d0441001e0208007002208ac0058cbb055e000c1218acd00710046005800700820abc00180110112025c157800307fe08ac0058cbb08f6090c0e084cf00d200d4053803f0ef6181c5a386210bce0cec2be82a50b3203a41658001053208dc0644011811208ac23d806f07fe0704034806705ce004401785df1552159c23a401195ee020c04981f2800f133c02081c1055e000c008800b000e00cc101819b15c2017401683c705f2301c60f403385421d542fd801d0c3e0844570802d094900761508070800f01a402082af000600cc00e8007023e025c1bc86c90531001e00e8033043e001c0058011030e188c034804103820abc0018491007e03342c28207047a15040d4403f80d2133c05380350ef6138428882a5008a035c166401d8066001c008862300d2133c02081c1055e000c0058091007e047c0458097024a00741a4875707ce0f9432383b1059602740248275001635a4157800309e61c2462382fb126a1b5448540498c4635a42488261014213cc3848ad515ae30dc0f78670807f02441238245040a081c03a8059025600fa019c00700d201040e082af0006004400584910066162c69b8b55053203a407d811f011a326c2a5822301322022019c0070022188c02084910f262c7c09287630f0d001e0058011030e188c034804103820abc00183ff024e04a409180cd003a00cc03b8007007e161436480c0807f024412280250eae1c641038b8f0a321074022403389ee1c2c34687090d260abc00180cd001612442c58b1f117604b407281190a820d2401f832c802301a402082af000600cc008803902b202d4101811f0b0a091201cc2a100d2133c3aa80490bf6048c01c861d0a92146453c8b0480230a8403484cf07fe012405380b504062b84095877b002101261508069099e07040fb87550bf600e430e854909c2066425c84f907d22ed44aa4039854230ec6b58211041e05e42a4821b000d00ce0198069099e0104157800300ae012401c858d0b0a1b242ae855b052a0a6468b847500e6048c035834907c900e61578003008207040198057009201a4267800b01220d2401c811f01160494094801d07ce0f943ab864705960b3404e85a9053231e46fe403980d20abc00180910692133c0e0800b04e6091412380e5040a081c03a805902561dec3ab80250a221384166841b058216a4238860709aa027c38486930072141448b40498082002c15780030b16033c58f811f024a04a43b18aab0092262419640cf9ae222f439087090d2604b40a888c680af00cc03484cf00820704157800300160ffc02b8097006a029c3bd87590a2213842cc87df054a106400086070596032411b8bd7011903261d783ad08ce0c8a053c097006a0ffc6398cb10b9214641dc84f907d20cfc08e80c5022a01d438c405998e632c4088854880af00cc034804103820abc001800b00ce015c02c84751a322c7c053818d010501661ff83530bbe161c57b8125009100ce020849507fe01a426781c1055e000c0058059012e00d4019877b0eb214442708599054a0b04000845d0f46186c30381ed01d2023604680a10afa24b2050c261021226c2046c4bd011a15f417e808f8632242a046c98f0e421c24349808d1aee268c63489a0811b270c63489be8067025c01a83ff18e632c42e48519077213e44878703067e04740628247022a00cc38c4059892a01a42678041055e000c02c82a1014207dc046877b0eb2084430e8c3a811b0a840e0808d067e12943e78ae11ad6112414782e4811b0ffc0478b8707cd01a627f8501042d01661578003001601040e08067092a0ffc267805700b201a43aa808d16ce0e5c017406982560c24151829503be2d54017405987fe34dc02c8b67005d015e1578003001601040e08067099e35c445e87210e121c2c34986f9025a01a408c83090eaa17bc0468333067e015c217408d8ef60ffc32385fb0a22342c06f83e706a612d408e8ac108f101a600588bd0b6a35c439087090d2604b46f388c680b334dc63983ff00d207cc04783a9023e0234092894f00b20f9a047c353021a13e42e4406987fe033c04983e70ebe0ea2033ccdf094a0c2410a8a8080ab04d438440418082002c0e182af00061b9c0648a6302a6271c30085910f8a26f42d283e105a211043ad82a5040207cc249800f13c10106020806700160abc00181c307aa298c02a805d08ca04e202ac2af000601041ea8bb704aa0a845c7800b0386298c26780670f9e01a404780550fcd0106033800b0386007c6b4822b008202643df8135988e1a4c0a381350289019e03380e900160abc001814b032a298c232813902aa32ec11d82430afe314c3bb869d120e12f43a9892a82ab0abc001800b00ce052c0ca8a6308ca04e407484f70e12311c3498147028a15fc45388af1a3a22820a2c8b10e26242a09acc690ca60c6c483408f855e) (ReplayFast.packedGroup 6 0x143c88029001e00bc016804503ae2e9462988af00de31f46b3806a805b003c00c810f000a2b34101823d115e005c6d18403088e136c0028acd0f4a080c11e823f00de019401683a301350116462862f113100be44d862f11b100b63d28203047a2fb40168427074208fa00ec00f000200640878043003e00740de889f0c5e23ea00ec019021e010c00f800f005e007449e862f008306f4456402f8032043c021801f001e06f401784e30c5e2422017c8a5115e01bc68a88a0803b06f400c810f0086007c007801d005e014445288af11361c2c25f81a1062232340c0402f800a18bc49088d9159a12fc2d080bd118a0104646832a803b001400c810f0086007c007824f003a2294457808b097e2dfc131401d800a18bc21b8920801f1a5c0008005003201143c888db032623f4007890b003a127402e8940803b0074017400f8032001408780450f22236c49f80010052137447e8057003e01ec25e892d0b222504077800f118e024c2c58ae3091e2efc2f782e702760572007c203047a003c03c8a6c80f700640878057003e0014022879111b6000447e83110052137427a802f0e121c2c1808c47191a1b0c03d800f89a2080c11e823f02ae014c298861d0b1a1464007839b07420a54041c58f09f1015e00280450f2224fc000802911fa111c4a084831b461c3c38680570e6219ac4638dbb0d2a1fea03dc8c703ae099413380af0b32073c6a3813b0fe2250202bc70f0e621c24623800509ba080c11f81570ada31ac36240458032043c021801f124612fc26e84f50e121c2c34184bf008a250200cc1c100620704002823910560064414805700da208c40a8043037a20444138c450b8214ac6e880e91506126c3a687510ea630140b086c30cda1b4c1fb84f7069a20745df8ae30276142c2f78de300f6204a02bc8290043183441383591b45006641081bd097a20442958826800b001400c8021037a23bc26d81bf010601b4043401980ae001444188eb09820062043c8c91c0a220a041c817000b00143d78057000a00840df831f1b2a13ea01ac0351279015e0de8020800b015c44b8021000a236c7038082800b00840df825b00ae24fc4a08897105600140364083837e20aa025c04b12f100fe0418003112e248c41584d9007d020e26084bf12d1015e3d8802180422274041802100ae0c7c0e0887d098213ea041c8b10043020c01080570382220c260852b11d5020e4778021829e008444b81c100ad01be24188ae808313740204067898212f44b7405780ce015c03787af113901be02b88b080cf204402bc06711d6015c62988ef00cf015c3d7893f00ae10b434d866d01da137427e849b1689015e40b8021105501460338da31355012e346826a806b224c01a8928808b064c26b80ef005e020c1d982ff060a114432c402b8ff615d401585d88067075c63e806b1ace2e92018c0011031009e6fd897913f1006622380328027034c2d88c64800700c404e84dd0086000c0448935126224cc25f83210a4e1c24387840107be311c349873111a6183c16b810b1206080c45f4003813a006400e8013097e000c04f4019813a012c4a080451246027426e893f0a4e1c34335870f0e621c2c34687090d06120c25f800111fa1e6c01881c10032021c44b8149182a06943e88049004e04f405988c70cce015a025c04b0062027400587090d760112018c03100860142018c031013a0284025c1c101fd00c604e804b006101160e08044806312fc477803111d9011607f80a100de250444a88d9008a0592050c92300622482037c4831b0e1c24349872f112e01bc46d409f921606844844045808a01ba04ec1bf116206fc45280431152135c45685270e161c243418693097e0352028c9350086239c49880510111024e46388db18fa2502048c483112900ce47788ed02de00ca047c3f101ea03cc367866708a61784208408d843e092a045c19503990226021891a810f06640f1408389ae06c203bc32f0e1501d62c8833d07fe076c2c383ae80e70c4c039405f85660ac402f405b8d26311c0c983110c8a0c846d58dc11c2627bc2bf872f0392182430585b700b603ac0b886870cba1c5c05b81d880e712f40a1807189ba03f4279406f89ba12fc0f8406b83ae2e9a034c5f5081e04fc334406789ae149a02ec31106320a7c179871315a21a6405786c3060e073c12e82b880b3080c36340418e9a1a64385804109e501562b9805480af15d417b86410c86184401583250b36175202ac4c109ba13cc385868d010e04f46ba80b1017e1c34335870f0e620c6449282f30fae016c4ac86410ff2198c2f985f10c2600ac37b859d0ba9012607a816904d901163458c470d26010622689ee807f1eac27a4033890600ca01cce03034500d64bc868d0e16121c250849880671704081403186420682017c0ef0fad008e26e898e800705ac492400180020abc0118002803b0c8404740138086036c48d400b89ae03da000c2af00060004021800b005e35a400981c101fe13d40218d690e121c2c34680330576248c44b832711b5004e01782a10002010c00582af000606740e183d5031e2edc115849104aa13dc38486fd003a12dc0cd835f02c2181c07083d9039e208467c8013154d007626982a1003a144c3aa80310bfe17ec6708cfd020900be0008043001635a401781c1006a))) (q (ReplayFast.packedGroup 6 0x133c1ff833d15c6025c09b80830ef5001e00c80050006004c2608017037e006c00a8313003a11ec00380ab0a56008e489848b1279001e2c88007177e2b8c03a85f903be066409881330a920b9c1a980dc803b13045f58bbf00ee310200bc0190036004c00b89351a7213040df852b1151005e2238483037e009c69c80a5115d0056260800f048606fc65d852b0069004e007801b003200540018005002622041888591112e133c4498017112a008c56685c11baa21fc0fc873918f9006600d80250052130400c802100da00e426d806d006e104c01984cf098211ec002801d032e13ac25d83b9077613d4385868d182a04ec083843f0686057c3ba86650a2a13c42b28db28043120c04c8da912110066189824317d6009c00c806d004100a6007809100da00ac4408311002f02440fd8897002a221c44a829f1b260bcc245874d002e2222012c01b08f6009426d802900da00bc01984cf006e00e42c8802c8073003c0634037904638142b440338086208c70288d2805f00a400d847b001e0054265802b0b2207ec016c413003a065c0bf84eb097633941dc861d090900ae021888e8053009426d801b001e00142238483162622543d68e051242007c46c4025803600bc1218beb004a0c4c013801900431364260802900422efa014c8231c0a27f2013c4831281008609d8038803700b4260802909b613cc385868d182a04ec4bc870f0e621c24349831303221914013802100360014019831b053e1bec36685b5049236440154033837e2282016c01b004e008a014c01b004e06fc4584027804e00b426e819309820c4c039807109e6050409e80290e1100b600d80270042000c0028013001e221c440831105c22252013c021003613740018005002600bc260831300e601c4279813b0e12242c3cd88db125a311c36a8935177e250448b8055127d008600d802109b6009c0c884c1062613cc384870b0d1a25e460a8141027a00a409d870f0e621a4c0df802b8006229c45788ad010a22a45df88a30b822b22014c693188e1914190857f13de379c28281c9011d008e0078022804f006c010800f000a000c0098881037e224c43e8acd112a21fc2ba82f703ae013a011c1bf10f90086014801b005e009c002800300260c4c260893517c222c4011807109e604ec384870d177e311c3358941122e24fc2b980210ff618ec0c188c6804304ec26785ef056e008464a4029803600bc001800500260c4c26082d3021e0a0422384d7084224fc3cd88db037e1c24385870f0e1a22c4623868d0e6219ac03881a5028204f4058894100921fe432e802b0d52231c03f81fd0406055c38d82990246047c57e4027800a00a4496893500e62f8445840218c9a14dc1eb8ba48037009c26d801b0042130427987090e161a4c34681a5015e00f470587ad007600140368c65096616c447f4021801e221c44a8d8f1b25006e013801b0066130401087ad09b6382c26084f30e121a0c34984cb001e00dc0e2803f11a6104c1ea802d038500fe04288d8806f1304002800f00da007c490891f0b82098a010c82909b613cc38486830996209c2958811032e00844118413005900ce00d802709b6132c0078895112613dc38486930d0602144478413003a065c016c4eb14ce12ec07483b10b820fea013c02f005a009c007806d0842026401f890b12821c3463182f3030900b60178025004f130441580d111b500960078005007e007e2d881c3032e093c632830f01b2032c1538665008e009200dc02709b6007c0168033001e00dc25e895b0636045c00d84f6806f009c00f802d09b600cc00788871c262252016c02d009610840548708805b003c27b87090d2612cc443401f804e136c00f802d006701b400784c109e61c2c3468c1512f21ff470588d0805b003c138801f004e00b403684db001e2234440888f038a225426d84f30e1a19ac38586f9191a1c24349800f000a17d4034805b0ff621f40bb887e805b003c407401f888e009c26d801f0066012c4108e0b005a2342019c00f04e2007c223802d001e009c407800f111a136c279870d0cd61c2c64687090d26111c00781c5112a039c44081a102b617d431f863b06220c042e9805f04cd00b60078005049e318c7078c4f15f618644ec8df2804f009c346870b09ed009e016802f00da003c0338027105500be0078896805b003c44b8029809624b200fc043092200da00ec00f03850066007803e802f1b0c5df82bd15c5003e00e8017003e241c0078019127a364c3a9869d0e26010200fc041127a00143c888d7000223e40078acd1186075c17b800111f2001400c810f0f22235c1888029001e18bc5d2801f005a101c5718bbf19ee17bc09d81130d3100b600c812f001d005e0de8017003a00640078001005a314c44f402d800a006400087910052003c3228c53115e228444d831b0c1e0a7c1798d930622170463d83df17b21d3424f8c7318de0c1c12f8bac802f000400b8045037a227a00bc01d037a0064087802d003e005c00c800f000a1e440178001005200cc2c88c53115e226417b8c7d0b821ce45ec4033800200143c88029008a22bc44c8cbb0065011600c8c53001d00be629889a802f00140008019021e1e44014800f159a080c11e823f00a601e400b8531018603a40318cc30a4201f404d8cbb07421a02016c0190002) (q (ReplayFast.packedGroup 5 0x9a000c1bd00120abc0008011000e13240118313032200a401280270c8a0c6c403874d000600d414f80070b62069c1798020800700040148025100e1d443988009053e0c6c0de8023062619140c8874d060e1b0c2e080070bae166412f879f004217bc6ec4001800a132c0de80010016065c0018027082613ac00684bb00660ec43514005837a00940008023000a000c018802d12f2009c006868b09ca2ccc01940118042008c01480310fb600b2001c003006a00ac0038011099e0004016800b004a008401380390c1a17046348c6d0e9a1d442b685750e6200642eb85990c9a17bc02c86c3004e191401580210c1a0c44014862306360a7c6ec8ac31b2d000e01580070022133c00085b1005a009401380210b821914009815b037a1d3401181910626000c014831b053e0bcc0d34003800e009c01080250b82056c3a887310cda1af40008013037a002c169801f00660c7c0014013801600dc629802480230004002400d801a299a007c00100150036008800113b2004c65c800d003e0f6c42d82b5042200f414a400d802200044ec8013061e0a7401f8bb70076006c000803f13b200440098bb7001e0034148808d0031004e1848aec801b00045db8cb9061e0a5414e82110019003e6ea84cf000d003601a803b038606bc003877b002a13844cf859114fa046c0078017001a18a4009401b800234dc575829504222d545b4852f0f3e193407184cb133e220400d802f0c52007201fc001040600fc18482a7052a070c544855f020219940408219066231c42e4858d0b2a025411e804d0ece321c003403f8002276425b403d85221c6c178403b805a006417b8020802b16ac3d3400f801e06f400a4005800a002a008c01107a900e601980270c4a00d2004c005005900060008008806f0004455403580022352019c00111d100c60008926805f00044f5402d800223da015c001125d00a60008904804f000449d4025800224da011c001112100860008938803b00044fb401b8002280200cc0011181005e00089d2802b00044c240138002276a007c0011295003600089e280170004412400780020032002c0010171000e26f85c501e223cc40685d7050e31842ec824d07fa16fc28e85a300c21ca468f4001800200140df8007000623e444f80a50025001600384db0026000c00b80051c0a232a002c017000e136c00984c10006003c002806d0016007c2d8802104de319427983ed015e07aa005c4c10006002c47888fb0e1602ec00a4017800600c200ac68d05360682009c003001e2212003c8fd0007006c00c8003002600541898005002e06fc00e8007004a02ac0528022804b) (ReplayFast.packedGroup 0 0x1e0094000803718a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23226 : (runProg 6 (evenMask 217) (s23226,get4 s23226 0) p23226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h64 h76 h80 h88 h94 h96 h103 h112 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have good : Claims4 f s23226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4672 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R Z5500 u112 112) u124 124),Z960,Z960⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z7671 u24 24) u88 88),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z163 u12 12),(R (R Z4906 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,Z6066,Z1148,Z1148⟩,Z2247,Z3413⟩,⟨⟨Z343,(R (R Z4995 u12 12) u76 76),Z343,Z343⟩,⟨(R u29 Z1474 29),Z6812,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2507 113),Z3733⟩,⟨⟨Z558,Z5196,Z558,Z558⟩,⟨Z1847,(R Z7324 u40 40),Z1847,Z1847⟩,Z2664,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4744 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R (R Z5580 u112 112) u127 127),Z991,Z991⟩,⟨Z2136,(R Z7741 u40 40),Z2136,Z2136⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z193 u76 76),(R (R Z4925 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1281 93),Z6362,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2302 45),Z3489⟩,⟨⟨Z386,(R (R (R Z5026 u12 12) u76 76) u124 124),Z386,Z386⟩,⟨(R u29 Z1569 29),Z6850,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2525 49),Z3797⟩,⟨⟨(R Z693 u16 16),(R Z5254 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1863,Z7495,Z1863,Z1863⟩,Z2750,Z4124⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4790,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5768,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2186,(R Z3077 u64 64)⟩,⟨⟨Z267,(R (R (R Z4947 u12 12) u76 76) u112 112),Z267,Z267⟩,⟨Z1341,(R (R Z6482 u24 24) u88 88),Z1341,Z1341⟩,(R u45 Z2333 45),Z3563⟩,⟨⟨Z476,(R (R (R (R Z5055 u12 12) u76 76) u124 124) u127 127),Z476,Z476⟩,⟨Z1752,(R (R Z7095 u24 24) u88 88),Z1752,Z1752⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R u96 (R u80 Z817 80) 96),(R (R Z5309 u120 120) u127 127),(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨Z1924,(R (R Z7576 u24 24) u88 88),Z1924,Z1924⟩,(R u39 Z2795 39),Z4228⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,(R (R (R Z5863 u112 112) u120 120) u124 124),Z1113,Z1113⟩,Z2224,Z3324⟩,⟨⟨Z296,(R (R Z4969 u12 12) u76 76),Z296,Z296⟩,⟨Z1382,Z6694,Z1382,Z1382⟩,(R u45 Z2394 45),Z3642⟩,⟨⟨Z512,(R Z5137 u127 127),Z512,Z512⟩,⟨Z1815,(R Z7148 u40 40),Z1815,Z1815⟩,(R u113 Z2613 113),Z3992⟩,⟨⟨Z921,(R (R Z5408 u112 112) u120 120),Z921,Z921⟩,⟨Z1969,(R (R (R Z7644 u24 24) u40 40) u88 88),Z1969,Z1969⟩,(R u49 Z2907 49),(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4712 u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5525,Z970,Z970⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7689 u40 40) u92 92),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3000⟩,⟨⟨(R Z167 u12 12),(R (R Z4911 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1172 u24 24),Z6094,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2256,Z3427⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4999 u12 12) u76 76) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1493 93),(R (R (R Z6821 u24 24) u40 40) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2512 113),Z3758⟩,⟨⟨(R Z562 u76 76),(R Z5205 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1851,(R (R (R Z7335 u24 24) u40 40) u88 88),Z1851,Z1851⟩,(R Z2677 u120 120),(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,Z5592,Z998,Z998⟩,⟨Z2152,(R Z7769 u40 40),Z2152,Z2152⟩,Z3054⟩,⟨⟨(R u65 Z232 65),(R (R Z4931 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z6434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2314 109),Z3500⟩,⟨⟨(R u80 Z397 80),(R (R (R Z5038 u12 12) u76 76) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2530 49),Z3817⟩,⟨⟨(R u80 Z710 80),Z5279,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1867,(R (R Z7506 u24 24) u88 88),Z1867,Z1867⟩,Z2770,Z4152⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4812 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5801 u127 127),Z1042,Z1042⟩,Z2197,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z282,(R (R Z4952 u12 12) u76 76),Z282,Z282⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6518 u92 92),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u109 Z2360 109),Z3581⟩,⟨⟨Z491,Z5081,Z491,Z491⟩,⟨Z1762,(R (R Z7109 u24 24) u88 88),Z1762,Z1762⟩,(R u49 Z2578 49),Z3880⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5326 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1948 u40 40),(R Z7605 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4254⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4864 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),(R (R Z5907 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2233,Z3328⟩,⟨⟨Z300,(R (R (R Z4974 u12 12) u76 76) u112 112),Z300,Z300⟩,⟨Z1406,Z6766,Z1406,Z1406⟩,(R u45 Z2398 45),Z3651⟩,⟨⟨Z530,(R Z5164 u127 127),Z530,Z530⟩,⟨Z1821,(R (R Z7215 u24 24) u88 88),Z1821,Z1821⟩,(R u113 Z2617 113),Z4012⟩,⟨⟨Z926,Z5436,Z926,Z926⟩,⟨Z1974,(R (R Z7653 u24 24) u88 88),Z1974,Z1974⟩,(R u113 Z2934 113),(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5531 u127 127),Z980,Z980⟩,⟨Z2107,(R (R Z7709 u40 40) u92 92),Z2107,Z2107⟩,Z3007⟩,⟨⟨Z179,(R (R (R Z4916 u12 12) u76 76) u112 112),Z179,Z179⟩,⟨Z1193,(R (R Z6186 u24 24) u88 88),Z1193,Z1193⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3455⟩,⟨⟨Z354,(R (R (R Z5016 u12 12) u76 76) u112 112),Z354,Z354⟩,⟨(R u29 Z1505 29),(R Z6832 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5230 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1855,(R (R Z7339 u24 24) u88 88),Z1855,Z1855⟩,(R u113 Z2713 113),(R (R (R Z4103 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z5651 u124 124) u127 127),Z1005,Z1005⟩,⟨Z2162,(R Z7797 u40 40),Z2162,Z2162⟩,Z3062⟩,⟨⟨Z255,(R (R (R Z4936 u12 12) u76 76) u127 127),Z255,Z255⟩,⟨Z1321,(R (R (R Z6451 u24 24) u88 88) u92 92),Z1321,Z1321⟩,(R u109 Z2319 109),Z3527⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5043 u12 12) u76 76) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6976 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2550 113),Z3829⟩,⟨⟨(R Z746 u16 16),(R Z5297 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1871,(R Z7516 u92 92),Z1871,Z1871⟩,(R u126 Z2780 126),(R Z4180 u124 124)⟩⟩,⟨⟨⟨Z88,Z4819,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z5811 u120 120) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2204,(R Z3233 u64 64)⟩,⟨⟨Z288,(R (R Z4959 u12 12) u76 76),Z288,Z288⟩,⟨(R (R Z1359 u92 92) u94 94),Z6578,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u109 Z2364 109),Z3596⟩,⟨⟨Z503,Z5108,Z503,Z503⟩,⟨Z1789,(R (R Z7114 u24 24) u88 88),Z1789,Z1789⟩,(R u49 Z2589 49),Z3884⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5346,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,(R (R (R (R Z7635 u24 24) u40 40) u88 88) u92 92),Z1956,Z1956⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4875 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z6030,Z1128,Z1128⟩,Z2237,Z3341⟩,⟨⟨(R u39 Z310 39),(R (R Z4982 u12 12) u76 76),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z6795 u92 92),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R (R Z2457 u16 16) u40 40),Z3675⟩,⟨⟨(R Z536 u12 12),(R Z5179 u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1828,(R (R Z7240 u40 40) u92 92),Z1828,Z1828⟩,Z2639,(R Z4040 u124 124)⟩,⟨⟨Z931,(R Z5453 u127 127),Z931,Z931⟩,⟨(R u39 Z1993 39),(R (R (R Z7662 u24 24) u40 40) u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2950,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4738 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R Z5573 u120 120),Z985,Z985⟩,⟨(R u109 Z2121 109),(R Z7730 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3023⟩,⟨⟨(R Z188 u76 76),(R (R Z4921 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z6262 u40 40),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u45 Z2298 45),Z3462⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5022 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1565 29),Z6841,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2521 113),Z3773⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5248,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1859,Z7377,Z1859,Z1859⟩,Z2734,(R (R (R Z4112 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4780 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z5697 u127 127),Z1025,Z1025⟩,⟨Z2182,(R Z7805 u40 40),Z2182,Z2182⟩,Z3072⟩,⟨⟨Z261,(R (R Z4940 u12 12) u76 76),Z261,Z261⟩,⟨Z1328,(R (R Z6466 u24 24) u88 88),Z1328,Z1328⟩,(R u109 Z2326 109),Z3536⟩,⟨⟨Z455,(R (R (R (R Z5048 u12 12) u76 76) u112 112) u124 124),Z455,Z455⟩,⟨Z1736,(R Z7045 u40 40),Z1736,Z1736⟩,(R u113 Z2554 113),Z3850⟩,⟨⟨(R u80 Z759 80),(R (R Z5303 u112 112) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u109 Z1905 109),(R (R (R Z7570 u24 24) u40 40) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u39 Z2790 39),Z4196⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z5849 u120 120) u127 127),Z1091,Z1091⟩,Z2218,Z3317⟩,⟨⟨Z292,(R (R (R Z4963 u12 12) u76 76) u124 124),Z292,Z292⟩,⟨Z1370,(R Z6606 u40 40),Z1370,Z1370⟩,(R u45 (R u39 Z2384 39) 45),Z3633⟩,⟨⟨(R Z507 u76 76),Z5120,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1811,(R Z7129 u40 40),Z1811,Z1811⟩,(R u113 Z2603 113),Z3980⟩,⟨⟨Z901,(R Z5377 u112 112),Z901,Z901⟩,⟨Z1963,(R (R (R Z7639 u24 24) u88 88) u92 92),Z1963,Z1963⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z4324⟩⟩,⟨⟨⟨Z141,(R (R Z4900 u120 120) u127 127),Z141,Z141⟩,⟨(R (R Z1143 u88 88) u94 94),Z6050,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2241,Z3359⟩,⟨⟨Z329,(R (R (R Z4987 u12 12) u76 76) u120 120),Z329,Z329⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z6807 u92 92),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3708⟩,⟨⟨Z554,(R (R Z5184 u112 112) u124 124),Z554,Z554⟩,⟨Z1838,(R Z7270 u40 40),Z1838,Z1838⟩,Z2648,(R (R Z4055 u12 12) u76 76)⟩,⟨⟨Z936,(R Z5493 u127 127),Z936,Z936⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z7667 u24 24) u88 88),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u126 Z2978 126),(R Z4576 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4694 u112 112) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R (R Z5502 u112 112) u127 127),Z967,Z967⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z7674 u24 24) u88 88),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z2992⟩,⟨⟨Z164,(R (R Z4907 u12 12) u76 76),Z164,Z164⟩,⟨Z1167,(R Z6070 u40 40),Z1167,Z1167⟩,Z2248,Z3417⟩,⟨⟨Z347,(R (R Z4996 u12 12) u76 76),Z347,Z347⟩,⟨(R u29 Z1475 29),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨(R Z559 u76 76),Z5198,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1848,(R (R (R Z7332 u24 24) u88 88) u92 92),Z1848,Z1848⟩,Z2670,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4745 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R (R Z5581 u120 120) u124 124),Z992,Z992⟩,⟨Z2145,(R Z7742 u40 40),Z2145,Z2145⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z4927 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z6402 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2303 45),Z3495⟩,⟨⟨(R u80 Z388 80),(R (R (R Z5028 u12 12) u76 76) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6856 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2526 49),Z3799⟩,⟨⟨(R Z694 u16 16),(R Z5257 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1864,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1864,Z1864⟩,(R Z2759 u62 62),Z4126⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4792,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),(R (R Z5779 u112 112) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2187,(R Z3078 u64 64)⟩,⟨⟨Z276,(R (R (R Z4948 u12 12) u76 76) u120 120),Z276,Z276⟩,⟨Z1342,(R (R Z6485 u24 24) u88 88),Z1342,Z1342⟩,(R u45 Z2334 45),Z3564⟩,⟨⟨Z478,Z5066,Z478,Z478⟩,⟨Z1756,(R Z7099 u40 40),Z1756,Z1756⟩,Z2575,Z3866⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R Z5311 u124 124) u127 127),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨Z1943,(R Z7581 u92 92),Z1943,Z1943⟩,Z2796,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4845 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R (R Z5865 u112 112) u120 120) u127 127),Z1114,Z1114⟩,Z2225,Z3325⟩,⟨⟨Z297,(R (R Z4970 u12 12) u76 76),Z297,Z297⟩,⟨Z1400,(R (R Z6736 u24 24) u88 88),Z1400,Z1400⟩,(R u45 Z2395 45),Z3644⟩,⟨⟨Z524,Z5150,Z524,Z524⟩,⟨(R Z1817 u103 103),(R Z7149 u40 40),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2614 113),Z3996⟩,⟨⟨Z922,(R (R Z5409 u112 112) u124 124),Z922,Z922⟩,⟨Z1971,(R (R Z7645 u24 24) u88 88),Z1971,Z1971⟩,(R u113 Z2921 113),(R Z4360 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4720 u120 120) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z5526,Z971,Z971⟩,⟨Z2083,(R (R Z7705 u40 40) u92 92),Z2083,Z2083⟩,Z3004⟩,⟨⟨Z173,(R (R Z4912 u12 12) u76 76),Z173,Z173⟩,⟨(R Z1173 u24 24),Z6114,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2259,Z3451⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5001 u12 12) u76 76) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1494 93),(R (R Z6822 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2513 113),Z3759⟩,⟨⟨(R Z563 u76 76),(R Z5207 u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1852,(R (R Z7336 u24 24) u88 88),Z1852,Z1852⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R Z5595 u124 124),Z999,Z999⟩,⟨Z2156,(R Z7770 u40 40),Z2156,Z2156⟩,Z3056⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z6442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2315 109),Z3503⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5039 u12 12) u76 76) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6973 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2531 49),Z3823⟩,⟨⟨(R u80 Z712 80),(R Z5282 u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1868,(R (R Z7508 u24 24) u88 88),Z1868,Z1868⟩,(R u126 Z2777 126),Z4156⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4814,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R Z5804 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2198,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z283,(R (R Z4953 u12 12) u76 76),Z283,Z283⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6538 u40 40),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u126 (R u109 Z2361 109) 126),Z3585⟩,⟨⟨Z492,(R Z5083 u112 112),Z492,Z492⟩,⟨Z1763,(R (R (R Z7110 u24 24) u40 40) u88 88),Z1763,Z1763⟩,(R u49 Z2579 49),Z3881⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5330,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1951,(R Z7608 u40 40),Z1951,Z1951⟩,(R (R Z2835 u120 120) u127 127),Z4260⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4867 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z5947,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2234,Z3333⟩,⟨⟨Z302,(R (R (R Z4975 u12 12) u76 76) u120 120),Z302,Z302⟩,⟨(R (R Z1407 u92 92) u95 95),Z6770,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u109 Z2421 109),Z3652⟩,⟨⟨Z531,(R Z5174 u120 120),Z531,Z531⟩,⟨Z1822,(R Z7219 u40 40),Z1822,Z1822⟩,Z2626,Z4016⟩,⟨⟨Z927,(R Z5438 u112 112),Z927,Z927⟩,⟨Z1975,(R (R Z7654 u24 24) u88 88),Z1975,Z1975⟩,(R u113 Z2939 113),(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4735 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,(R Z5556 u124 124),Z981,Z981⟩,⟨(R u109 Z2110 109),(R (R Z7710 u40 40) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3008⟩,⟨⟨Z180,(R (R (R Z4917 u12 12) u76 76) u120 120),Z180,Z180⟩,⟨(R (R Z1195 u88 88) u95 95),Z6242,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3456⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z5017 u12 12) u76 76) u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1506 29),(R Z6833 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5231 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1856,(R (R Z7340 u24 24) u88 88),Z1856,Z1856⟩,(R u113 Z2714 113),(R (R (R Z4104 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4772,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z5674,Z1009,Z1009⟩,⟨Z2176,(R Z7799 u40 40),Z2176,Z2176⟩,Z3066⟩,⟨⟨Z256,(R (R Z4937 u12 12) u76 76),Z256,Z256⟩,⟨Z1322,(R (R Z6454 u24 24) u88 88),Z1322,Z1322⟩,(R u109 Z2321 109),Z3528⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,(R (R Z6977 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2551 113),Z3830⟩,⟨⟨(R Z747 u16 16),(R Z5299 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2783 u120 120),(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4822 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z5813 u120 120) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2205,(R Z3234 u64 64)⟩,⟨⟨Z289,(R (R Z4960 u12 12) u76 76),Z289,Z289⟩,⟨Z1360,Z6594,Z1360,Z1360⟩,(R u126 (R u109 Z2365 109) 126),Z3613⟩,⟨⟨Z504,Z5109,Z504,Z504⟩,⟨Z1799,(R (R Z7115 u24 24) u88 88),Z1799,Z1799⟩,(R u49 Z2590 49),Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1960,(R (R (R Z7636 u24 24) u88 88) u92 92),Z1960,Z1960⟩,Z2841,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4885 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,Z6034,Z1131,Z1131⟩,Z2238,Z3351⟩,⟨⟨(R u39 Z315 39),(R (R Z4984 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1417,Z6799,Z1417,Z1417⟩,(R (R Z2458 u16 16) u64 64),Z3680⟩,⟨⟨(R Z537 u12 12),(R Z5180 u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1832,(R Z7265 u40 40),Z1832,Z1832⟩,Z2645,(R Z4048 u127 127)⟩,⟨⟨Z932,(R Z5476 u112 112),Z932,Z932⟩,⟨(R u39 Z1995 39),(R (R (R Z7663 u24 24) u40 40) u88 88),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z2961,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4739 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R Z5574 u124 124),Z986,Z986⟩,⟨(R u109 Z2122 109),(R Z7733 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3041⟩,⟨⟨(R Z189 u76 76),(R (R Z4922 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1200 u95 95),Z6270,(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u45 Z2299 45),Z3464⟩,⟨⟨Z380,(R (R Z5023 u12 12) u76 76),Z380,Z380⟩,⟨(R u29 Z1566 29),Z6842,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2522,Z3774⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5251,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1860,(R (R Z7489 u24 24) u88 88),Z1860,Z1860⟩,Z2737,(R (R (R Z4117 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4781 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,(R (R Z5698 u112 112) u120 120),Z1031,Z1031⟩,⟨Z2183,(R Z7806 u40 40),Z2183,Z2183⟩,(R Z3073 u64 64)⟩,⟨⟨Z262,(R (R Z4942 u12 12) u76 76),Z262,Z262⟩,⟨Z1329,(R (R Z6470 u24 24) u88 88),Z1329,Z1329⟩,(R (R u109 Z2328 109) u125 125),Z3538⟩,⟨⟨Z459,(R (R (R (R Z5050 u12 12) u76 76) u112 112) u127 127),Z459,Z459⟩,⟨Z1737,(R (R Z7056 u24 24) u88 88),Z1737,Z1737⟩,(R u113 Z2555 113),Z3857⟩,⟨⟨(R Z776 u95 95),(R (R Z5304 u112 112) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u109 Z1906 109),(R (R Z7571 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2791,Z4200⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4831,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z5851 u124 124) u127 127),Z1095,Z1095⟩,Z2219,Z3318⟩,⟨⟨Z293,(R (R (R Z4965 u12 12) u76 76) u127 127),Z293,Z293⟩,⟨Z1374,Z6646,Z1374,Z1374⟩,(R u45 Z2385 45),Z3637⟩,⟨⟨(R Z508 u76 76),Z5131,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1812 u103 103),(R Z7137 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2604 113),Z3984⟩,⟨⟨Z906,(R Z5398 u112 112),Z906,Z906⟩,⟨Z1964,(R (R (R Z7640 u24 24) u88 88) u92 92),Z1964,Z1964⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4332⟩⟩,⟨⟨⟨Z147,(R (R Z4902 u124 124) u127 127),Z147,Z147⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z6054 u24 24) u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,Z2242,Z3393⟩,⟨⟨Z332,(R (R (R Z4988 u12 12) u76 76) u124 124),Z332,Z332⟩,⟨(R u29 Z1468 29),Z6809,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2492 49),Z3715⟩,⟨⟨Z555,(R (R Z5186 u112 112) u127 127),Z555,Z555⟩,⟨(R Z1843 u40 40),(R (R Z7308 u24 24) u88 88),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z2650,(R (R Z4056 u12 12) u76 76)⟩,⟨⟨Z941,(R Z5496 u124 124),Z941,Z941⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7668 u24 24) u88 88),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u126 Z2979 126),(R Z4608 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4696 u112 112) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z968,(R (R Z5505 u120 120) u127 127),Z968,Z968⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z7676 u24 24) u88 88),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z165 u12 12),(R (R Z4908 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1170 u24 24),Z6074,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2253,Z3422⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4997 u12 12) u76 76) u112 112),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1476 29),(R (R Z6819 u24 24) u88 88),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2510 113),Z3738⟩,⟨⟨(R Z560 u76 76),(R Z5203 u112 112),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1849,(R (R Z7333 u24 24) u88 88),Z1849,Z1849⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4746 u12 12) u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (R Z5583 u120 120) u127 127),Z993,Z993⟩,⟨Z2150,(R Z7745 u40 40),Z2150,Z2150⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z4928 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z6414,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2312 45),Z3496⟩,⟨⟨(R u80 Z390 80),(R (R Z5036 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6857 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2528 49),Z3800⟩,⟨⟨(R Z695 u16 16),(R Z5273 u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1865,(R (R (R Z7504 u24 24) u40 40) u88 88),Z1865,Z1865⟩,(R u126 Z2768 126),Z4132⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4795 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5780 u112 112) u124 124),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,Z2188,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z277,(R (R (R Z4949 u12 12) u76 76) u124 124),Z277,Z277⟩,⟨Z1343,(R (R Z6486 u24 24) u88 88),Z1343,Z1343⟩,(R u45 Z2336 45),Z3566⟩,⟨⟨(R Z481 u12 12),(R Z5072 u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1759,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1759,Z1759⟩,(R u49 Z2576 49),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5321,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1945 u40 40),(R Z7582 u92 92),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u39 Z2797 39),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4848 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5867 u112 112) u124 124) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2230,Z3326⟩,⟨⟨Z298,(R (R Z4972 u12 12) u76 76),Z298,Z298⟩,⟨Z1401,(R Z6740 u40 40),Z1401,Z1401⟩,(R u45 (R u39 Z2396 39) 45),Z3647⟩,⟨⟨Z528,Z5158,Z528,Z528⟩,⟨Z1818,(R Z7150 u40 40),Z1818,Z1818⟩,(R u113 Z2615 113),Z4004⟩,⟨⟨Z923,Z5424,Z923,Z923⟩,⟨Z1972,(R (R Z7646 u24 24) u88 88),Z1972,Z1972⟩,(R u113 Z2928 113),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4728 u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R Z5527 u112 112),Z972,Z972⟩,⟨(R u45 Z2084 45),(R (R Z7706 u40 40) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3005⟩,⟨⟨Z174,(R (R Z4914 u12 12) u76 76),Z174,Z174⟩,⟨Z1186,(R (R Z6122 u24 24) u88 88),Z1186,Z1186⟩,(R Z2266 u12 12),Z3452⟩,⟨⟨(R Z352 u103 103),(R (R Z5014 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1496 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2514 113),Z3760⟩,⟨⟨Z564,Z5228,Z564,Z564⟩,⟨Z1853,(R (R Z7337 u24 24) u88 88),Z1853,Z1853⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R Z5640 u124 124),Z1003,Z1003⟩,⟨Z2159,(R Z7773 u40 40),Z2159,Z2159⟩,Z3060⟩,⟨⟨Z244,(R (R (R Z4933 u12 12) u76 76) u120 120),Z244,Z244⟩,⟨Z1304,(R (R (R Z6449 u24 24) u88 88) u92 92),Z1304,Z1304⟩,(R u109 Z2317 109),Z3505⟩,⟨⟨Z406,(R (R (R Z5041 u12 12) u76 76) u127 127),Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6974 u24 24) u40 40) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2532 49),Z3826⟩,⟨⟨(R Z722 u94 94),(R Z5284 u127 127),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1869,(R (R Z7510 u24 24) u88 88),Z1869,Z1869⟩,(R u126 Z2778 126),Z4164⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),(R Z5806 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2199,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z285,(R (R Z4954 u12 12) u76 76),Z285,Z285⟩,⟨(R (R Z1356 u92 92) u94 94),Z6562,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u109 Z2362 109),Z3589⟩,⟨⟨Z495,Z5096,Z495,Z495⟩,⟨Z1765,(R (R Z7111 u24 24) u88 88),Z1765,Z1765⟩,(R u49 Z2587 49),Z3882⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5333,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1953,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1953,Z1953⟩,(R (R Z2836 u103 103) u120 120),Z4274⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4869,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),(R (R Z5982 u24 24) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2235,Z3335⟩,⟨⟨Z308,(R (R (R Z4976 u12 12) u76 76) u124 124),Z308,Z308⟩,⟨(R (R Z1408 u92 92) u95 95),Z6793,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3656⟩,⟨⟨(R Z534 u12 12),(R Z5175 u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1826,(R (R (R Z7227 u24 24) u88 88) u92 92),Z1826,Z1826⟩,Z2628,Z4028⟩,⟨⟨Z928,Z5448,Z928,Z928⟩,⟨Z1976,(R (R (R Z7660 u24 24) u40 40) u88 88),Z1976,Z1976⟩,(R Z2942 u125 125),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4736 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,(R Z5568 u120 120),Z983,Z983⟩,⟨(R u109 Z2115 109),(R Z7715 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3009⟩,⟨⟨Z183,(R (R (R Z4918 u12 12) u76 76) u124 124),Z183,Z183⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z6246 u24 24) u88 88),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3458⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z5018 u12 12) u76 76) u124 124),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1508 29),Z6839,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2518 113),Z3764⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5234 u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1857,(R (R Z7341 u24 24) u88 88),Z1857,Z1857⟩,(R u113 Z2719 113),(R (R (R Z4107 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,(R Z5679 u127 127),Z1018,Z1018⟩,⟨Z2177,(R Z7800 u40 40),Z2177,Z2177⟩,Z3067⟩,⟨⟨Z258,(R (R Z4938 u12 12) u76 76),Z258,Z258⟩,⟨Z1323,(R (R Z6458 u24 24) u88 88),Z1323,Z1323⟩,(R u109 Z2322 109),Z3531⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1734,(R Z7009 u40 40),Z1734,Z1734⟩,(R u113 Z2552 113),Z3832⟩,⟨⟨(R Z748 u16 16),(R Z5300 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7568 u24 24) u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2787,Z4192⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4823 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z5815 u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2209,(R Z3235 u64 64)⟩,⟨⟨Z290,(R (R (R Z4961 u12 12) u76 76) u112 112),Z290,Z290⟩,⟨Z1368,(R Z6601 u40 40),Z1368,Z1368⟩,Z2382,Z3620⟩,⟨⟨Z505,(R Z5110 u112 112),Z505,Z505⟩,⟨Z1800,(R (R Z7116 u24 24) u88 88),Z1800,Z1800⟩,(R u49 Z2591 49),Z3886⟩,⟨⟨Z883,Z5357,Z883,Z883⟩,⟨Z1961,(R (R (R Z7637 u24 24) u88 88) u92 92),Z1961,Z1961⟩,(R (R Z2861 u40 40) u64 64),Z4316⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4888 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z6038,Z1140,Z1140⟩,Z2239,Z3352⟩,⟨⟨(R u39 Z318 39),(R (R Z4985 u12 12) u76 76),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1422,Z6800,Z1422,Z1422⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3684⟩,⟨⟨Z550,(R Z5182 u127 127),Z550,Z550⟩,⟨Z1833,(R Z7268 u40 40),Z1833,Z1833⟩,Z2646,(R (R Z4051 u12 12) u76 76)⟩,⟨⟨Z933,Z5488,Z933,Z933⟩,⟨(R u39 Z1996 39),(R (R (R Z7664 u24 24) u40 40) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2962,(R Z4500 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4741 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,(R Z5576 u127 127),Z988,Z988⟩,⟨(R u109 Z2128 109),Z7734,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3045⟩,⟨⟨(R Z191 u76 76),(R (R Z4923 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1254,Z6278,Z1254,Z1254⟩,(R u45 Z2300 45),Z3465⟩,⟨⟨(R u80 Z381 80),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1567 29),(R Z6848 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2523 49),Z3793⟩,⟨⟨Z671,Z5252,Z671,Z671⟩,⟨Z1861,(R Z7490 u92 92),Z1861,Z1861⟩,Z2738,(R (R (R Z4119 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4783 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5699 u112 112) u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2184,(R Z7812 u40 40),Z2184,Z2184⟩,(R Z3074 u64 64)⟩,⟨⟨Z263,(R (R Z4945 u12 12) u76 76),Z263,Z263⟩,⟨Z1330,(R (R Z6474 u24 24) u88 88),Z1330,Z1330⟩,(R u45 Z2330 45),Z3540⟩,⟨⟨Z465,(R (R (R (R Z5051 u12 12) u76 76) u120 120) u124 124),Z465,Z465⟩,⟨Z1749,(R Z7060 u40 40),Z1749,Z1749⟩,(R u113 Z2556 113),Z3858⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R (R Z5306 u112 112) u127 127),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u109 Z1917 109),(R (R Z7572 u24 24) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u39 Z2793 39),Z4208⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4834 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1101,(R (R Z5859 u120 120) u127 127),Z1101,Z1101⟩,Z2221,Z3319⟩,⟨⟨Z294,(R (R Z4966 u12 12) u76 76),Z294,Z294⟩,⟨Z1376,Z6666,Z1376,Z1376⟩,(R u45 Z2386 45),Z3639⟩,⟨⟨(R Z509 u76 76),(R Z5133 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1813 u103 103),(R Z7145 u40 40),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2605 113),Z3986⟩,⟨⟨Z907,(R Z5405 u124 124),Z907,Z907⟩,⟨Z1966,(R (R (R Z7641 u24 24) u88 88) u92 92),Z1966,Z1966⟩,Z2893,Z4334⟩⟩,⟨⟨⟨Z148,(R (R Z4904 u12 12) u76 76),Z148,Z148⟩,⟨(R Z1146 u94 94),(R Z6058 u92 92),(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2243,Z3395⟩,⟨⟨Z334,(R (R (R Z4990 u12 12) u76 76) u127 127),Z334,Z334⟩,⟨(R u29 Z1470 29),(R Z6810 u40 40),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3716⟩,⟨⟨Z556,(R (R Z5191 u124 124) u127 127),Z556,Z556⟩,⟨(R Z1844 u40 40),(R (R Z7320 u24 24) u88 88),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2651,(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z957,(R Z5498 u127 127),Z957,Z957⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z7669 u24 24) u88 88),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u126 Z2989 126),(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4708 u112 112) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,Z5509,Z969,Z969⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z7683 u24 24) u88 88),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z2999⟩,⟨⟨(R Z166 u12 12),(R (R Z4909 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1171 u24 24),Z6078,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2254,Z3424⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4998 u12 12) u76 76) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1483 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2511 113),Z3756⟩,⟨⟨(R Z561 u76 76),(R Z5204 u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1850,(R (R Z7334 u24 24) u88 88),Z1850,Z1850⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4747 u12 12) u76 76) u120 120),Z35,Z35⟩,⟨Z997,Z5589,Z997,Z997⟩,⟨Z2151,Z7748,Z2151,Z2151⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4930 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z6426,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2313 109),Z3498⟩,⟨⟨(R u80 Z394 80),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2529 49),Z3811⟩,⟨⟨(R u80 Z708 80),(R Z5276 u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1866,(R (R Z7505 u24 24) u88 88),Z1866,Z1866⟩,(R u126 Z2769 126),Z4140⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4798 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5798 u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2189,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z281,(R (R (R Z4951 u12 12) u76 76) u127 127),Z281,Z281⟩,⟨Z1353,(R (R Z6502 u40 40) u92 92),Z1353,Z1353⟩,(R u45 Z2338 45),Z3575⟩,⟨⟨(R Z483 u12 12),Z5073,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1761,(R (R Z7108 u24 24) u88 88),Z1761,Z1761⟩,(R u49 Z2577 49),Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5322 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1946 u40 40),(R Z7589 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u39 Z2807 39),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z5879,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2232,Z3327⟩,⟨⟨Z299,(R (R Z4973 u12 12) u76 76),Z299,Z299⟩,⟨Z1402,(R Z6756 u40 40),Z1402,Z1402⟩,(R u45 (R u39 Z2397 39) 45),Z3649⟩,⟨⟨Z529,(R Z5160 u112 112),Z529,Z529⟩,⟨Z1820,(R (R Z7176 u24 24) u88 88),Z1820,Z1820⟩,(R u113 Z2616 113),Z4010⟩,⟨⟨Z924,(R Z5430 u127 127),Z924,Z924⟩,⟨Z1973,(R (R (R Z7652 u24 24) u40 40) u88 88),Z1973,Z1973⟩,(R u113 Z2933 113),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4733 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z5529 u124 124),Z979,Z979⟩,⟨(R u45 Z2090 45),(R (R Z7708 u40 40) u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3006⟩,⟨⟨Z177,(R (R Z4915 u12 12) u76 76),Z177,Z177⟩,⟨Z1187,Z6142,Z1187,Z1187⟩,Z2270,Z3454⟩,⟨⟨Z353,(R (R Z5015 u12 12) u76 76),Z353,Z353⟩,⟨(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R Z6825 u24 24) u88 88),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125)⟩,(R u113 Z2515 113),Z3761⟩,⟨⟨Z618,Z5229,Z618,Z618⟩,⟨Z1854,(R (R Z7338 u24 24) u88 88),Z1854,Z1854⟩,(R u113 Z2708 113),(R (R (R Z4101 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4767 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R Z5642 u127 127),Z1004,Z1004⟩,⟨Z2160,Z7776,Z2160,Z2160⟩,Z3061⟩,⟨⟨Z247,(R (R (R Z4934 u12 12) u76 76) u124 124),Z247,Z247⟩,⟨Z1307,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1307,Z1307⟩,(R u109 Z2318 109),Z3506⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6975 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3827⟩,⟨⟨Z724,(R Z5295 u124 124),Z724,Z724⟩,⟨Z1870,(R Z7515 u92 92),Z1870,Z1870⟩,Z2779,(R Z4176 u120 120)⟩⟩,⟨⟨⟨Z87,Z4817,Z87,Z87⟩,⟨(R u93 Z1070 93),(R (R Z5810 u112 112) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2203,(R Z3232 u64 64)⟩,⟨⟨Z286,(R (R Z4957 u12 12) u76 76),Z286,Z286⟩,⟨(R Z1358 u94 94),(R Z6570 u40 40),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u126 (R u109 Z2363 109) 126),Z3591⟩,⟨⟨Z502,(R Z5097 u112 112),Z502,Z502⟩,⟨(R u39 Z1770 39),(R (R Z7112 u24 24) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2588 49),Z3883⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5345,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1954,(R (R (R Z7634 u24 24) u88 88) u92 92),Z1954,Z1954⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4278⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4872 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z5998 u40 40),Z1127,Z1127⟩,Z2236,Z3337⟩,⟨⟨(R u39 Z309 39),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z6794 u24 24) u88 88),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R (R Z2456 u40 40) u64 64),Z3672⟩,⟨⟨(R Z535 u12 12),(R Z5177 u127 127),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1827,(R (R Z7231 u24 24) u88 88),Z1827,Z1827⟩,Z2633,(R Z4036 u120 120)⟩,⟨⟨Z930,(R Z5449 u112 112),Z930,Z930⟩,⟨(R u39 Z1990 39),(R (R (R Z7661 u24 24) u40 40) u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2946,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4737 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z5571 u127 127),Z984,Z984⟩,⟨(R u109 Z2116 109),(R Z7716 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3018⟩,⟨⟨Z186,(R (R (R Z4920 u12 12) u76 76) u127 127),Z186,Z186⟩,⟨(R (R Z1198 u88 88) u95 95),Z6258,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R u45 Z2297 45),Z3460⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z5020 u12 12) u76 76) u127 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1564 29),(R Z6840 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2519 113),Z3767⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5241,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1858,(R Z7370 u40 40),Z1858,Z1858⟩,(R Z2731 u125 125),(R (R (R Z4108 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4777,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R Z5695 u124 124),Z1019,Z1019⟩,⟨Z2178,(R Z7801 u40 40),Z2178,Z2178⟩,Z3068⟩,⟨⟨Z259,(R (R Z4939 u12 12) u76 76),Z259,Z259⟩,⟨Z1327,(R (R (R Z6462 u24 24) u40 40) u88 88),Z1327,Z1327⟩,(R u109 Z2324 109),Z3534⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5047 u12 12) u76 76) u112 112) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1735,(R (R Z7041 u24 24) u88 88),Z1735,Z1735⟩,(R u113 Z2553 113),Z3848⟩,⟨⟨(R u80 Z755 80),(R Z5302 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7569 u24 24) u88 88),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2789,Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4825 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z5847 u120 120) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2212,Z3237⟩,⟨⟨Z291,(R (R (R Z4962 u12 12) u76 76) u120 120),Z291,Z291⟩,⟨Z1369,(R Z6603 u40 40),Z1369,Z1369⟩,(R u45 Z2383 45),Z3632⟩,⟨⟨(R Z506 u76 76),(R Z5114 u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1801,(R (R Z7120 u40 40) u92 92),Z1801,Z1801⟩,(R u113 Z2602 113),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z894,(R Z5358 u112 112),Z894,Z894⟩,⟨Z1962,(R (R (R Z7638 u24 24) u88 88) u92 92),Z1962,Z1962⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z4320⟩⟩,⟨⟨⟨Z139,(R (R Z4898 u120 120) u124 124),Z139,Z139⟩,⟨(R (R Z1142 u88 88) u94 94),Z6046,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,Z2240,Z3357⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1428,(R (R Z6806 u24 24) u88 88),Z1428,Z1428⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3706⟩,⟨⟨Z551,(R (R Z5183 u112 112) u120 120),Z551,Z551⟩,⟨Z1834,(R Z7269 u40 40),Z1834,Z1834⟩,Z2647,(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z934,(R Z5489 u112 112),Z934,Z934⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R (R Z7665 u24 24) u40 40) u88 88),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z2970,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4742 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R Z5577 u112 112) u120 120),Z989,Z989⟩,⟨Z2133,Z7735,Z2133,Z2133⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z192 u76 76),(R (R Z4924 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z6354 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2301 45),Z3488⟩,⟨⟨(R u80 Z384 80),(R (R (R Z5025 u12 12) u76 76) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1568 29),Z6849,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2524 49),Z3794⟩,⟨⟨(R Z692 u16 16),(R Z5253 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1862,Z7494,Z1862,Z1862⟩,Z2747,(R (R (R Z4120 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4785,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5701 u112 112) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2185,Z7830,Z2185,Z2185⟩,(R Z3075 u64 64)⟩,⟨⟨Z264,(R (R Z4946 u12 12) u76 76),Z264,Z264⟩,⟨Z1333,(R (R Z6478 u24 24) u88 88),Z1333,Z1333⟩,(R u45 Z2331 45),Z3542⟩,⟨⟨Z469,(R (R (R (R Z5053 u12 12) u76 76) u120 120) u127 127),Z469,Z469⟩,⟨Z1751,(R (R Z7083 u24 24) u88 88),Z1751,Z1751⟩,(R u113 Z2557 113),Z3860⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R (R Z5307 u120 120) u124 124),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R Z1920 u103 103),(R (R Z7574 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2794,Z4220⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4837 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1102,(R (R Z5861 u124 124) u127 127),Z1102,Z1102⟩,Z2222,Z3320⟩,⟨⟨Z295,(R (R Z4967 u12 12) u76 76),Z295,Z295⟩,⟨Z1380,Z6690,Z1380,Z1380⟩,(R u45 (R u39 Z2393 39) 45),Z3641⟩,⟨⟨(R Z511 u76 76),(R Z5135 u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1814 u103 103),(R Z7146 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2612 113),Z3988⟩,⟨⟨Z920,(R Z5407 u127 127),Z920,Z920⟩,⟨Z1967,(R (R Z7643 u24 24) u88 88),Z1967,Z1967⟩,(R u49 Z2895 49),Z4336⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4905 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6062,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,Z2245,Z3399⟩,⟨⟨Z340,(R (R Z4993 u12 12) u76 76),Z340,Z340⟩,⟨(R u29 Z1472 29),Z6811,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2506 113),Z3726⟩,⟨⟨Z557,Z5194,Z557,Z557⟩,⟨Z1845,Z7323,Z1845,Z1845⟩,Z2652,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z959,(R (R Z5499 u112 112) u120 120),Z959,Z959⟩,⟨Z2069,(R (R Z7670 u24 24) u88 88),Z2069,Z2069⟩,(R u126 Z2990 126),(R Z4620 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23226 ok23226)
