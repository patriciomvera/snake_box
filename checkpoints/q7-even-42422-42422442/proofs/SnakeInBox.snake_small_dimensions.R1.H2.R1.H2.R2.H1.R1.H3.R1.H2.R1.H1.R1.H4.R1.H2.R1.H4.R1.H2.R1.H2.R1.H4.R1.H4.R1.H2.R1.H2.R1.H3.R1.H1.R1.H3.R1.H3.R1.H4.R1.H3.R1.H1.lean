import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s37004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096333) (lf 109963377229896) (lf 7584096333) (lf 7584096333)) (node (lf 139104127639725) (lf 1130538762238869612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 89620667285532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 1080962877085319196) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 1130533257969762312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 6125057700878335901710) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 123158187999299) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 9372026940224896368670) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 891797948303196180) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902529118) (lf 9076861016248450646038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1315106069256880132) (lf 13423149128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047159881) (lf 100067101491244) (lf 7047159881) (lf 7047159881)) (node (lf 16443547813) (lf 1107976778201088038) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 8560262135479863541828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 15033172046) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 1144026468424073292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574799) (lf 7969669054559328321544) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789794827) (lf 95668787241006) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322647) (lf 1134992876326469660) (lf 135802505322647) (lf 135802505322647)) (node (lf 729173) (lf 1130500272888872972) (lf 729173) (lf 729173)) (node (lf 1135041812513849524) (lf 8560181040999756775438) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1261056275651919880) (lf 117660831105102) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1663171) (lf 109963243749448) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 891797948437413910) (lf 14967038111) (lf 14967038111)) (node (lf 16175079617) (lf 9076590807967389319204) (lf 16175079617) (lf 16175079617))) (node (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 105565331505198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 1107982275759226928) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 9003056061838852423768) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 1597632) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206597) (lf 9372081008709192351820) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762366017710) (lf 8707754990291166740488) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 105564659540012) (lf 1204243) (lf 1204243)) (node (lf 2056381) (lf 7822194193255813709854) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 698140415144149006) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 9002749779680795328532) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 121506572181645) (lf 12080873500) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 954873083440300104) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130500274499485732) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 9002983975657512042532) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402121) (lf 138550143057966) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315496973) (lf 9298077843139431333934) (lf 7315496973) (lf 7315496973)) (node (lf 132506789388457) (lf 1130522267014070342) (lf 132506789388457) (lf 132506789388457)) (lf 3424597))) (node (node (node (lf 4899020805) (lf 16912769148) (lf 4899020805) (lf 4899020805)) (node (lf 132503030833321) (lf 1080956280015552540) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 6125057699778824273932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966516703378) (lf 1135014320159031342) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953559213) (lf 1135007172259708958) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130531059349127182) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 8560027923010472411158) (lf 1024123) (lf 1024123))) (node (node (lf 15033680028) (lf 12215107614) (lf 15033680028) (lf 15033680028)) (node (lf 4899528773) (lf 1144030864859971668) (lf 4899528773) (lf 4899528773)) (node (lf 7047258181) (lf 792724804284579878) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7969876242132420296752) (lf 3522845) (lf 3522845))) (node (node (lf 11745452171) (lf 1491022) (lf 11745452171) (lf 11745452171)) (node (lf 7449731143) (lf 963882482523619404) (lf 7449731143) (lf 7449731143)) (node (lf 15772246187) (lf 1130534362850115672) (lf 15772246187) (lf 15772246187)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 131954818023496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052682756168) (lf 963882482657837132) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 139104396091597) (lf 1130538762775740532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797112474035109892) (lf 954870333855924252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 918834390011314204) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566579) (lf 7969732108252646506510) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870385950048390) (lf 109964249645128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 900814494748966956) (lf 17114325167) (lf 17114325167)) (node (lf 6510338127) (lf 1062934734143586324) (lf 6510338127) (lf 6510338127)) (node (lf 17114783983) (lf 7305658340891777351716) (lf 17114783983) (lf 17114783983))) (node (node (lf 125906229469349) (lf 14362673238) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125765) (lf 963875884916981804) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 891809493645049904) (lf 7449944167) (lf 7449944167)) (node (lf 3178801) (lf 8781713136357328388164) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 10603749406) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 117661971955796) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610133) (lf 918844280381472840) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438291503) (lf 8707601867903835865096) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593097067773902854) (lf 109964250382408) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1107989974220161174) (lf 9372080982320913285148) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729161) (lf 1130512367516958732) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 9002983963562884136974) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 139646433083459) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 109963377967176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 1044920335768289302) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139654084690112) (lf 8781532974780047196196) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 100617059360903) (lf 138550008840236) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 963870387493060654) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 972885282054144068) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 9076861052532334362712) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 13691805772) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 6346391615862070296604) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 9298122900026426048596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 8781623031379431981064) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 94568939372588) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 783713201815928862) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 738668412469018638) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 7969885233938512265236) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399830) (lf 112160655638556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98531217821732469624815622) (lf 1135017068535447624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1130512369127571492) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 9076843009546522525732) (lf 3293449) (lf 3293449))) (node (node (lf 128104984289417) (lf 13423247432) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 9298113871936450363438) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461608) (lf 1130533262130511942) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490135))) (node (node (node (lf 13422895238) (lf 17047249022) (lf 13422895238) (lf 13422895238)) (node (lf 1080969475564880044) (lf 7527046286976412385308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 8560027917512914272268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 116560313417877) (lf 116560313475156) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058205) (lf 8855355976573503766558) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1130534357884059662) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 7969741119849947774998) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 10603839518) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 1144046258022760560) (lf 5973286983) (lf 5973286983)) (node (lf 7315693605) (lf 891803996086911014) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 8781623053369664536624) (lf 3490079) (lf 3490079))) (node (node (lf 1417261) (lf 16107618416) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 131953475846222) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478797) (lf 1130533264412213352) (lf 68726792478797) (lf 68726792478797)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 116561923440716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1144030865799495764) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 8707493781512778776584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 1135014318951071772) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 918839887569453084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401685) (lf 698139315498287116) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 9076536752677232869390) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 188437) (lf 1144024269602144328) (lf 188437) (lf 188437)) (node (lf 1581245) (lf 100067236446254) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 1130538756333289492) (lf 6376054815) (lf 6376054815)) (node (lf 17114833121) (lf 9002758795676143108132) (lf 17114833121) (lf 17114833121))) (node (node (lf 1026919682631049378) (lf 17047027838) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502125705) (lf 1080958476085739564) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 1044931880975925296) (lf 7986864231) (lf 7986864231)) (node (lf 3277107) (lf 8707836089169320017990) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 139652204838996) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726246480931749908) (lf 1144024264971239496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735787) (lf 7969786148149640167432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911371) (lf 116561320149076) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 918826693564137502) (lf 516157) (lf 516157)) (node (lf 123709622493385) (lf 1130531059214909452) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421719) (lf 9076861011850404134926) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164980977407000588) (lf 1144037459110920259) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 138550680289404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843417) (lf 1071941933532561430) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139))) (node (node (lf 8486285992611741450374) (lf 12886327342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 918839888777412654) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1062957274601717828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457359) (lf 9076861061328427384936) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 1597518) (lf 10134610055) (lf 10134610055)) (node (lf 167133284016172) (lf 8855148809891132719132) (lf 167133284016172) (lf 167133284016172)) (node (lf 9003002018649834291348) (lf 138005084799003) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946225) (lf 9076842994153359736840) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 105565197156382) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130500273023090702) (lf 1728715) (lf 1728715)) (node (lf 7986815065) (lf 8707908119275567382548) (lf 7986815065) (lf 7986815065))) (node (node (lf 14966579351) (lf 123155772080156) (lf 14966579351) (lf 14966579351)) (node (lf 127007083520135) (lf 963882481718313036) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925315) (lf 1130531060825522212) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 8707745999584586399782) (lf 3162383) (lf 3162383))) (node (node (lf 1044928033423917192) (lf 14362771542) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464516) (lf 138550680387708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992018976014504) (lf 1130537660177088582) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3318163))) (node (node (node (lf 1138699) (lf 774708756574732316) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1130511267736879112) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145137) (lf 8707745985290935238668) (lf 16175145137) (lf 16175145137))) (node (node (lf 47830836371475) (lf 109964250497096) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091037) (lf 1134993975838097438) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1130538755930636302) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347516) (lf 7969876227838769135638) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 7527055302971760164908) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1044926383417786406) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 8781695110963702595632) (lf 3309861) (lf 3309861))) (node (node (lf 59926403915789) (lf 13691781196) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231113) (lf 1135039059573309552) (lf 5302231113) (lf 5302231113)) (node (lf 62129722466349) (lf 1130537662458789992) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 112163071574092) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 7969660047360073564168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112161729912970) (lf 774708756708950046) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968418983) (lf 8855355975473992138780) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1130493675819008012) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 9002803819577788989454) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 172041) (lf 1008918479804039244) (lf 172041) (lf 172041)) (node (lf 614467) (lf 1080959579355742254) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 792718756635082774) (lf 15101321431) (lf 15101321431)) (node (lf 17114603713) (lf 7969786163542802956324) (lf 17114603713) (lf 17114603713))) (node (node (lf 10847144907794593103878) (lf 12886310956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1071953478740197424) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 8781695123058330501190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 1474723) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 139652339056726) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 9371900864724097204300) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735727) (lf 8707745983091911983112) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95667109314694) (lf 138549740724348) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 1134999475678314526) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1130534357749841932) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 7231862348601457147924) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861589) (lf 86871887822876) (lf 12684861589) (lf 12684861589)) (node (lf 954875284611965122) (lf 116561118822484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 876647) (lf 1130538756467507222) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 9076689887159191650340) (lf 3326211) (lf 3326211))) (node (node (lf 92919941079177) (lf 116559910174766) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996997) (lf 8855337970971087274030) (lf 5167996997) (lf 5167996997)) (node (lf 132506789404873) (lf 1098986071620747332) (lf 132506789404873) (lf 132506789404873)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783081) (lf 100066833694748) (lf 106114751783081) (lf 106114751783081)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584194665) (lf 9002650696090946486284) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 105565331374110) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1130512367651176462) (lf 1663131) (lf 1663131)) (node (lf 958569) (lf 6493992586751244533782) (lf 958569) (lf 958569))) (node (node (lf 15100797085) (lf 11275583518) (lf 15100797085) (lf 15100797085)) (node (lf 1035937878814244998) (lf 1144026466813460556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 1130534359360454692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 9002983976757023670310) (lf 3424537) (lf 3424537))) (node (node (lf 3154485291) (lf 17047126142) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 138551351476348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 1130531064315183192) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 13624254603) (lf 98966986522652) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 9371729701549977747484) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 1130522262853320712) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 139651064447102) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 9298113863140357341214) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 792718756500865044) (lf 14832804045) (lf 14832804045)) (node (lf 16980549853) (lf 8560262110191096102934) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351717) (lf 11678318638) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 918833291573428268) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 1071947981182058534) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943))) (node (node (lf 97318390292621) (lf 15033958496) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583948873) (lf 112163072426060) (lf 7583948873) (lf 7583948873)) (node (lf 110016382146554406048989228) (lf 1130534364192292972) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 130304007577765) (lf 13422411848) (lf 130304007577765) (lf 130304007577765)) (node (lf 7584096329) (lf 963880283634581576) (lf 7584096329) (lf 7584096329)) (node (lf 130307900154029) (lf 1130537662861443182) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 85767142006812) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 1135006072613863452) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1071941932593037320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 6493992582353198022670) (lf 16309182643) (lf 16309182643))) (node (node (lf 819742003734659206) (lf 139650862661699) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 9372080983420424912926) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1130512368053829652) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902398014) (lf 9076870023447705403414) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773348923200854310916) (lf 13691584588) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286921) (lf 918839888643194924) (lf 5973286921) (lf 5973286921)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 8707836088069808390212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169894) (lf 16107044942) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 116561118134350) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 8559964864919107715080) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789794823) (lf 107214062026798) (lf 43432789794823) (lf 43432789794823)) (node (lf 135801968320663) (lf 1144000075715428380) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 882790748511567884) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 8560262105793049591822) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 123158389325902) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 112162267005004) (lf 1728707) (lf 1728707)) (node (lf 17114587295) (lf 1130512368188047382) (lf 17114587295) (lf 17114587295)) (node (lf 139654890127584) (lf 7305793448880598712356) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 100616656707719) (lf 117659287601196) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 900819992709759022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 1130538758212337712) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 9076843038133824847960) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 13422362691) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 139654083887216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 1080980466318344270) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 8781541966586139164680) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 900827139401121836) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 9297933719155262193694) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130485979371716622) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 7969786154746709934100) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8117414155484147122316) (lf 12215091228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 963880282695057480) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 9076770951952484466724) (lf 3178761) (lf 3178761))) (node (node (lf 97318121808009) (lf 139649654702126) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 963865983540903982) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 1044943975603830854) (lf 128108474212521) (lf 128108474212521)) (lf 3539285))) (node (node (node (lf 1188989884648439812) (lf 16912449603) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 132504104607917) (lf 1144006674798854172) (lf 132504104607917) (lf 132504104607917)) (node (lf 103366625961301253300994070) (lf 738675560167014408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194349) (lf 7231862344203410636812) (lf 16175194349) (lf 16175194349))) (node (node (lf 116558702747794) (lf 1144021519413788718) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559197) (lf 1144014371514466334) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 1062934733740933134) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 9002749780780306956310) (lf 1040507) (lf 1040507))) (node (node (lf 123158188507292) (lf 12886196254) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166964805) (lf 1008923975550238806) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1130500274633703462) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7969885249331675054128) (lf 3359007) (lf 3359007))) (node (node (lf 15772016811) (lf 14228570196) (lf 15772016811) (lf 15772016811)) (node (lf 5302181903) (lf 1080976072835465292) (lf 5302181903) (lf 5302181903)) (node (lf 9224444023324234301610) (lf 1130537661385048152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890732104) (lf 1144026467752984652) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 139104396091565) (lf 7231754255613330292744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121270128132100) (lf 963856087936163868) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846776247694688404) (lf 100066027749404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 1107970729612066824) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 8560027918612425900046) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870386419851398) (lf 1080973872671359048) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325151) (lf 94569274916908) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 1130533258775068692) (lf 8523620447) (lf 8523620447)) (node (lf 17114783935) (lf 7969741127546529169444) (lf 17114783935) (lf 17114783935))) (node (node (lf 125906229502117) (lf 15033761888) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 1135012670757371948) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1130512369932877872) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 9003074065242245660740) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 123159530176596) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 8855355999663247949896) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438094895) (lf 7305658325498614562824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593105863866925062) (lf 112161460944931) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1107986125593821334) (lf 774711505488019486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 972862741059141644) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800691) (lf 9076770939857856561166) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269907) (lf 139651063988302) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 112162401222732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1130531059885998102) (lf 1843423) (lf 1843423)) (node (lf 138554573062336) (lf 9002893903664964468772) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 127005875364007) (lf 139649520484396) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 1080963977804906542) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 1130522266879852612) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 9076870059731589120088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 639011) (lf 10134560903) (lf 10134560903)) (node (lf 167129056133164) (lf 810734804814512156) (lf 167129056133164) (lf 167129056133164)) (node (lf 9003002018649834406036) (lf 9298239993616737894484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 9002983960264349253640) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 107213927071788) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 7822203200455068467230) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 7986913385) (lf 8560262109091584475156) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551960982613777399822) (lf 10469621788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217821735768159698950) (lf 1144024267790205000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 972867689868099620) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9076861023945032040484) (lf 3326217) (lf 3326217))) (node (node (lf 792726454291169416) (lf 13691682892) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306960629957) (lf 9371900848231422787630) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1071965573368102982) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067))) (node (node (node (lf 109962438189190) (lf 734173611149213724) (lf 109962438189190) (lf 109962438189190)) (node (lf 1080969475564880040) (lf 7822194192156302082076) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 122610110881991) (lf 792718755695558664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194289) (lf 7305703363693911605260) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 138550546030716) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 9298077834343338311710) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1098963530759962638) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 7231916392896497319958) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 1144052855092527228) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 1130512369261789222) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 9002983982254581809200) (lf 3178789) (lf 3178789))) (node (node (lf 26941055082509) (lf 16912924796) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 1080980470881976404) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478765) (lf 1071984265065775208) (lf 68726792478765) (lf 68726792478765)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 117661435084876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102158438002440724053245970) (lf 1080981570527821910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 130307497500845) (lf 7969633025762309292040) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552966797) (lf 1144003926019784732) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 1135012669683630108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130484879725854732) (lf 6510288983) (lf 6510288983)) (node (lf 134706483601589) (lf 7969741115451901263886) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 188425) (lf 112161125417036) (lf 188425) (lf 188425)) (node (lf 1581233) (lf 900815594260594734) (lf 1581233) (lf 1581233)) (node (lf 8523604047) (lf 738675561106538518) (lf 8523604047) (lf 8523604047)) (node (lf 17114833089) (lf 9076545771971115532324) (lf 17114833089) (lf 17114833089))) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 9298113870836938735660) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1130531061630828592) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 8781623065464292442182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 9372026963314640552008) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911367) (lf 123158389915744) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007677) (lf 92369580572702) (lf 1007677) (lf 1007677)) (node (lf 123159866687700) (lf 1062934733606715404) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310421687) (lf 6051207677487115059220) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606868) (lf 1135039060579942512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 139650191917182) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847))) (node (node (lf 8486322021408760414342) (lf 109962840309806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 7527172397661583638574) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1130533261996294212) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 9076897090125446414440) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (node (lf 97318524526761) (lf 9297870667660967264284) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 8781713103371979554824) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946329107) (lf 1135014320024813612) (lf 1946329107) (lf 1946329107)) (node (lf 2056363) (lf 918833290633904158) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 882790748645785614) (lf 2056403) (lf 2056403)) (node (lf 974953) (lf 9003056024455457079316) (lf 974953) (lf 974953))) (node (node (lf 12819095695) (lf 131951865233436) (lf 12819095695) (lf 12819095695)) (node (lf 127008023044231) (lf 1008918477992099916) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 7969885243834116915238) (lf 3211535) (lf 3211535))) (node (node (lf 1044931881915957384) (lf 15033860192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 990904631520952460) (lf 112163072409676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 1107994370387132486) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 878296495806578716) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 819750800162406428) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 891797947497889800) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587504) (lf 7969885229540465754124) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777031044682629126) (lf 117660831891542) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 1144001175227056158) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 8707745990788493377558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 7822203208151649861676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 9076843016143592292400) (lf 3326245) (lf 3326245))) (node (node (lf 90673421238059478307651620) (lf 1572942) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510207053) (lf 1144046258828066928) (lf 6510207053) (lf 6510207053)) (node (lf 68726792429613) (lf 1108013062084804712) (lf 68726792429613) (lf 68726792429613)) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 954875284074168396) (lf 16309215443) (lf 16309215443)) (node (lf 8855504637150434525356) (lf 6124994647185017716744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828892453707914) (lf 878296495940796446) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418967) (lf 9298077833243826683932) (lf 135801968418967) (lf 135801968418967)) (node (lf 729175) (lf 747682759690207244) (lf 729175) (lf 729175)) (node (lf 134705544077493) (lf 8707745986390446866446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5972860937) (lf 1080976073842098252) (lf 5972860937) (lf 5972860937)) (node (lf 680003) (lf 1135002774884286510) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 1130500273559961622) (lf 17114603743) (lf 17114603743)) (node (lf 16980517089) (lf 8560081973902582349860) (lf 16980517089) (lf 16980517089))) (node (node (lf 1324114368157466630) (lf 109962706092076) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668906121) (lf 100067639148590) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1130534360165761072) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 9076861042636729712710) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 1491107) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 131956428636256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704738771141) (lf 9298122895628379537484) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485231) (lf 8781532959386884407304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95668115988618) (lf 138551552704636) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548467) (lf 819749700784979998) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130537656284774412) (lf 680011) (lf 680011)) (node (lf 140204310192311) (lf 7305649324896429572116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345237) (lf 11275567132) (lf 14832345237) (lf 14832345237)) (node (lf 1026932878649893058) (lf 138551351378044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8560262117887677497380) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 117659421818926) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 9371846805035894243374) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 1130537660042870852) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849705) (lf 900812294920405020) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834326425623) (lf 698139315229851656) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129722695729) (lf 5534689831825006821388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670547) (lf 918841538044854318) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107757) (lf 918834390145531934) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 972862741193359374) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958553) (lf 7231862349700968775702) (lf 958553) (lf 958553))) (node (node (lf 15101075615) (lf 94568603549726) (lf 15101075615) (lf 15101075615)) (node (lf 8486466154191170060422) (lf 117659019165774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1098968479434702884) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8707908129171172032550) (lf 3375389) (lf 3375389))) (node (node (lf 11745468587) (lf 1573046) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 918844287226576968) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726059) (lf 1062968269717995608) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 11476787339) (lf 107214598799388) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 100067639001116) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1044920334828765192) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 9076861010750892507148) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 109964250579016) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 9371900839435329765406) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 1130500273425743892) (lf 16980353237) (lf 16980353237)) (node (lf 16980484317) (lf 8707908120375079010326) (lf 16980484317) (lf 16980484317))) (node (node (lf 1315075282931302404) (lf 1474728) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57730333745221) (lf 954862088592457772) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 8560181070686570725444) (lf 3309863) (lf 3309863))) (node (node (lf 95119232770189) (lf 16107700336) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096335) (lf 12886392910) (lf 7584096335) (lf 7584096335)) (node (lf 132507057873101) (lf 1099008061853302892) (lf 132507057873101) (lf 132507057873101)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 117661166649416) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473472877428808) (lf 1080973873946427464) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 132507057823949) (lf 1108016360619688046) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740957888523) (lf 107212853329948) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915996881045) (lf 1144013271868620828) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 1130534357481406472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 7231862345302922264590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963857191810515078) (lf 918844288233209928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325175) (lf 98967590600748) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1130522263658627092) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 6494001601647080685604) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 1376334) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028745) (lf 105564659630124) (lf 7047028745) (lf 7047028745)) (node (lf 9003074085041038983332) (lf 882802294390292528) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 9002983993249698086980) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 16912449614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610181) (lf 1135023667215827028) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856700463) (lf 8707538817509052563464) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 12215189539) (lf 43433863667727) (lf 43433863667727)) (node (lf 855784546461073558) (lf 9298113862040845713436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 1130511268005314572) (lf 6510288969) (lf 6510288969)) (node (lf 9298262528114529304756) (lf 8707836058382994440206) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253979) (lf 131954482479182) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 131953476305008) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446814) (lf 972862741730230294) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139654890127552) (lf 7969876235535350530084) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 127005875314855) (lf 123156845821996) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258696) (lf 100067235708974) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577847527) (lf 891820488761327684) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 8781713147352444665944) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 13423370312) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 139654889193596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 1135023662652096590) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374702) (lf 8560262102494514708488) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 9371720695450234617886) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 738668406630473742) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 8707745989688981749780) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 12886179868) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 1008916278968844360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1130511269615927332) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))) (node (node (lf 128104984289445) (lf 1491124) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886871749) (lf 1080959575597367342) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 1130531063107223622) (lf 132506789159081) (lf 132506789159081)) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607913) (lf 6420241642551826022428) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215151126) (lf 1130493675550572552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 7305649320498383061004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 116560313360530) (lf 12886376611) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980123837) (lf 918839887703670814) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1130533258372415502) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 9076536757075279380502) (lf 2072827) (lf 2072827))) (node (node (lf 15033958558) (lf 109961766567966) (lf 15033958558) (lf 15033958558)) (node (lf 57729259987013) (lf 1080981569588297814) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 882796796832153638) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8707755012281399296048) (lf 3408159) (lf 3408159))) (node (node (lf 15771984011) (lf 14362787926) (lf 15771984011) (lf 15771984011)) (node (lf 7449731087) (lf 1135019268364009548) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 1130538760896692312) (lf 1941613) (lf 1941613)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 139651399532616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513271053890715720) (lf 116560447045710) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507057627309) (lf 7305541231908302716936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293049483) (lf 1080949679992627228) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675319574692) (lf 1135007172125491228) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 8781388847497343172622) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 1080973874818842696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575601) (lf 954857690277511212) (lf 12953575601) (lf 12953575601)) (node (lf 6510338079) (lf 1130534358286712852) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026915284316102818) (lf 16107503728) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 1144019870012129324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 972874286937866288) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 9076861041537218084932) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 1376419) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 131955623329876) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762089264516544363790356) (lf 963880277192065096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110620845065368920025317422) (lf 8707610875103090622472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873598986) (lf 112163273637964) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1107989974220062870) (lf 100066833711134) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764553) (lf 1130522263121756172) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800679) (lf 9003056021156922195982) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1135023667417153620) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 12215189582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305049) (lf 1062934734277804054) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 12081020974) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291179273090748661770) (lf 1135007173333450798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781927) (lf 1044942876092203076) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 9076897081329353392216) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 1335374) (lf 11208302727) (lf 11208302727)) (node (lf 1369155862660497452) (lf 819742004069253148) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9002984002601856041108) (lf 9372026969911710318676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 9076770936559321677832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 954857689941966892) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 9297942726354516951070) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 7986913369) (lf 8781623037976501747732) (lf 7986913369) (lf 7986913369))) (node (node (lf 10671546511) (lf 116558702215196) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 112161460961356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1130522264732368932) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149))) (node (node (lf 1044931881915957412) (lf 1474638) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 121509793800333) (lf 12886393012) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 1130534361642156102) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835))) (node (node (node (lf 109962438189190) (lf 92369916755996) (lf 109962438189190) (lf 109962438189190)) (node (lf 1080969475564863656) (lf 7895981168451274506268) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804250415303) (lf 1130500272620437512) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 7305793435686459179020) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080563219) (lf 139650057355331) (lf 2080563219) (lf 2080563219)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1130537656418992142) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 7969786155846221561878) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 117658348077086) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 819750801236148268) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 972868789379727398) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9076770958549554233392) (lf 3195173) (lf 3195173))) (node (node (lf 59926672416805) (lf 17047142526) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 1080981570393604182) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 1130534363923857512) (lf 68727060930637) (lf 68727060930637)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 1144031965311123542) (lf 14430150867) (lf 14430150867)) (node (lf 139104127393965) (lf 8707502788712033533960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 94568470126730) (lf 1144000075715338268) (lf 94568470126730) (lf 94568470126730)) (node (lf 1098981675319459988) (lf 7822338307344378200092) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288983) (lf 698140415009931276) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461525) (lf 7231916388498450808846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972877321) (lf 112163272900684) (lf 5972877321) (lf 5972877321)) (node (lf 565315) (lf 918829992770109486) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 747682760361295894) (lf 6375989279) (lf 6375989279)) (node (lf 17114734817) (lf 7231916400593078714404) (lf 17114734817) (lf 17114734817))) (node (node (lf 1324083581831888902) (lf 12081004588) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 128107668906181) (lf 9371900847131911159852) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1062946279485440048) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 9002983994349209714758) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (node (lf 105015105872015) (lf 131955757547606) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 1080976068271784012) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735783) (lf 7969876220142187741192) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 783713206178758790) (lf 131952670957680) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516123) (lf 954855490583167006) (lf 516123) (lf 516123)) (node (lf 123159866687688) (lf 1130533258238197772) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805995245751) (lf 7969669061156398088212) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606860) (lf 1144052854756982908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 109964049055816) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1130537656955863062) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907))) (node (node (lf 8486322024707295297670) (lf 112161863598126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 900815588220796974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161865) (lf 1071964473856475204) (lf 7584161865) (lf 7584161865)) (node (lf 3211601) (lf 9076870070726705397868) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783085) (lf 9371657643955939688476) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426915254343) (lf 1130480481410842632) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 9003074032256896827400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190509587) (lf 107214598946862) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056347) (lf 1080962877219536926) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 974937) (lf 9076861015148939018260) (lf 974937) (lf 974937))) (node (node (lf 8191210140077751713934) (lf 138548935098396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 1080976072030158924) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 1130533259848810532) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 8707836071577133973542) (lf 3244303) (lf 3244303))) (node (node (lf 1044931881915941000) (lf 16107602032) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062962225558880396) (lf 116561118920788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 783715955829489692) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 1130512367248523272) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 8560262104693537964044) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 138551552819324) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 7896161313535881281566) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 738675560972320788) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 7969885235038023893014) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 5973286981) (lf 9371729710346070769708) (lf 5973286981) (lf 5973286981)) (node (lf 15638241477) (lf 1062940781927301158) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 8781713125362212110384) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238057828838834188) (lf 14228652116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583948877) (lf 1144052855897833596) (lf 7583948877) (lf 7583948877)) (node (lf 68726792233005) (lf 1130538761970434152) (lf 68726792233005) (lf 68726792233005)) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 14227767374) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 963882483328925772) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 6493929528659879837704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112161730035853) (lf 1134996726899245086) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642742935) (lf 9371864809538799108124) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1130494775330652172) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 9002893891570336563214) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 729109) (lf 1135019269370642508) (lf 729109) (lf 729109)) (node (lf 1614019) (lf 1144009974139043886) (lf 1614019) (lf 1614019)) (node (lf 15101321375) (lf 882790749182656534) (lf 15101321375) (lf 15101321375)) (node (lf 16980517057) (lf 8781442902787499622436) (lf 16980517057) (lf 16980517057))) (node (node (lf 100617059377319) (lf 112161729380396) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874296258756) (lf 918833291707645998) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 1098975076504469552) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8707908156658962727000) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 1573027) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 9371909871923351961676) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 7969885227341442498568) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988614) (lf 783720904101576748) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548459) (lf 864785697058684958) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1107970729880502284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 7969732111551181389844) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861581) (lf 94568469331996) (lf 12684861581) (lf 12684861581)) (node (lf 1026937276696404162) (lf 918844286421270600) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 8707836070477622345764) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824393) (lf 123156980039726) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315497029) (lf 918829986730311726) (lf 7315497029) (lf 7315497029)) (node (lf 128108608430249) (lf 1130538759554515012) (lf 128108608430249) (lf 128108608430249)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607919) (lf 918826693429919772) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426781003799) (lf 1130484879457419272) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584194609) (lf 7969660049559096819724) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136283283) (lf 107214061289518) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107741) (lf 954863187164561438) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1130522263255973902) (lf 1810525) (lf 1810525)) (node (lf 860249) (lf 7305649325995941199894) (lf 860249) (lf 860249))) (node (node (lf 15101075613) (lf 95668115193886) (lf 15101075613) (lf 15101075613)) (node (lf 1035945575395639430) (lf 131952670539854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 1130537657895387172) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9076861025044543668262) (lf 3391773) (lf 3391773))) (node (node (lf 11611234443) (lf 13423263816) (lf 11611234443) (lf 11611234443)) (node (lf 5302214727) (lf 954873084245606472) (lf 5302214727) (lf 5302214727)) (node (lf 16040943819) (lf 1130533263338471512) (lf 16040943819) (lf 16040943819)) (lf 3228003))) (node (node (node (lf 13624270987) (lf 105563585798172) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 105565197139996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1130531058946473992) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 6051207674188580175886) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 112163071557699) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 9298122870339612098590) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 882790749048438804) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 9076843001849941131286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1315106069726666786) (lf 1491112) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 48933166948361) (lf 1080962878159061036) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 1098969578946330662) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 8707755023276515573828) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125925) (lf 16913006716) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510190665) (lf 138551351492732) (lf 6510190665) (lf 6510190665)) (node (lf 132507057873069) (lf 1130537662727225452) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 103915460010125) (lf 123158724870216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256589733960) (lf 1144024268729729096) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 132507057823917) (lf 1130538762373087342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217805837) (lf 954848888547205148) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 105565331357724) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 1098963530357309448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 109962102161480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 105564660367404) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1130531059751780372) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 7231871364596804927524) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692598437) (lf 14228455508) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 954868685662224428) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1130511270421233712) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 8707908145663846449220) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510351) (lf 17046683726) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1144031965982212182) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438324271) (lf 7305649318299359805448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879698046982) (lf 109962438402120) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1107989974220161190) (lf 9298239962830412316700) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794713) (lf 891797947766325260) (lf 794713) (lf 794713)) (node (lf 1135041811574325428) (lf 8781623034677966864398) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286299) (lf 138551552344142) (lf 1286299) (lf 1286299)) (node (lf 97926681115943860034904130) (lf 12886393000) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 1130522263792844822) (lf 1843297) (lf 1843297)) (node (lf 139654889996480) (lf 8560172045895129923620) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 127004935774343) (lf 131952938975276) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874296242312) (lf 954863188238303278) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 9003074076237361938520) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 13691543628) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 756691609286066204) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1080981565829988430) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788341934) (lf 8707836055084459556872) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 1564827) (lf 819750800296624158) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 9002893894868871446548) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960965571011592206) (lf 109961632350236) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 1080973873006903368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 891802896575283236) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913))) (node (node (lf 128104447385737) (lf 1573044) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 8855392014166615818286) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 1062958374113345606) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424599))) (node (node (node (lf 11275411590) (lf 17046683715) (lf 11275411590) (lf 11275411590)) (node (lf 1080961229026328744) (lf 810742501396021276) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748167) (lf 747682759421771784) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194345) (lf 7969732107153134878732) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087519248530) (lf 112163273736268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 7822338308443889827870) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1071941932995690510) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 7305658333195195957270) (lf 2089211) (lf 2089211))) (node (node (lf 15033958556) (lf 112160789856286) (lf 15033958556) (lf 15033958556)) (node (lf 40136939708425) (lf 1144037461929738336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 1130511269750145062) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 8560262124484747264048) (lf 3440927) (lf 3440927))) (node (node (lf 8633859947400709554314) (lf 15033876576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 1144026467618766924) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 1062977065811017832) (lf 68727060930667) (lf 68727060930667)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 13690847308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1135023666544738388) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 7969624018563054534664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 1080971123422527516) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098981675319574676) (lf 1144014371380248604) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973401685) (lf 698136016963354636) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 9002749776382260445198) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675913) (lf 1135017070347386952) (lf 1543675913) (lf 1543675913)) (node (lf 1581247) (lf 1135001675372658732) (lf 1581247) (lf 1581247)) (node (lf 8523604055) (lf 1130537656821645332) (lf 8523604055) (lf 8523604055)) (node (lf 17114833137) (lf 8781397866791225835556) (lf 17114833137) (lf 17114833137))) (node (node (lf 1026919682362613922) (lf 16912810108) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107668906183) (lf 918828887218683948) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 1130522265537675312) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 8560262136579375169606) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 1597608) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 138552693194836) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 1080973869248528456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110621361578709332299202606) (lf 7305703361494888349704) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9961593105864873598982) (lf 13087604814) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9076653868811560468630) (lf 900812295054622750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1044920335097200652) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 9076842997451894620174) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1135030259721961539) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 117659959361622) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 1130533258909286422) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 7969885242734605287460) (lf 3187075) (lf 3187075))) (node (node (lf 6715398561535624495238) (lf 12215238702) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 1144014372588208174) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130531062973005892) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 8781713156148537688168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 639043) (lf 13355786375) (lf 13355786375)) (node (lf 167133284016174) (lf 7822131141761518780444) (lf 167133284016174) (lf 167133284016174)) (node (lf 9003002017000365523092) (lf 9372081013107238862932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211053) (lf 8707908112678497615880) (lf 7584211053) (lf 7584211053))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 100067639017502) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 792718756098211854) (lf 1826971) (lf 1826971)) (node (lf 974965) (lf 9002983966861419020308) (lf 974965) (lf 974965))) (node (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 118210990497927) (lf 954875282463555660) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 8560081976655523119240) (lf 14228553812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886822541) (lf 131953610621040) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110232232) (lf 1098987171132375110) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440987))) (node (node (node (lf 13423149193) (lf 107213659275292) (lf 13423149193) (lf 13423149193)) (node (lf 1378164161560985618) (lf 9297933718055750565916) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 119311441649815) (lf 882790748243132424) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177905) (lf 7969876222341210996748) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838725143) (lf 109963377926216) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 1080950779504345118) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1107970730014720014) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 9076590800270807924758) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 7379481350381815316524) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1130522264866586662) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8707908134668730171440) (lf 3227941) (lf 3227941))) (node (node (lf 59926672416781) (lf 13423345736) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 1080987067951743072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 1099005862830047336) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 131955086458956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309199059) (lf 1144052856032051324) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167116) (lf 5534689829625983565832) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112160656171146) (lf 1144021518205829148) (lf 112160656171146) (lf 112160656171146)) (node (lf 100617327796375) (lf 7896125283639350624284) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 738675560435449868) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 7969786151448175050766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 729111) (lf 954875284275494988) (lf 729111) (lf 729111)) (node (lf 581699) (lf 1008901985317683246) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 1130494776001740822) (lf 8523603999) (lf 8523603999)) (node (lf 17114734785) (lf 7305703376888051138596) (lf 17114734785) (lf 17114734785))) (node (node (lf 1324114368627269666) (lf 12215222316) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 119310502109321) (lf 9298122878036193493036) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1130533260654116912) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 9076770970644182138950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 13087653934) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 138552827412566) (lf 131404458746023) (lf 131404458746023)) (node (lf 117112149942421) (lf 8855392030659290234956) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 8560172030501967134728) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86871016292486) (lf 131954482937968) (lf 86871016292486) (lf 86871016292486)) (node (lf 94905178124558540946620442) (lf 1080956280149770270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866671304) (lf 1071941932861472780) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310323415) (lf 6125057704176870785044) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312397) (lf 1144052856904466556) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167502018) (lf 112163072311372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 1107970730551590934) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 9002902910864219226148) (lf 3293443) (lf 3293443))) (node (node (lf 97318121824421) (lf 11677581358) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 7822320302841473335342) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244369) (lf 9076897092324469669996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 132503030849709) (lf 774711505353801756) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 698136016694919176) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584210993) (lf 9076861008551869251592) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704491029) (lf 900827139535339566) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150015983770) (lf 1135006072748081182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 891797947900542990) (lf 2056395) (lf 2056395)) (node (lf 7852597337) (lf 6125057705276382412822) (lf 7852597337) (lf 7852597337))) (node (node (lf 12953313437) (lf 139648446742556) (lf 12953313437) (lf 12953313437)) (node (lf 963880284776317062) (lf 1135019267558703180) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819)) (node (lf 3162391) (lf 8781623047872106397734) (lf 3162391) (lf 3162391))) (node (node (lf 1400875) (lf 16912908412) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 131954281709680) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 1044953871208480856) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 11476770955) (lf 878297595318222876) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 7822203199355556839452) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 972862740790706184) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896979) (lf 8707836057283482812428) (lf 7986896979) (lf 7986896979))) (node (node (lf 118208171532435) (lf 139650191573059) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 8855392005370522796062) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989)) (node (lf 16980549869) (lf 8560181045397803286550) (lf 16980549869) (lf 16980549869))) (node (node (lf 1466531) (lf 11544100908) (lf 1466531) (lf 1466531)) (node (lf 7047028805) (lf 900818893063913516) (lf 7047028805) (lf 7047028805)) (node (lf 15638241445) (lf 1130533259983028262) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 9076861030542101807152) (lf 3211559) (lf 3211559))) (node (node (lf 97318390292645) (lf 14362869846) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510207049) (lf 109964049170504) (lf 6510207049) (lf 6510207049)) (node (lf 110016824881924623630630988) (lf 1071986464089030764) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3285391)))) (node (node (node (node (lf 873787397950750854) (lf 13087604771) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 61026184060943) (lf 14362001486) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1135019269169315916) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 94569275613228) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 1080949679992717340) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 792718755963994124) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 7969885230639977381902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 729097) (lf 116561319460942) (lf 729097) (lf 729097)) (node (lf 1630403) (lf 12886376616) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 1130511268676403222) (lf 17114587351) (lf 17114587351)) (node (lf 16980385985) (lf 9002803831672416895012) (lf 16980385985) (lf 16980385985))) (node (node (lf 96218610196615) (lf 11543363628) (lf 96218610196615) (lf 96218610196615)) (node (lf 972888033719779464) (lf 1080962878293278766) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 1130537658700693552) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 8781695132953935151192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 1572931) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 139653010145376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771093) (lf 9298239989218691383372) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374758) (lf 8560181037701221892104) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 783713206178758790) (lf 878297596391964716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 7527046288075924013086) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1130538755796418572) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 8560027921910960783380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 14832345229) (lf 95667980976156) (lf 14832345229) (lf 14832345229)) (node (lf 1026937276964839618) (lf 109962437705800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925349) (lf 792723704772952100) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 8781623046772594769956) (lf 3449251) (lf 3449251))) (node (node (lf 128104984289447) (lf 131953073193006) (lf 128104984289447) (lf 128104984289447)) (node (lf 5167947789) (lf 8855355985369596788782) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388489) (lf 972886381565771846) (lf 132506789388489) (lf 132506789388489)) (lf 3391829))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (node (lf 106114751766697) (lf 92369446354972) (lf 106114751766697) (lf 106114751766697)) (node (lf 65426780905495) (lf 698140414741495816) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161841) (lf 6051207673089068548108) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136348821) (lf 1080971124630487086) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559221) (lf 1080963976731164702) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1044920335231418382) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 7969732112650693017622) (lf 2056315) (lf 2056315))) (node (node (lf 12886196380) (lf 12080889886) (lf 12886196380) (lf 12886196380)) (node (lf 1646665) (lf 139649252048974) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 15772000427) (lf 13691699276) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 954875283268862028) (lf 6375989319) (lf 6375989319)) (node (lf 16040943787) (lf 1071975468972752984) (lf 16040943787) (lf 16040943787)) (lf 3260771))) (node (node (node (lf 13624500363) (lf 900827138327379996) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 918833290499686428) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1062934733338279944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 7969669057857863204878) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 116561118134339) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114341567) (lf 9298239963929923944478) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 1130511268542185492) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8781713111068560949270) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 1573032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1135006073687605292) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130537658029604902) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 8781541999571487998020) (lf 3391789) (lf 3391789))) (node (node (lf 130303739125901) (lf 17047224446) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583932489) (lf 139650863120510) (lf 7583932489) (lf 7583932489)) (node (lf 139104127639757) (lf 1108015261108060268) (lf 139104127639757) (lf 139104127639757)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p37004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444430b51438cf21bdc34e50a983c60b5a3ced0a90f3945060b5913f8b32066a898c16b22621d2289ec395067944ee3a491398fa21dec89a51378436066289ac16b0b36066a899c219017d44c63e8877b033544be3d5911d033144b609b907ca2570c5c2cb8455069144a6009857f08760cf2893c137001e449621e80e2a24714c425951218a6212d288fd00f0f4d44763e8877aa237132c1e851198a9e192288bd08d0fc1445610e8198a2271864888c54f0d39121e18a856b084a0cb2242c4850992121a812c05b2049443e20a8482a21b19e42bf8558a21715fc21d90968fb70c743ed5109826e430a883c59708be0d22882c7d10e91440e025806c855b16ac027835a85570aac16182aca1f305ac87c5101843202f287fc0a721fb1de43aac7fd0ea943ee237835aa1f3163c021819a86ab0c7c1aa50f7873601ba14ac05506b10a4614a82bb0521403602d900ca1eb11b41aa410b80ce003404c41078216003c08346a7818a0382350c6a70a821a82879c4f307b51fee40687818ff61e02878c583032143be15181cca1db10dc26d50eb80ea0252874c6790d3d439e33c857f0d3d06d618183070369439618e85830322036406f801f011e0cfa871c301054943862ab801ea1bf03140824ea9a1be1b7436c8ea8a1bf3a8c36d8eac8f0b089437187848fd31e5c3f450dd8af640020bfc169005607c40bf50db8cf2432286cc0c501c9435e06f828ea1ab01d405a50d380ea0262363c6e70dca1c9a361c6c30a921b1a868c173219f16b40da507185f641c2866c0b903ba01d410a50cb863a13c4279833ea193169438486c0a18f077404b50c58d821afc1518480a18701d404b50c1825a049c04b50bf882e1a127b6c075016d3d9e7b68f66a17b05d40ee801ea14300ec85050bb8022156285cc59b068f0c5c1a34fad8db21b747d650b7862e011c1a450b584e20b5a859c2bf05a20832858c1730b521562857c6450e85424e1b69092a15b086c4db50ab93ae1a344e7476d80c61db4854c8030e891e363fe878ca14f16dc0cc90a58c8a1f8284fc8010f11424e849909f00c5428e84687b2a1430c5c1a387a580c61e9484fc8010e8541860079060a13b0e141b58c74a137076c11d509987f626123ffc80b0f831ffc3e05097863a0e5c19e50958ab21ba433f84daa12705ac3ba819aa1230e542e348078b3a17220c1c1692016060a39ec8070e7a1f54294508f89c61bba195c3150655423640087a4a117131c26c83d2a11305a40bf46f18dc21bc2843c04b00d1421611d8642a10716742e3467b8dd219ea840c3150ac20ddc195467b8cf6136a83fc1db00f602d283ec0c501c541ee27c832f07a541e609282f3014a052a83bc6950d1e156283ac6e30d5e1c02839c2db0bea1bd2838c1db04aa0902837c511024a03bc0a3800988ca1cfc3b3400580120014399c3bf01111cc600587330e6141b62ee83b486bb01641ae4f7390261f4a3acc7ff0eb10d7618f847d0b560d727b3cf670daa3dca7b6c6dd0da63db2835c56302fd41a6236835a888310d422084daa0cf05cc2d181bf036141961519040a0c705340829061802a02da82fc27905ad417627c83d6a0b709c41535059829a02d400a8104a06f049c81b5057818a0422757d0571d5e1b7475550578daa1b4c751470d8dce1c3282ac31d20a705c400f5051882a136a827c38b207d41363f087f390021fca673cce919ce136a825c58306751e863e887a0a09305340819047802a02d2822c8030ed9410e0a680baa08319e4362503f8b4240ba81ec0c705ad40ee062881b851203923b9c14d10351cee39d8772810304b4040503980fa02da81bc4db0582050a1abc31f06ad40be18f8358a04b0c7c8174763a04a1d8a81ac61f04811bbe37086ee903702dc00a81028f63206c3d850338bae18fa818c6e7036a16a42d6870ca05f16bc1ac502d8b5a06ca815c173036940a60658102a04f03140815025902a1f4a811c0db003d40860ed8240a03f13e4224501d8b56406e18f835ca0330c7c2d7835ca02f05cc2d781b4a02b18341ea474f8ffa1d3a3f7c7fd0fdd404e33c869ca02313cc1e9500f90061e72806c5af03651f1640a87c48fb31d743ea477f90121dfa3e4cfc30fa91f1e3ec87c88e7f1cfc3e3500b8f421f443b8500989fe0f62803c2e11fc940163ce88030fc5400e094812d016d40062eb86189fff169431f4ffd83b608f27fdc59f0b8d3fe60ed8613030e083a2e8c53d0d81173e2e7853d0ba13fde2a4854f0c7d3fd629e853f0c7d3fce3a0880e9fe3020c2f28fe49fdf16943604fd585b23f527f6c81310093fae37185130c421c027f4c2af059609127f3c17502ee0b5a7f2c1db04253f8e1d884da9fc31b9417786150df93f2e3708fca8ebb20243ae4fdf830a0b9c1064fdd86420c8c26d4fdb891e10442174fd9882211927ebc0d10d0e112a7eac4ef0bde1bd27e9c2711fa3076c17382d69f9f048c27781329f9b280c05289649f9713bc37947db8afe0cf2323c76b0c8b20043ba40bd8c8a151c32340bb8176003405e472f8e5e1f6c29d47858f0a1c1240dc7fb10353f26112878590361fec3c24783902a1e0a7e3c0c5003d3f1620a844a9f8720244034fc1809202da7dfc8150ec53ef640e87698fb21da2409c81510253eee04182128ebf0b9c10747418e821d7a7dcc3af07a1) (ReplayFast.packedGroup 6 0x351c6a484da9fd30c047f4521385960aba908d1211d11483e1df832aa41b0cac2998346a41739841df8f06a413401490050a5a14a4802903d2010ac200bc3f1900f065948162c68346a35700fc8d552038b1e0662900c5610b6d47fe2d3835aa3fb3a241c08e8aa3f700fc10d819921fa02ba8fcc65f0cae3d1a8fbd0b923eb447487851f38ae2171a8f8c6792361472e1df9080a20f441c85c51998af60cea8c2c65f0cba3d1289cc6670b9d44be8f7859b0436441a7fbcff7236140ce2ce90329d1b0f8c1f08e8ca21b02ac87e8198a127424c797836b1e75441e3d6877d0331439611590c58b5206c2853cf170cbe3cc2849c38106d23cc2848c5af06b541d62d0835aa0e71664849506b8b5a431282cc17121c941262c790a68f1f15743c750318b2644ba7fcc04723093f560289048902b014482c477380a21dca404c1732061200e02b91ca900300d48d547fd8ca246623fbc039226d1f7e02191768fbb0c7488647d1808e44e23e7c317220d1f360b4906a8f971b8483947bb8a1e41d23dcc575212104ce0918132829704940a5417d82d205f20bdc16902f506060b48180826b048c09a4131824604c2193c315064d0ca618a8328829304940a44147824a051a0cac16b03290d2618b8348833305ac0cc419782d6065a383c6e30e0d1c0e37187028e031b8c380479984a63fe23cbc6e11fa91bce37086f2868b0c5c1a2434b862e0d2a37ac6e10de91c1637187048ec31e643b047398f2e1ce23a5c7970e951cde3e887368f571f443d5479190121e4215bc809056d1e5640a87948e6b1fdc39a426f8fee09ba1d6c7fd07591ede3fe87b68e9b200c3a6472d90021cb229dc7df0a751ebe3ee853a897b1f3c25e47958f9612f23c8c7cd0979104e3dd84128e6b1ee420943ad8f5e0eb215bc795056d09be3c8826e80171cd4005472d8e5a002a39bc73700151ce639c800aa2271bdc2bc9112a3df166c02391ed87c60d1a8c5c5a706a944d6020918aa1e3011c89a42ad863e0ab214fc371053d0a5618f8294836b05cc0da50bf82e243c22b4c6e9217d05fe2b4817ea173011c85c506d864241b283cc51520f1033e09580ce8d0b1ba434241e782ea079a0d8c17303610ed619083b48287049c0a1419182e206420c7c171031d06360b8818c835f05cc0d74339863a0ce219fc31d067d178e37585e286b70c7c1ad427d82ee09f2210c3230841055609481548dfb1b9437e4fcb85ba3f2a19dc31d06750cde18e8336a05b015c816519d8b564672833c05320cd405e02d9016a0970c748254fe189fe3f828f5c041008e3a028f4c2cb058a0a9a8f3c0ff033a02ea8f2c41508fd478e325863e842f14d4316421184220af410b51e1871a40ba8efc04f205d477609b80e1002a02528edc39123b3013c8ebc5a7205d47561c8831f08da0ab28e9d11f068d471e02691c6a3a310fc8a142a18542053c08151698af645a28e7c04b00cd3f4e1808fd2a39703148e551cd829a02d23bec7970ef9472e1518108a3930ec41eb51c7837a019a8e2c04900d146c62d291b0a14f05ac10e8655214d470e85285b6a3830e5c881502d82e60a8c81650638096418a88bd1170b6d46fe39887a69807117c60151bd874e40ba8ddc07b017146e62379120a1eb16ac87a51b780b640ba8dac7d50f7f20243df51af862e46ba876c1370626059a221c44321d90cb618a832c833705ac2c7819aa3670bac16b512f82d6462c110912ea3631c2435f50cf80ae05cc15190cea28715e48a151af88ae0d2288ac16b222946b61c4902ea357163c89b5123887e448a8d4c0552035469e2b085890caa16da8d2c5d70e1218fa8d1c5d909b5468619784b2a33f016c80c47e98e961fa42db51678fd21d2a3c7c65b0b6d11e623c91668e931d2412687d10f1d43ee02c90fa886710cc26d43598b420c7c1ac519d863e016423e835a86b30d7c1ac519b8cce171a3f6c8030fd91d4640087508feb1ff43fa519983de159c1e185f88eeb1dd41265197817e0864126519586be01a284fc16b213d464e0e49156a27b15d489e5191829a041289ec43d22791e4e40a8793056d453e2d0914ea26f05ac89b518f8cf21afa8c2c457230946362b885d70cc2186a8c5c59307da0d1a8c4c54f0c85461618b859b230940360b9900c88a310fc25b444d889a13042285173808e45ca8c3c2e104190cf618e833ca30b44d488e8348a3070d1c8c0c0ab0eaa1ea28bfc53f0c8545f633885730b3e17228bdc4d1099611fa8bcc27105be0a2a84fc199049e1dd684f87748eaf20043ab51778a6e14cc0cd5169863a45a28bac43f0d4545ce895911d228117e62ea85f8a2e305ac0cd516f826e057a87dc5a1063e0e3c87d50678452419a8b6c54b0a9a007a89cc3172272441a88ed11d0f5544e689c87aaa2d70c7c2b8838b22d30f3c19d43cd879a0f1c26d514f8aea453a8b3c47309b5459610c80b8a0d30c7c2cf838f20d1458e09b8096a2c30674361429f807644aa14cc299053e0b5a8afc6f70c3145760a690dea2b719848a545cb8716172a0d9c173036545662d0838b0aea17323fcc7ab0c5a1f443fc51578ce2173a8aac075017107e609b807703f202528a9c13701c545461898164a27f05ac01c913ea29f0e2c2e3514d862a009c196514b8bae190a8a4c6610b3a190a89ec31d2279451e3308642a28b)) (q (ReplayFast.packedGroup 6 0xd7c01f82671e5e3c941f191ef0f4e1ea43a687550f6e02247338067001a3d1c01f91ef0f521d541f187b70f4e1d340448e67201e101c29390ed00e200bc75e4267807e09b41f182ad06be47bc3d3900f0f521edc3aa874d0736099c04491cf094e101c1db8e5f00ce3acc00691629d670ab41cd835f1d6e102c3258a1f08ae3b94759859f1dc61722136c2ad072609b275dc49b143d3ade2498a1e84db1b6c36a8f3722fa3ce2102c005055a0d7c75d83e300820814786858d068e1e9c3d4900f0e9a1d543db826d1e160e5c78385610112398429890ed0966101675b8423005e0cb2136c48b22a5081602083e3055a0d7c8f787a70f52403c3a687550f6e448c9128f3b072e3c9c0448e6900ce00340078f1d1e8a08140858095076e04dc75f802f0652108c259852702ba1014325826ca44b0d7c8f787ad0efa01040cd5123a39e1b7408b8ee09d77001475d8f09a3a63c2275dc2ad000a489475d8f3107223cea75dd093064a0d7c91c83910b1e00fc0cd86d91d76448c79b5239a3a63cba912c6dd1e62474e0278066a2a7493c786512f877a4202849d12f0722424a897cf2f071a3c92851c6dd1e61101e85c90a3080d3cf678591cf022e3b5a76dc52721d9397e72f8a1e84cf0ab41cc839b1e4a0f8c8e78f0f1db501c6338912f077a3d1c79e8071040a02ac10c8266a25f19c419583290ace15ac2118f3d1e8208148894f21860a0b5a78ec3bd0ace0c9c1958423005e454c75f408980e600b41df80a90112101c0a2812f1e27149c0b04f118af60cfa787c457143d1c2e2d3901a800b0ab41af800507360e4c0e485c50e163a047828f091e161b6c36a83e31e223c4c8f88f0f0cae288a385c70b1d123a1c36d86d51d1e3a448f88e8d23ed1c2e01f870b1e5e44bc78c470b9e3a086c85286db0daa3cdc790922f23e21c2c9118243136d3c7678b91730db63c7479051d189e21122852c03f225d424e1cb8f229e3f1f849004f1d807e3c5c78f903123e23c72790c03f1e7244bc7904e65a356197c8524e638ca6197c78e8f2123e23c7a002c2ad06be00147318e8b1e1a48f47988391022e3cea731c2ad06be39947318e809ccb001415680651cca424c2c3858d20363c22849d0931e0e158401e835f0dba1b4c36c8f0b1e263c441c886791e1246c41f18f0f068e194c88b5093872e045c7854e65a3a2163c01e835f03361dec32287ab0fc247bc08b8e6507223c8c90086d30ca63ce436c90931e6947461af838d072e00f40cd877b0f5647bc91c4005855a0d7c0028e811d16398e7318edd9d0e1b4c74891f71d1a1b6475cd1f11d1d398e1c886dd1d110016156835f000a3b5c731923d1db9398e032901d24490016156835f000a3ae41ce8e6323a23c2478383e3008216341a3908d0fc2480432986d30db23c3c78991f11e2147468fe803f22e21dec3228ebb0f561f848f78f2324021b4c32c8f390db23ccc8e88f369d771ddc3bd8645201e1eac3f091ef1e463aec2b09201005e1b4c32c832d1e721b64799842322863cda75cc0051d720ab2002c005055a01941af8391071a474c79d811d1d7e031486f813701c204240a7827106ba0a9a8e9d1d3249f1b7478551d3807e1b74732ce651e4945de27983d09e8f0edc1de8099040a3cf2732c6d31e86163c8b886d90c8a3d043f08679240246c43298f3e800b0ab41af80051cc63ae47328f471e12474c7834e659cca48f47304f47807e47f491e92531e453ae61af8e63072e1b74797923d1e15398e798923d1e191d4e2eb87dc800b0ab4032835f07220e34731800521be05143a98f0b1cce3cec01f858f24a51d4e92786dd1e1a39a401f8073005a1d4c05483e52036169c7a347538ea61d54807877922ee0caa002ceb9062a3c2c75e8e671e7605ac01f802900e6472c3cd879f0e5a1d3c06980049d73047436e8ebe9cc73c9408e8eb921be0514731524f877e1b747344e639e4e3c1c731803f0b1e45c403987790eaa493c0545253a3961e6c928c64522e1493e1f2901b0b4e3ca2926c5b72402157c36e8e851d1e442c744524ba1461022156c2ad247f0134034521181ba033a8e5c02d2395424e8f88f36855b424c84382ad247e41d47438e810b3639f402190f10ef61eac1a48457242149262b5832ca48f40141935245a2e244741a442ada47e3a2c84390931cfa3a041568e8723ee49147465243887a0cf2156c2ad0da63a4291fd21f2126421c91f92432446491650289dd01de0aac4b285a506060a940aa82790a461afa921d093140549060af825f012948fe76e8ed7247b0f8c8fb400b801602aa919c5750675424e8909092a3fb163c2cd8f30a3f709c41465093a12647ec8fe8e8920ea0da47435093809a424403681c1212548662cf85cca3f7421c91b9093232648cc90c803d24720da41f18f0b0b3643c48fd877b24771eac077834aa473045c7975237809e01a2771c5750ae63b6c771802f090d3b9676f84551dc948d613980cea4673c641b48f16a4630704026806aa45f167c8c7400b8eaa002a916d11f069148ae22484d107a5474e2c683e3008200b48e991caa453115c61652278f6e1e7a912cee10da63b9272fce5f08ae399a8dfd1bf068d488e1f283e31e69488622287daa43f013c1ab5075809e41d290ec98507ee262a90dc52302a9486676f83691db9485e1d88080a42b) (q (ReplayFast.packedGroup 6 0x39ec90087e1211a01347a08eb7068d407680e923f1eb940765fb8f771d0e1b647db910b1f1a0ddc73291c51d61406674390191f6216242c68fb523b63e6a80cce87073640647ae859b0b2a3e6c8ec8fb4a0333a1c1cd92309e9300ac0f590889e8f00bc0c04f438736071c8814f3f808645c275bc0411d623adc79f80669e832fdc7bb865f0b1a01341f083e31f6a3ac475b85d31e7f06e47a544bd8f8212f279ec581031d3cee1738fe49e6b15dc0c64f33a08a1f8c2db4f19806215bc79e4e879f523c647438f9b1e661b747d88f4b00963cec2b78f349e7b3b8479e4f3b8dba3ec479d8f4a9e7b109c1964f3b8096019c03481c107323d747c6803103023ce6734876a9e6f43c47ae4f359f1a0e640344f339f523c1478c81c7239d3cc6176820e9e5b115c1b483489e5716748cd4f298ade4224805832c9e4b0f547444f238b4615dc78fc1b30362063c7e9818c9e3b160c0c74f1b940a03bc4b24f199f52045c78041bd837a01ba78ac58303193c36100818c9e17066c7d84f07809e40fa5fbcbf71f36013c7838fa91e130e440344e8da27a3e325fbd1c71eba3a34034806f009607241558fb106d60c4c5fb4e8d9e0e3ea41cd8fb11d1a48947584f07822e3c04025806703923c1636e8fb09d0f013c03483931d0e3ec2746cf071d1a07247d891c5072e3a1a746c0491e0a3a347c6839700d53c160248e871f623c14783ce8d1f193c161cc806a9d1b012403381c91f623a3473d81c31e9600ac2b191cb1dc31e8c39d81809dbb1f8c75fd04503013a3603a8e8d1d7a06f40e18f5d1e96163c75f8f8d06ee3ada75fc049232a158c2c780490b6e1f846648f9b071a01a275ec04900cd3ade01885630b6e1f8c8079045065642241db81e921a53a3602486530cbe3ed47bb822d22a93a261df89829d0f1b747d44e8580620602732c58f1cc90f6e1af83891dba3e321eac3d509860f6a73ec7091fed39a632290f09cc7166c023821d07c2441a664c59b008e19148b28198998b183433947e584721e9e2d4902a8ba708e48624439a412472a219c30305510ee621c8432855b01148d740718b5a4192002c005009a01c403342058cbe4802038c0711cfa3a1c6628cc9000a0ab41af81c1037a3a2c741858d0cbe49343f187e10fca403c84687b70f4e3a241cb8e850ac208141dc440b8cc6452a1dcce8d0ba60d1c20584090002141c27083b9065a104476b47a78dba3a2a2e9ce8d143d02a61f1898480e3001403881c11d0101c6038804107c6001402682ad06be3af42e983971cc635446a78f270f4e3b94734806701520ef47a289e113e627340ce82f904e20b7c16b81ff83fe176c31740a986be0f8c0208ee51cd2102475b87b3000600bc3a8908d01523afc1a28145026e058425883e300823b9473484091d6e1ecc001802f0ea23afc054912d01de3b82772c02d077e3ada76bc5290f221f5275bc4090f6a1ecc807908d24191e9e002804d00ce174c156835f000a01c475e83971cc63c6c29891f90b5246143258f2700820f8c76b87a70f52403c3aa914b1442086420080ab00063ada76bd1f90c960d1c2cb8f490e12458405e4eb79dae0ca2731c04107c616341a387a9211a1fd43f08ee51cc648042db8f051e5214d475b4f05a40216dc2af86d31e5647c47964ee58cbe398a771c041226a087c8c045d38ba63cec03883e3000a045c7708a1f08aa04747a488031d7d174e03882ad1d7a001436e85d29dbb194c9004ed984e20a2a75ed1c7000909b62d681b080e30ab475e8391091601c48498561000a0d7c8e3826d1e2d3b5e21184b29d7b39f48518f2e815f078c2ac40ad815e001c0564ebba4960d1a731cf1b1e2a163436986d9068e398c75cd08d1e3d174e02083e3068205cc1af839d1e763c6436986d90b1a197c7a18f41068e16b43ee91f10f52174c79f87f51d6f087c3164eb3888a0cfa748c21f136d3a0602680669cfb0014026901884db197c36986d91e723cdc2d6867923e21afc911826d1e6939862ef862f80ee079a136c6ff0b12087c317904d0b6d01c60388f3107363cba038c39107263cea002c2ad06be0014038826d1d023a0c8e98e870b36473c73e8e611d120e6c1cb8e8b1d0a197c90087e10c8a43e2730c26d000a473c73e8e81055a474c743859b23d60d7c22b9244880b49443f0426d80e20014156835f04da0f8c0208e911e0a3acc785839b072e3c34783858d0cbe15841a387a70f52403c3a687550f6e3984205840900ce149c1db800d0966458c2024eb39d2209b41f18005239e3c3c76b4e619e0e39849058073005a1024045824901553a461368041055a0d7c8f787ad0efa166c89b82ad1d220e6c0388005239e3c6408b8ed89d230ab41af826d23de1eb43be859b008244dc156835f04da47bc3d6877d008201c40cd8f1a9ccf149c0b2426d800a09b47844e5fa44e472a136c071000a0ab41af91d31e2e09b41cd83991e5e3c8c72f922301123ccc1de865d0ace129c20687b5201e12841934e5f855a0e6c75d8f2e84db3c5c10d803f214e47f484f4267888e0392044c59d0ae219842e44071800a0ab41af80711d02099c0448e8907363b74745426787220e4c0278e891d161b4480e8e90840b1b4c36c8eb91d21022636e86db0daa3a2c747917d1d2101c600282ad040a0e6c79e82ad040a0e641c9839b000a) (ReplayFast.packedGroup 6 0x19a482c8806a2cb424c7805059818219a48bf4fb5818216a47588bf71cae3ed482c835f06e646dc7cd505997ee395c01a90591e9600940315059818208ac2d48bf71cae06dc0d8805723013ed6060822b0b522fdc72b8eb1006a1d0c8468fb51e9606dc0d8805b1f360dcc2c691ec9f6b2fdc72b86f98ac6009418640c9887e1a8437c84db1d6e19ec06484209e4b153c29f86a29dc3158c2c486551e663d221edc5631e4906d6010803500c503067da81b51f62194c82c8fa922ca44143f38ee1018239ec7da81b51f6216245fb8e57240216dc7c6855b0abe3edc906843b1f360f6c19e5165a1263c0477080c11cf63ed40da8fb10b122fdc72b9165006600e401d8f5d1f36194c21c8f8d241649068ee8fa8a41711bc1c49090a3bb2fdc08f8e56a2cb3b845fb8e57018239ec87ec02100c541660da8f049e4b00842c486530fd31fa40314ee1836a3ec45fb83851cad3ade235846709b503060da8fb117ee395c1c280c08eaf0edc195430d9d7e1d12060c1b51f6203047a5856320b23ed42c4865303f33b742db40f3a25a108c770832c81832fdc72b91eb17ee395c75b8f9b063e05c40fc8eb100aa01d400f80c51e0200dc82c80630e861d5c32280c1036a3ec47b6830d028a114c079430d80aa02e480d82190b5e3c920fcd059061a07e47bb430d97ee395c01a8fb5036a3ec42c48655043e018c3a391050f1a1f9c12692010b6e07a47c6855f217e0a247db41f99c0237fc100813703f24774142827f21260b5c780830d029e057a87bc2212405416675b8f9b036a3ec47da8bf71cae00040018025004e008c7a58f8d1daa160c329920b20b23ac487b820122ca06dc7ae8221015643f490150f79f6a06d47d8865317ee395c3398a09071243da82cc07500aa416410086731445416682c8094a4173adc7cd8bf71cae009c7c680251e96008c76a8fb507ca3ac403a80550172415410c80c51e02482c5fb8e5700463b540138f8d004a3d2c75b8f9b0b063ed41f28eb100ea015482a80c701723db418381b51f62194c2c48e011bfe16dc2af8fb7088a0a24350819105de07ec16b520b97ee395c0138f8d000206d47d887e10c8a480c7ae81150b5e46b68d68fa89e4b480c7ae4eb797ee395c01d8fb5036a3ec42c48eb71d6240c41f68f5d1e4a428288bc56303013c967da8eb107da06d47d88bf71cae00947a58653130a288c0db86729d6f01d45fb8e5700763ed40da8fb10b123adc0118ed522c60edc32983e11d753ade5fb8e571f6a06d47d8858924153a362c4865307c23ada0dacbf71cae06d47cd836d1f6a06d47cd8f251eee3a347318f5c9d1b3ed40da8f9b0b262fdc72b92411c0237fc0298f231e96009490541b597ee395c0da803722063c020dad117248201545fb8e571d1a06d4013904f1f193a365fb8e5707060de47468fa8836b3c947bb8fb52482015418f8bf71cae018c3a287430e8e403c322878d222a3d740b992551cf601d40da801f018a3c0292bd2391f1949567008dff207e0e2c7c692391e963c8e0dd8f22a4a715d482641b581d63ed47928f77222a3d740b9924100aa168418f807524a640ac00f8277055206d405f51158b2a4452929cf251eee3ed49208657043209340f4924f826e43aa920ceb117ee395c920802700463e3476a924da27a43da925c5730b8d49065fb8e57006a3c947bb91d91f6a087c3a3878d0cae093a8eccbf71cae4764031518182263c02792d1811e4948f602c903ea3032fdc8ec8e56a2fb0edc8a9c56f065543162ca802122a53c967da8f25037e3d742ca81c51e962fdc72b90c51cf600848be9161241a4602912c56d030145f61af8bf71cae431473d802122fa3ed40318745201e48e49128f8ca47315bc9075157a0863c02792d1571f1a43147928e7aa2af455c8628e7b1f6a2fdc72b8981244b0e2c7cd92238b264836010920b87c242828abc35f22ad48261d785e2a3fb09c415451f997ee046472b51819f364604758517d97ee395c01c80351eba419c75850c597ee395c8ec8fb5218a06fc7ae8bf71cae07147a5802522c245f475851cd80a247328bec07517ee395c08981191e023b540a68137248143165fb8e5722fa3d7486290f717ee395c8338eb1006a3ed48fc8f8d004e018c3a1908d226a3e6c1c79156a3f32fdc72b913d23d7046476a517d9f6a2fdc72b80390b2a45f475883e5044206643bc87550156000c8b091d986f20e0c08c8f8d1f5244f476a517d97ee395c862917d23b23e6c8edc38f21ed47667da83e123ed45f68be91af829a466e0288f6ca30b0864883518180aa40fa8bec19305562ca2862cbf71cae0db48628f9aa2cb2fdc72b8025031a3d2a88bd1171da945862ca803922a70884891c063215e066288bcbf71cae043c08d8f0121f63ea2881cbf71cae43ec87bc11f1f5143b60878f00a18b2fdc72b9159214f0de47c650a380ae3c8a849cbf70226395a826c38b067540762d781b0a0332fdc1b68e569d0f197c1b585b697ef3a1c5fb839b210e3c0480c8f8d227a413280ccbf7203a071c7a580310ade3a1c1cd92311eba406479f90659d7e1dda826c1111da9407674390f717ed3ade88b834697ef3ec474386d91f6e442c7c68bf71eee406432f8377240210e43f08e7b203a0e447cd8eb71eba39947588f41809201d46644eb786ee2fdc7bb865f0872)))) (q (q (ReplayFast.packedGroup 6 0x1bba7aec2f70e063d2e7de814a9e93169435f4f398b560d52785c62b0e093c16165820e9e030b141074ee789ce1a343794ed58d1a3f2a73dc2fb04811f1e3e3881c9caf16ac8ef4e1b876a136a664c20d03be185a5fbc0eb0d520aa254fc19d04751f7e5c88c35010e2a7a399c05906ad172e2e58733008e011470d47338b9638ac0218e1e8b9700dc01c803b1dcd11ae2b78f48861b0e4c83a41418aea172a073c5730aea3e2a064c0e7024e050426d40c188d6030473d830d019111ae8fc8ed5018233242b7856d1f1a48847db40c99e0a39ec78540c19e962fdc72b91eb01821ccc6648eb11f3603243ef81bb1eba166c73d846b17ee395c7808f8d06ce44c479c4f0181922fdc9268e569cf703043998cc91d623e6c06487df17ee395c0128027004600847a58f8d1daa39ec0b881bb063a44f403a90191eba3ea47fc8f011eef01447e34cc9819233241ca92409e6f166c0cc4e018d461a7413891b288631e543de8430999303043998cc91eee08b43998bf71cae044c8ab4cc997ee395c7c680270e6643b47cd8cc900a63d749348f3699933e348768f9b17ee395c013835f08d61ccc7008f4b0ade3b6c73d80751e6e1d0c3998cc901813cde1af8f0b88d63ce276dc76d1e91332666480b904723d72700cf8d21da3e6c5fb8e57004e03243ef835f08d606ec79c913b1eb911ae0648bf71cae00dc01d8f0122063e6a064cbf71cae032401d90ed1f35032679b8f9b01923b5406085a70e6601545fb8e5720363b6c06491d91da903267858f4b0e663cdc7cd80550182169c80d8eb11f6238046ff86dd0db23ea47db838908d612b42c08289103645d406480150a9e0ed482383d4a2bb031c13e4f3797ee395c79b80271f1a008c76a80211cf63c2c7a585831f621b649355047a4ce064279bcbf71cae3ec41b9858d1e721d0c322908d1e6e0d223f2c0530fc904360a68051208e0432849c05123213cde229873317ee395c79b90931e0204648ae8ed49e6f1ccc0298f369e732fdc0318e569e171f7c3998bf702f23c2c02981d09e1743b47cd91651eba3ce4785516597ee395c3ef873301821f9411c81131e02479c40a5117804a1db492a50ed8e66015406085a720362fdc72b811f02263ea42378f009e173ec45fb8e57004a445a3efc73301822fdc72b85d31eba00e43ef8f4b004a3c1403187430c8a3c2c060873321da459402a91551cf63c145fb8e570ba63d7401c87df1e9600940318745201e3ac41c59256a3af163c2b1865f0b6d45967828bf71cae030439985d31eba00e43ef8f4b004a018c3a186450e8a411480790ed1d620864116920303323ddc7d885331e920e2c8448e7b1f1a07a403a832b076e0262876cbf71cae1f7c7a5802521da45943b58180a2cb3e6c06087330ba639a47ae50ed8fbe3d2c2b18fb10182156c853c59d0cce1722782c73301820d7c75890191f353ac602a91d68fbf03045fb8e570fbe3ac41af91d706da3e6a758c7df01823ac47cd85a7203649747828ed5235a3edc0608eb11f361f7c8eb90a724de3ec2853cbf723b6395a782c7df1d623e6c06085a720362fdc72b811b1f523b6e23790ec9d632fdc72b8eb123d53aee21592489d6303043ef87330ba63d748b280c50b362fdc72b80390e664644742c45324891f7e399805122c9174e02985d28e671f7c7828bf71cae3ac401a8edb1f1a009c03187450e9a499409781371cf601cc39947df9e0a2fdc72b8eb1006a3b6c7c6802700c61d14822900f24ca1f7c0898f0120fa3a142118f4b065a0a242b58fb68fbf3c145fb8e571d6200d476d8f8d004e018c3a186450e8a403c9328ebb1eba03a435384231e021f7c1964f0597ee395c8538edba4ca2fdc72b8eb1006a47747d4913d1f623b6c7a580250df249b276dcebb1eba49948ee8fa9087a3c1473d8eb10b064834921833d076e3e6c1af90a507c63ddc76d8406a4d73edc144844503220cfc933c09301d13c1693292671f623c149108fb724d649be36b8fa8a4d7499c7d892651e0a48847db855f17ee395c7588021006a10f419e85831e9649ac3a2926d870a018a935cbf71cae008475f4f059d763d745fb8e571d620d7c0da8743211a3c147d4838923de3e6a782d2671e0946262a49188a4cf499489e8fa917ee395c9338f9b06e23aec7ae8eb1036a49a67348742a4cf49941c5913d1f522fdc72b903f00b20454780526597ee47ac72b51d99f522fdc08d8e56a23f447c85c51818b060cf27dac46f20353aee5fb8e5723022fdc72b8fb51eee49947a580251d763ec4758803523b21d1482292251f6e047c08c8fa91daa44f421f8f8d225a15bc7a48e7a9d0b15bc74252659d763ec47008dff0376428c8b2526385ae498633e827ca4bf160c78f51ed8ac647b28d6c5810512063a75dcbf7235a03042d48ebb1f36016c2d9901b205e0e9c92ec46f22c946b606085a91d763e6c02d91aca4870e249214ebb9f6a3ddc75891dd1f5249747c6865f1d7549762c68bf71cae0dcc758802724b70f8c8504ebb97ee395c01a917f1e9616341b9925b076e0f8c75d525b97ee395c906843d1daa0f8c01190a0a4b311ec80d51ad8dba46b292ac5631e9148362c1833ea0db01e4836520b83d625da8f6c30d00c546de3c6824ca2ff16341b980250fd3158c3f4505983ce0b5a7dac0c1045616a47da8fb1037e) (ReplayFast.packedGroup 6 0x36743658da0914f05fc96a8d91025a04ac96c801f0a8a154c15f82d102e208340b98d610b1e4b6c2da817102e6229c0e7882c914f05c40b98397039a229a96dcc9f09b2131c6c283d306ee10e4325861aa5b34b546c88c9f02fe1364263831d063e150c2a88d8507a6362496c864b0c2e1bdc36c8d9ca5b3472c80787e30b1a0ddc90052d5993e136409584c7025a4b5400f831d1b0a0f4c96bc3bf10914b5664f81711a7e00ac15f82d1041a154c0b9916d02fe15c441692d106be171430d908b255a0e646c48c6b00764b543a18062a5a315c496852d582e639a46b0516d825604b48b64bbd84422ef2969c3d30c354b4633685c6a59f04ac0948104a59b00e48b8418383060caa965c3bf13394b2623587710f4248e20bdd04502f54b1e039808aa58b1dbc3c68250a587400c66f52c186be0e147588dc2a557335c9558d68a57f0db41c18dbea57b0cac95dc79d00c54ae60968129255708e405f47f18fe21e8419552a3816e090293dc50d24f54a868b38062a53f32440878c94917f087c126489b817e339a44cc46d055105fe15f82d1042604ac163812d02fe22640b8817920aa4aa495c801f063e226c45f81ef254632dc6518ca719364a8411e8651043a32bc46f81c70b8a314c1b388d6917f0c7c26384d907b20b4409382c7196637dc6d88dc7117e08f46ba821d11b6021c43b48bf8b2600b40dc81bb18fe379c1b3803b00c619548b3920091370afc1688213113204b409581711066007a44cc17f057e0b44109812b058e04b444c92ab113608f40b9801f253e20ca44dd29f025a04a445f889b1bee087c05a8ce2913722fc0968129017e04ac09692af02e6007c18e889aa53f4aec94f8cb2a55722640bf82bf05a2084c26c812b058e131c09683d9063a007c0b9823d118a4abc45f92bb255632ca95dc1eb03de354a957d2af043e086c6bc52af89b2133c26384d519964a9e10e8ce6918b04b409480be913305fc15f82d10426136409582c7098e04b40948d95193e366469f88c503e20f6418e801f02e608f46b088bf044202fc667417f857e0b4410984d90256131c0968129254e365464f92b91a7e07c446283d9063a007c0b9854d1132358444f92af02fe36243b5859b008e19140cc8219017e23240528cce918b34fc0f883c111894ae664f8d9509b204ac263812d02e2415400f83d91b0a0f0c42452b59aca086c66952ab9936323c64b821b03da22fa954c12b025a4ad2953d2ab09b204ac263812d255207b40f78c9702e2415400f83d9063e329c9538915256f0f8c94e52b5831a05c42a1801ea5530afc168821325524aac95a84c709b20f6480192b6918b04ac09688c5118e007a95bc2d102560b1c0968129047622fc44d801f1192226495b88c4913704a446588c711364ade0528cd30786323a95ac2bf05a2084c959c12b025a0c74958c831003d4aae095812d19664aac00f81711aa607ac15f82d1042620c2957d02f255b0e341c581cea5570afc1688213255235d4659812d02520c7418f8db11b8e00b42cd8047255a354c0f5856f21124aac3b552ad9aea0c7c6e380470b360c746d8802d0a8604b4094818d255a379c0e38c7f06ce018c3a192ab8c8a44dc95552ad9aea0c7c6e3831d1b624ab43d091caa55b011c2cd812d02521dec8d592ab833244cc67152a9825604b40b985a9003e0c7418f85430aa24aa46598db11b8e00b49558d53031a06e40dd8c7f1bce0dfc01d858d0ac2018c88287e70b6e192c369863f0e1237fa955c1eb10654aa695184c709b20c741ec81ed118e4a9e1e083bd19454a9608f8caaa547150c18f831d254607bc41952a38256049c6518ca7192e159c0c681b90376314c657802706fe196c2c685b70fc6403c19684230232038c64852a1996e32cc2ae82bf05a2084c64f812b058e04b464d823d043a22fc0f68c9702e2415400f8ca3063e329c0238365209122fe095812d117e22f400f529f83da325a94ed003191d4a6e0778146a4bf16bc02d925ea533021c09a45fb8bf618142ac52978af615e422352958dd6177426d529381ee03f400f52918c1213fc20a84ad065e4a042238fb920ed4a3e2428489082a12da946c415095a1122121c28904854a2e0f08240a5130c7419083d0a50f1a4434b8558984f141c2858c268d47152429e86a2a50b0e9c1cf85a120354a0e0a1922107a94a062dc927f869a0e7293ec4d10996120a93dc14b0ec71d8c294527784b649da93cc2fd06161ca293bc19d047d49d62ec83b4a4e741b426d527180aa1222121c581032108fe12182c5047d49be30483d0a4db0674155526ba3d208f2933c6af24893f263158fc90e0d499620e80cea4bb014c0d75257a33a4244153470585ee145c382524d8afa06327cdc0d11f3540d627586f48f0f027c81a4225844a1da43c35249893a10ba3e5c4eb0f954916208848f08c949062f286fca3f306a487151eb8c0e17f42ac50478a1e411a8f3c8111da947760c28273051541d628a82f720e9476e0c2828aa3b3168c2e351b38c461c128c8c185039545d6138828ea2cb132c1eb51578af60cf289dc1a3054944c626883d6a20715fc19d50ed90261c123e1c7610f8541d63108704a08f1abc3815019841a15f40c74fc785ba13bc2f286f49f6f1bdc1074fb1830a0a327d4c41509013e6e343828e9f1b014c00f4f8b8bda)) (q (ReplayFast.packedGroup 6 0x5e466d820d01aa0f4c6d292a9a31a413e9118db481ab035444d831d057e0b440bc820d025604b4958489b83f20cdc1ac8d9d02fe136416882bf099e131c26a889b041a485401d80212446018c6ab8743231a4234827489b81aa00840fc817f066e0d646ce84d90256131c096905507a64aa496481bb1ad200e403187450e861d3432292c7222a226a964c12d025605c4456801ea53f36d494f8cd2a55300ec26c84c7025a04ac82a83d301aa00840fc833706b236740bf806324461d143a692c72552226e0dd8171025604b444d918d030a239c00f52a989b2131c1e98982a53f174c6b2489b89b20b4426782c7098e13540968129047a226a8cbc5a30b9114de32b83e10811035694f8743211a19143a281f903d607a4010817f066e0d646ce919701aa488c29b8d57231a413e8458dcf1a7647bc97a4dcf863a04ac096904e8a6f488c80781e90042136409584cf098e1354096905507a646346da832b0a6642841f1900319cd035680781eb03d213640958127098e04b46a3905507a636948c683150656372c29b856b222a373c6b482430376340452e808501a9465e0fc833706b2465c6ce529f83f207ac0f4833706b2367487e9197807600e46b48d4703764aa26cec4d90256131c0968caf18f6370c1b69197253e07ac6a7817120aa0f4c1d08d9c81ab403c39880d506514a7e6578c7b1b86465c01d836d0042018c3a2874d258e4b0a8cbc03b06da0084095812d02520efc6d690551a9e07ac0318edb0e8e14cc3c690a107c60fd48cb8cde86b30d64829c12d02560c7c827c173003d336e1bc92c896df0e0c1bc8da886b3336c1ac831f025604b4829817f19b62dbc33085d70ae2136416882bf098e083490592d296df413c6338c5319b607e4168812b057e0b1c096823d1906087432b8bb320aa0e2c1068c6303d62dba5d9cc5309b2131c1e98c6f077e2c545d985c5177d413e0fc8cdb02fe15c418f84d905a204ac15f84c7025a413c64d8039253e4bb41e991ff00c61d0c322911525d632da976d29f209e326c01c81f9025604b482a92ed0f4a32dc977c063215e445294fd04f19b60de41c18ca3195644f487d929ea09f336c1ac904ea5db336c905817ea5cb0de46da504f83f2336c0bf8571063e1364168812b057e131c096904f07a64b94975c5d70cc2186c829820ca5cb0c7c095812d20a600849728d65259234ea972c0210072018c3a28743208a191488a8d5708d636d2827d04f19b5482e330914e99b70cdc0fc82d102560afc0968caf18f635c466d8dad20aa08346a781cf2415336e01c8021077e0de403187450e86403c322832b0a661fdc0cc8cdb19bd4b7664d8d791ad24b8c66552c5a2da171a950c23d118947fe01080271945377e4d88999049227ea485c12702520582467c59321411e960128021192d0a7e01d87a5053d20c62ce863e8d1f31cc1b28c6e866f05fc48585d7119e0d7c0fc82d102560afc16684d5025a357c18e857b20aa08346ef8c5318c607ac015925506d60e043b78c7318ee1d3c2d38eb123fe315c23692c710620edc2ac83370c3a1a3c3424ddf870a233a485c8cf025604b448590551abf0e141bb8c6e9217233c0fc838518a6320c631865503d64b1492a48cf83f2233c36e890b1956197c95092eb192e158c01292e5220a1f9c2db85870b164b746af490b919e242c6ef812d0256242c0b892e9863e007a6b6c65f1319336e10c88c4921707e446786dd25da4ba44858cdb0cbe4bba485c1f9119e4bb4974831f1ada1b74095812d1a96197c9788d570b1210e46a183891216007a978c1f90cbe1b746a588cf25da4ba46b692f10e8a403c8e58d4307122822976c0210b1a00ec850911725ed35b60fc88cf0dba05fc32592ed004235b46ef92e90b1a45fc85092f787c64bd68018cc6a5d316cc26c84cf098e135490a91171dc200e401a8dcb1ad2335c0ea85d2a57336948bf8d429bbf00842d984d90256131c096905507a60e846ef8da50b1a4284702c3e31c09377e0b8812b025a0efc6cec905003d35b6467817f03f21b74976812b025a0c7c6ce8cdb20a6352a66dd1171dc200e401a8ddf1ada4ae466d4d9d82fe07e436e88cf25da192c97792e91b3a044c68952f38a9e1872978c021036a018c01c80371b3a345495c8cc0a5df07ac92a91170ede00d401b878d049a08646ce88c519814bb63258cab25424bac64b8563004a4b9488287e725da16dc65185890b160e2465b8d5f08da47fa976d1a70cc632da972c063006e4b92975d2a125d30c7c973c12b025a414a972cd9d19294a86095812d194e4b942c6803b20aa328c01392a124014b9664b8ca722ff00ec8bf52e380e63b8e1f68ee2a5bf0efc50b48cf919e31bc36e8c7718a607e432f92df08714b8633185a523494b7e2c3858b0b1a322c63992dd88da406a467cc5303f205fc168812b057e04b482a820d18c607ac7708c830cc60c74095812d0cbe233c00f4e05a006334a6afccbd1abe445c7708039006a38146c092b919dd4b6e01d8348a5b3469464552d58bae42c2870cdd32286373a0fcd2d51b221b740fc4d9d825604a4237810483f307e46c648a7825604b42aa90e083f34b546c88c9f02fe0b4409582bf025a4b6400f817102e615142a9820d1a7e358401585630b1e4b6c45381f90a8a0d7c1c2836b067a31ac6c4843b23aa) (q (ReplayFast.packedGroup 6 0x1cc0198ca318f616346e78c5b018600a41f1836b109646fa6e7d1ad0db2321a651c2d1057e3cd4044821291b307a446c4b8f817e22fc46e81a913370f8c4f048bf813e31ac16882c718ce08ec45f48dd87c626da46cc1eb249a318a3dac3ed17850dee1b88ff886b3066410c80ba842f3f344d941f9842e07e41b2837b1b7d085e6d28dad06de36a20fccdc306c6375a05fc0bf042e05cc46d81f9025604b43da8359038206e497488d91b5a353c6e183bf005a07ac2b7908906c2402c19548d989b2133c26384d50cbe246446c91cb08721e8c2c6873b24aa485246ccda51a86163492a85631e650d6610b817311b6236446e835912330dac1bb8da486b3237446c821706b216a40d882190f6a187c0b988db032624646d2929f0b1a010403983e323052466096812b042e05cc00f81f911b2197c1ac87b509b2131c46d83d302fe0efc331891a91bb414c10b48d982fe085c26c84c702e6236c1e983590112174c3da812b025a36b41df92e919be370c1f18a0e8f6b085c1ac87b50ba605cc647812b025a007c18f8ca707c622ba3dac0bf042e05cc46d8ca303f207040dc8caf192e00c42b0812b025a007c18f8ca70b1a3b747434359817e085c0b988db03f2237446c81b906b2325c6578cb7194600c42b1837713350d660fc80bf042e05cc46d88dd11b206e415f82d1041a136426383d320a62e3c3da83590e920ddc48c47b589b202fc10b84c702e6236c1e988d9057e0b440dc820d20a61ed44cf4b8f9b86353c6f58dad07c207ac1df8b8e91b3085c16882c7025a04a48b688d88f6b1ed49658d9d9b4a0f846da4b918722120a4cdcedd234d24660f583bf1a9e355c72f853691bb02fc10b82d1058e04b409481c10b46236695181b086b30d64651400787c20efc0034217a006085a466c38d1d611d2626c84cf098e135465381eb2429085e15f82d10e9208340fc817f058e08ec4668217255e0cdc43a81eb117a49543b887a12566472c95a48bd99be086c6b848759a76086c66343378bae452210bc1f9119a0b1c168823b066e0afc3a4820d017e049c10b854d117a21d40f580871a8e23648f0908a842f0cdc26c812b098e04b446d83d3042e007a46dc12b025a0c7400f48cd858e0b4411d833703f2329c64d8c8f04360c7c095812d106a007a45fc3e321590cde801833703f205fc16382d1047604ac096916d003e154c41a92af0fe7198c32147df87c6331a3d9ca01128e021c4cd442985a20b1c9504337a0060cda1acc1eb1a850cde2a882bf05a21d24106817f0a861364263831d07a6186c32581f9058e08ec19b8359255e4634214474983f205fc26c82d102560b1c263812d02e241541e9916d003e085c801823b066e0d64957914b0c961984214c4291ae2332c6b2836b07c6010477244298b36086c66983610872337a1acc8db11ba0efc1f18cd2866f326c64783e30436237210bc31f194e4b5c6d240d58b36428205fc2170f6603541ac8429017e05ec1df92b7194d05ee7028da4817f035410b87b308520fd41f881f9076e0cdc1ac8d9d02fe1364168812b057e133c26384d5025a4154106918d0f6a02fc90a8dcb03d605ec45f40bf89b2133c26384d5025a04a401d83e107c6355c67381eb017e018c10c87488f6b373c65347b3825604b43d2905523fd10a610b83590852329c1b681f902fe0cdc6ce90a10b0e164c2cb8cb7197a1d3633091a48853085c06a83b703f20cdc1ac8d9d02fe0efc2148da506da4aa40fc833706b2367406a83bf08521d3410b8da506da05fc3d98661209d1ece15f82d1041a05c4095812d124a007a3a6c3b702fe15c40fc82d102560afc096864b0cae10046da85d70b3a463431f8617041a1c440b88923003d10a610b802103f203541db833706b236740bf82d102560afc093812d20aa08348c6866d0fbe195c1ff8d571b9600ec85085331db5085e06a83b703f20cdc1ac8d9d02fe0b4409582bf025a314c63983bf18de41541068c63231a07ac641865707c219b45c840d582fe07e419b83591b3a136409584c7025a0354629842918c641541e98c6f0f66085a003c361005a102477287b5000e1d3404547b38b3a19840b88571025604b43d987f31236007a3f9c5d70c7e185c16684d507f61bdc8d287110d0a24642ac47b3825a04ac0b88915003d085e6398361005a04b40948c830cae0f842c992e30a6e315c3da87b3017e403c3f98219042e0caa214c2bf05a205e410680d518a607e40f5817f066e0d646ce857109b204ac093842918b62334330859d231a171c83d80e2919b31cc095812d19060f8446488cb003d10a615f82d102f2083462981f903d60d64639842919060f844cf4429857e0b440bc820d18a607e40f5817f066e0d646ce857109b204ac09685d70cc216748c6861921160c742e3907b072a31dc00f88cd08521bdc643489b8ae2420a06ac17f03f20cdc1ac8d9d0ae2136409584cf098e135409680d506be0db41bc8ca71b4a415490a81eb113622fc6e590838cc2420a45fc12d0252195c45f824d2266335a44dc02102f705ec3c540d586b2035444d8ca69b9f0f8465b489b807604ac096889b192e41548ff8ca300c61d14807832b0a664adc850489b8076009403187450e86403c84691531946373c64d91ef253903560fc833706b236740bf84d905a20afc26380211136) (ReplayFast.packedGroup 6 0x19141688cdb063a0b1c3d98d750476072c8d5821b16260e2c6f347b3825604b40b9805b003d1db61c58f2a845315bc018817f8eda42220a0c0e7196613642638229028205fa114d00300a635d43d98d95025208a411680ba8453371c2cd80472006012463f836d025237dc1f09185017505060738cb3063a1ecc6ca8229025604b40948055016a007c8b6822d04ae094c6fb81411bce194c45a47b38336039c65982d1057e091c1acc20f0453049c09680948337039c65984d90256131c096819b01ce32cc093812d045234b46d88d0884531ecc6e382291aea039c65982d1058e0d6467183e30f72365411d90ac8f73049c09687b89a1336543dcc20101290d660248c7f19b608a46ba87b31b8e166c01987b901ce32cc0948d090e8619141ac4d098066018c01181151a12449c6ed4db18f66371c3dc82291aea01448528ce299b7039c65984c709b205fa3d9c059009e1eca3dcc7b9161731fc1edc38506f20e0c8c18de71b62376c696913d07b51ee63dc835f057e0b340278dc706d60d841b48de71b62376c0e38577227a44a4489c28f031d1ee60b8812b025a415400f831f1b620d846e342298452013402b87b39a5a044c63f43db821e3422114c0e7196604b426384d90256066e82a817f87a24302073c08301ce338c0cd817f045235d20cdc7b307b631fc26c84c701060f5c1af8379209636c20bfc7b307b631fc0738ce309b2131c04183d7025604b40cd8de70f7205fc82a81c51d1236c23dcc0510f71066e1ed8c7f004200e403187430c8a066a3d9c3db18fe00846a987b31bce0e144898d75007247b2489c0e719c6020c114c12d0252014c0bf822901691ece0738ce301061ecc6ba906700a602fa3d9cd53122636c458582d101060afc10a87b2961715d426c84c701060f5c1af833a8f670f6c63f803900421364263808307ae049c03187430c8a1ecc1c590f11b8d244e1ed8c7f0042039c671837919b648e46ca87a320ce1d2c6ba88478072018a1edc0e720a6338a073c4d9098e020c1eb812b025a039c63f83db07c6371c18f804f122636c41df8847003d244e02788db071a151419d43db81ce31fc26c84c701060f5c16882bf024e133c26a83db009e012c6e38d2d110236c472f821520960e5c2408f0f1bb523261b58de687b71364263808307ae0f6c6d88881877e283a1edc08305a204ac15f8127025a236c82a88811226085404388c881cf1364263808307ae0b4415f812701ce0f6c05f821300b644cc6e343db81ce00d426c84c701060f5c75f8df707ca0f6c58584d9098e020c1eb812b025a2d341df8db1209641541af805b2446371a585c08305a20afc0938215169a297c0438b0a87b706dc0df8d5307b6379a75fc0e70042020c8a488d9036e06fc0da8d531bce1d142b18ebe91b3236487240e7810645240da90af01cd452626c84c707ae0db41c283791b8e379c9298db08b3319a48a740e780e600d46ba910d1bee1664696802109b2131c04183d7058e0b340da87450e86403c822908d229247bc10d8dc71b2a169c87c8de70cd20a940738d53038a050459583bf1b61039e26c84c701060f5c91c92251b62039c82645999aea008401a9183036a1d143a1900f211a47bc6e392510a66163c2cc8de71bfe46741c5920f1b61460e1b683850706371c6f390fb1bb54436110859507ca44328a4c645032926d610d89b4a2670f8c72f51258a2e052a462c0551189427e1b692c0a10715742db50538092400a827c4ef05ba1bd280ec3e11b11402e6c883731b113fe666f836b19ad3f367028f3387ca0f8c6e54ee580b640721edc38507b53b7627786f49cbf252c4cf8087141d381626c84cf098e135467383e119ad126624c80ef1a49373e09581272249314e0938bb38252057a5c7c12912b2136416884cf058e131c26a8241130a25e40528ccf19ce4abc1f0805b19ad236602b87b8917f0db491147b9822634b232dc0bf117e315c029805118a631ac32d8c7f03de0afc1688213059a0b1c15289968cb731ac3dc8dcf0cb616743dc864b0ae202fc45f8c5700a2317c0298c6700aa31cc2e3835f0fa24b623dcc65b017e22fc62b805518e6014c0288c5f099e0b1c16684d5054a236433087b918ee120422b8c1291b3319c63582d1058e320c11e821d0cda2eaa3dcc65b11360d7c3dc4775843a1dd488a47b98cb602fc45f8c5700a2317c0298c6700aa31cc6298c6b09b2131c3e88e631916320c2cf86610f7231bc1e992de8cb702fc45f8c5718a6196c10c899a8cb7315c0298c6b18f6074c0298c6700660154639859b03321de43c6865b18fe2364125499b825202ea45fcc6b017e22fc639805b18ce086c163809f05a208ec62982bf1336084c63f81ef1325266e4cd8c6b017e22fc639805b18ce086c163809f05a208ec5c7866119060f944db4b8f917e31cc4cd85a118d602fc02d8c6704360b1c04f82d104762e3c1af838b22962ecc6e7c65719052e3e4cd8571117e31cc2d085c6933702fc45f8c7318d6016c633821b058e027c168823b18a600cc63d858f23561de43c6865b18fe427c32586551906169c8a5465b83de196c12648bf817e22fc5c781a31335328e21e828f03212e3e6358b8f18a60b4415f81291946083463181eb1556029458543bb87761e52651c8bf18d62e3c10f8c83017e015c62f831718a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fce01d8063220a1f9c45247e9876e0f3c8408d848c5b049c096862c836b039c093812d0c5a039c093812d012e02541db83cf03d2082c6c290811a7e1e8c39d87cc8007029c09381b502e61fcc00187f71b96162432a87e9234e15843f187e7201e44141968063084600dc690811920fa34023f4c0e7025604b46d2831d003e14d401987e88fef039c093812d0076163485080630e8a441482287e707c222946da87f7079e1f340f4809a914b16342b08e86800705cc073812b025a00040018027004a008c3fb86550a6a3b8c3fa8053003e0c7495c8cfd0416090c6dc855f1d1914d626c8127099e131c26a812d242a14d46d247f7824e04b46da85351aad1fd6093812d19a614d466347f3836a029c0738127025a0ab43168b0a855b014c80141b585a20b1c11e81b500720ab46c48d992062266c667462d804e00946c28d3f0a6b0f3c105809a855b06d416882c7047a029c1568dcb09b2133c26384d50252429405d8ce6855b163c01c80e7024e04b410e8655222a41243ba87790a6a15840f487f50c5a026c1e78d9c836b029c02f80e71ac235a46bc865522fe34ec0b4c1d30f69029e05f87f3014e014c0b48cb3036a326c6b492231af106d605f80a700a605a43f98cb3036a014415680210f490ab62c780bf0066018c3a1864524060ab410e8d890fbf407485042ad817e0144127c1131a6106d605f80331b2232bc6b88deb00424bba0b4c1b501ce175c05f80a700a2014c3f9909f049e05a46e18d711a521f441ac8df282d31fcc053909f017e014401981690ef644143d5806323fe00840118ca7192a32446e7858d055a32aa0b4c7f3014e06d484f824f01ce175c05f805100a60d640b48d6921f234820b4c0bf014e0144029803302d1102e68c87cf1b41093e05f8053006608642058dc31ad2093c901440b817e00cc2058caf1ae200842cd9122881702fc019805f049e480c6b0865f03a62632127c0bf00661de43bd878d220a018c0108c9f0cbe093a0dac66301cd05a60b48021022634548398d3682d332bc64a8c9b197a0dcc3e840a78fe602fc01980a71b86362466b8ca700e60e140da87430c8a1d448d58d6902d202ac10f840b1b951cc616684d50dee1a120b4ccd71b12329c1c281b50e8619148d58d6902d2102e6c480bf01ce197c20586631319102e2d4819f081505a67998cd6814f029c3f980bf006605a41b9858d0e62015c3d2802100c642843a19105211a1f9c1f18e050066015c66087cf19de333c2c680e70afa004c2eb90b1116a3a1a3d2c11319291cc61b987310042327c64790a519351cc605f83730066018c3a186450e6243c4665475399de11ae2d2846a8e6316341b9925a8e5b15841954169817e00cc6c88caf19be00841b680630e8619140b48d2900ae35c42cd87f682d3039c6c88cdf195e02fc1b692e31bd600cc01080630e8642343f9805f01d61f3c02e8df30b5205a42b6c21908d7175c38486630c8105a61b680330042018c3a1875100e60f8c05540f1833e190a053c7f3017e00cc16882c7025242cc3d28cb300c61d143a19045211a15b418b846b043208ec0d48057033e029c6c88d4f195e337c69481691db607ac03987310a662aac0788348814f0c5c05f80330f4a018c3a18751211a16341a48753198e325c6898073014e03c4452872c8ea702fc01980630e8642342c68349062e1d443a281690ea6333c64f8d1900e61cc407880a68ea7197c8bf456d9b8636243a487cd1a8d11ae05f88db00be073c0d380330f4a1fcc65980630e864234235858d214215b463f917f1616445c32a8cb68adb039c2eb86430c9645fc3ef446b817e017c0e781a700ae00cc3d280e70fe632cc0318743211a1d1482280111b22353c6578cdf1a5211ac76d92e30f9e36b42b68deb1be61d4c6f74cb386da0e146e14c7f998e44d46ab4b0ba01636246678d911b3216241f690a091b702fc0738129130a2e3c4ac89790cc602944c68ccf0cbe337a46cc97704922632464c595222a06641108cce8fe702fc02d805f03a61fca45ac55f0cf233aa3f9c0bf00aa2e3c16380bf00aa0b4402d823b01ce175c2d387f291034b746b047b98b52452a3dac57d0416063237cc4cf05a20b1c12284d5090234946608d151a4234c469b845504421ed22ccc12b025a15442a9801e87b7133c07584d509120b1c168823b199e36246b08d991b423ccc110845f17850d662d28642837f136426383d3017e01240278ccf193e36146c483e31101066e101924c828300c40c140e7825604b40a08ce319b60c740df83db1b8e0f8c073819b06b2007c0358907039223221acc19b037e039c1ac91931bcd0d660df804d1aea050467183db1b8e0f8c1b591f68337050467183db1b8e0f8c26781bf19b613541cb8ddb0336236c02580651a5a120422b8b5a8337050467183db1b8e0f8c42640e781ce32cc0cd82d1057e0d621edccdb037e0e34027916d205d06fe66d831d0282338c0cd8d5318fe009401a83db037e1ecc6ba8b0b00c6458437c8df70b32379a0dfcc7f1b8e0db40a08ce307c60f6c0cd8d53004a42842c685930b36379c6fb8d75037e23621edc14119c631fc01a819b1aa600941ed80630e8a1d0c822908d244a37ec3dc8dc707c6428489a83450b2e37dc22991f11bfd1ee60cd8d5318fe00946ca814119c600d41ed80630e86) (ReplayFast.packedGroup 6 0x1fd2398c1131a39093e013832b0a6615ac0cc8d7c845316848ad417b82f6049c0968d571b6a0094114806303d21d1404d900f22f905ee093812d0cae05ec0f4809b076e093c88a87790ef61edc882840900c60f940138cd2849f34ec6b280252576454a0bdc7751a7608a46b240f18e620a7c05480bf02f600cc008801301ce000c2b88ca70042018c3a1864501e2014c6b491151b96175c330859d049d03c616882c719ae03c46e58fcd04823a42398c29f017e05ec00980e7000615c416882c70f66016402a904d04761e9416682c7054a1cc46b283bf13bd1cc60898d1d19820efc4da417ba1160edc05f8013053e039c00182d1058e1cc40bd87b300aa08ec4d9920b255d05ee05f803301520a7c00180e7194e226c01080630e861d1c32287b702f51cc684583b7017e00cc054829f0006039c1c58ca70042018c3a187470c8a1edc0bd86610b3a03c40298d69234a45046e9417b8066372c32b9115081235a40298fcc8153000c0548021004605ec8ff8c91227a4a920bdc0e701520094013817b0fce350a127c63f0c2e093c2ac417b81ce0356093812d116902a605480d500760d0400180e702f60d1439880630e86423463f8fcd0076018c3a2900f01ce049c09690a11336164c0f4809b076e0f3c8a98db48e6304a40298f6c868b06ec3da417b85a20b1c094823d0176102c1a240a981aa039c00185710bae19842ce87310c2e18641db83cf03d2082c3a680e7079e167433085d70076190c10c87df047205ec114819f0152334a3efc0e7079e00ec03182290e8635943228f368e9b00ec6a180630e8a1d0c8078645065614cc85083e30c86331c10c82391e6e34ea398c0e70e6203520bdc03b00c61d148228341211208a4299817b21411cc6093812d012e185404a462d802642ea156c59d0cc21fda127c7090e61035605f80e700060354078805100a616742eb86610076018c3a1908d0c8a190c31f82191e6e34543e787091b0103c62ce85d70cc20b4416390850112167433085d701e202fa06ac03b00c61d0c32280bf053e03541568057068a164c127434589b2133c26384d521420f841f18ce681ab02fc02980d507c200ec0318743017e014c1a2440b8b26166c6bc43458c8a43c46bc42ad868222049578f3681ab035485085931af10a7e00180e711de36241b682ad068a366414f80bf191e102a14fc0e7053e0ab44778d8906da45a46c2818381ce049c0968097012a0edc0f4820b1a7e15bc0c1434581ce0ab44778d8906da164c3ef42ad804218b464f429f91de36241b68003053e0e546c28027055a167c205916c855b000c14f83951b0a0b4416381290fd20ab41a28ccf00a62c2c3a680e6868b009c07388ef1b120db400183e32142164c3a68d98855b000c14f87e9072a361401380e711de36241b6803b05a204ac163812d114e166403187430c8a42348788d6102e6007c1568ccf226a0f8c6cc88af068a19843218453153e1b123f4c003053e0e546c2802711de36241b68da10b2e1fa43ef8d988fd323bc6c4803b01ce0db414f8003072a3614013840b0fd236842cb85d70cc242841f186430472333a3f4cda10b2e35843e88d191d0a4b3a205cda10b2e00ec03190a10e860f8c8468ccf00a2102a14fc0e711de36241b6800300be36341cf87e9193e0084911829f1b323684647c6610b3a4692585c23d017523be585835f11de0154667831f0f66358401c800301ce226c6cc8c8f193e01cc8864c8fa2d60de46c24b0b91de0154667831f0f66358401c800301ce2c2c6c6838f113636648628c9f0c5a4582585c8ef00b2323a477c31f0f66000c073812b025a02fc00f862d22d636141bc88ef1b1a2c2c647c1151a312c2e6c68d8502e234fc2b780bf1e3203cc67c48ef858e0b3483490fb071e0abc477499b8e8a1d0c822908d068e14cc2c990891aad233e1f088ce91b7166c88347f7a34a1cc23fac66d222505a62b78f46814f035c4a0400380be039c053800306be45a46af8003014e039c1af916906f236b2001c0030fee35c401c80a700be039c3fa81691a9d1fde00180a70fee200618f87b28fef039c093812d1b861fdc45a8d4e8fef00ec3fac7e91b5a1d5e2b78027024e04b403182290e8a07a4807875701351fa607387e7879e43023e6c039209106d60948f6c800706d4001831f014e039c095812d0f661f341db83cf0fce1fdc03187450e86403c32287e92102350c6b281711002007c02a87f48fef04ac09680330072007c0b88d3a8fcf029c0da87cd00060c7c3d9805f02f2073c3f387f700c51f9e07383cf076e1d14882900f0fce1fa484091d71ac91fde095812d006620b400f47cda182029a0dac003063e029c02f80e7024e04b4013802500461ecc0da857b079e45a419f809b0712082c6a58cf5088a1b5c6ad41b582d2350a001c0a700be039c093812d000606d43e68027004a008c32f87f7079e236a3fbc127025a026c1058d4319ea15ec8b4833f087a0e923e6c7cd0e8a018c3f9c0330fed1f3632f80e709b2049c26784c709aa04b480790451616266c84083b7013607a410587cd0fe64852585c05f01ce136409384cf098e1354096857b079e45a419f809b074a10ec0f4820b0f9a48546ad803b0b1a157c03191671d0d266e0738127025a236e95c88b5841602523fbc12d025200ec01c80352555)) (q (ReplayFast.packedGroup 6 0x8ec094897912b22624077824f1a3103c606484cf09aa03c405f804f009612040fc82171b22362468c8d8d0452115c5024217819203c405f82c7009a0b44024823b042e07e402784cf09aa012c2408129117a08a478d824f9a2a086c660422986d60e046df4217809e133c26a804b090204a44d989bb093225720fcc0f1017e013c26784d50192012c24082c7009a0b44024823b01ce226c10b92af03f2071c4bc4217858e013416880490476013c6c48d61081614d20fcc0bf009e0124163804d05a208ec9578747136626ec4db83430e9103c606480e7099e135406a916901e245b4027804d0092012c240800502f607e42ce859f04520f6c37c417b825a049c04a81e921820edc07380d5030605043ab40f181ce45a4078817b00d106fe86080e7025a049c04a860303d20edc06a80a9019207e40c1873b1a9e36b40a0c56f028105ee86080e7025a049c04a860301aa02a4064804f009a01240fc824f0452060a078c0e7019248c48ef80691136012402582291a32045c6c640c981e203240278f0881e3032418f800301e21ecc1c48c6f071e31ec635865f06be319c2c78e652402315c3f080550c8a05ec2d388c52036086423781990086317a0bdc055085103c607880030cb6039c8b480c902f6357c63d417b8cb615c42d080a90b8d03c6001865b0192039c0bd8c7b01e2315c635831f05a20b1c3d98c670476086c44d8c8307ca2ed20bdc00318d603242d9865f0006196c18f80e70f661d4a064c217000605ec0df80e70cb645a43478c6f0ac231cc2c68c6b0192197c74387e1211a000c32d80e7055a00cc1a383e318ae014c3a9c0a901aa073c5a342ad855a0f8c0da8c56842f05ec10b8068855b04ac09689071212007a10bc1bf02f6039c16882bf058e0b34094804d009208ec15687531ad2335c8d5821b0cbe1de410b878d123209342bd910b212e45a40f48ca30e911d4e0bd81bf055a0b1c02682d1009208ec26784d90096039c26384d50ee2332c660836b1cc61f443a98ce68ee305ec0df82c7009a0b44024823b02520dac10b42ad80923624667836b07c6280a0dfc0c91b86000c63d8d9102f60b441638069009a01243b88ff9047622f446e417b819204ac096835f02f60ab41cb81bf1b22370c3b887a11ae205cc00f900319be0f8c42847a18ee242949614771809a01246b890a519bd06fe3b880e7024e04b445a80bf037e01946b6477185a20b1c3b880bf037e42cc02680650092236411d89788ee30d7c07382d1024e133c16384d5025a025404b81e9076e180c0c1873b009a0124025822904760d6424480050ac605043abcda51aca4294669473b825a04ac8b6873b003e197c42f473ba0061cea3a6c04711b5060e69f8d850062060a39dc173049e3f344264599808e40c2156c0c90006039c32d87e7074105ee00182ad02f6196a156c17b01ce02fc03280490cc62e3a0bdc0a901cd0326073866d00060ab41cd839518d616640bd859d01ce175c001839b072a31bc32d835f024e04b439d88b501911cee32d85710b92072c105915e8b33000c156839b072a31bc32d835f01ce0d142cc80c9228612b421f807118b6044462f40c998c600c42b782d509b204ac15f84cf059a13541468c87244a1dc43d0832d1d76108c0648c5a8b330e6c001839518de039c32d834518c60d7c2b885990dee1d343d1873b0e8a05a40f48c5b087e1fd23a6c0310ade454c19683b7084645122cccc8b0d9e321a156c0e70ae20ab48ec80e7113616623a3c2d1057e264c4bc81c704191cc60f480948b33039c39880030ae20ab42cc8747009208a695782288e8f000c073865b22d205ea3a2c0310ade4222398c0e7055a15c4962459985a20b1c11e8c6b1b12358420592c50a6b36240238d99025201240258ccf119234641f682210ef648ec56442ad8cda039a14fc12b025a2284451801e82f731cc6418c6f18ce0d8473140a9824e04b404a80358c1a025a001c0e7000619b40738035000602a42d1835f23e502a60738003006a0d7c44d8035015214d414f817b043a0ab229ac36d1ad10ab6054822985a20b1c11e812901763f344db417b86da372a054c29f0006039c16882c7063e1ecc05480bf00b2015411d8229255e0b1c168823b059a0a944d740a9815203c602a81b48153039c18f87b300060b44163823b045200d41af8003247a0c7c3d9829f255e0b1c168823b006a0d7c0739169059a2dbc97290f5055e0de466983e5174900d6054829f0006039c09480f102f614d41a28d47004a0ab46e586570b3236943ab8033006a3db466b459982e6039c0958127025a0c741e7801f013600cc02981e900c6335c3a3821f236d0ab60bd80a901ce000c0788535068a351c2d181730ae2175c33085991b4a0c741e78559055a185a2ccc7f30ead14d6054817b01e2039c093812d1ad200e42cc8179041614d404d8027076e018c3a28743201e1914194832b2282108c2b590e08b3305ec0548d69007203c40738d470eae1f9c6d2424f85a20b1c842417b81e2093c0da831f0f6605ec01c8035199505ee163831f0f660b4411d829f025a04ac127801f02e21664078800301ce45ac2d0914702f5093e078800301ce45ac18f87b3053e0b4409382c7025a00cc02c8055047608a4957817b0416026c1db8731004e018c3a28743201e1914194824f0846) (q (ReplayFast.packedGroup 6 0x36a402581089b97076c11d8ffd013e187c6e591249bb701340d94dd3801a025a6e7c1d5039a013486847a7809a1e9a079c03101e5372e7de87049b8f03ec89d463d861218f26e1c3071fa1236e30388da9b7f03fc1544db58126365263fc4fd18fd36c61c684809b5b13ac1e086f48fcb148c18587e49b5309cc062828a9b431aec38640a9898e49040544d9d8a261c0a6ccc6a90c3e1c1a6cac18504c2084231ec63d0c76335a6c8c60d042136362be829299f3179437b81f302f20a323f2ccf90fca320a6c4c6f7052136162898f0a9b030d3c2424d7d8e7635e67de814897ef1cec5fb81489aeb05dc66d47878e0a1e1c8924d718dea3fcc14f4d6d897e45926b4c6eb03be0b5a6b2c04900d5333e0498cce9ac31a1c3fb4d5f810641726adcfc30de9355e09582731fa1352e27782dd1a9604ca673c0b319cd354e35d82a89a9f014c05c4d4b9fe63f2a6a3c4c30285350e10a866f041934fe17386070316085269dc13f012649ca69bc057036134c634e828e9a5b02e41144d2981b2007a692c4e71fb53486165823c990f13e46434d1d865e0f5268cc6871a2b0ba486b4d138bca1bc2684c5d7041d340617382cb04fe083267ec0df02cd33e6867880900a608a23f2c7e51012015c0aa4cf58662322a677c2cb057a0b440574ceb85960af41464ce78162007a671c2750d09337e0c6828c99b709cc00f4cd785ce3f447f382750ab1334e27c832f153e111a112d07905e60892667c5010285332e3da829298cf1ae46334cc7833e02cc11f4cc1875e0ec40f34cbd83c20912057cfe7015e0b5a65bc053036532ce13a82d6995f0ccc34d85848d8b150429e86c499571fbc3b74ca785ae3f9c0ef85589947015c4044c9f80ea084a64dc18b0421325e0ee80b8992b433464a80550749325602490cc99230054084467f8cfe1562647c0490451322e1d3839d009e406a643c32f07a1320e291830b0e1931fe06f814298d718f42ac4c678d661562631cf230421317e0ef920898b704dc1ec4c579f960344343844c97870bb40498212974b18ec9044b8f86060b5a5b7c261030a0d141454b0b83be178a564c2e7030a09841a28292953f13441e849b585ce037c0498142933717b481a49938312075248cc1890ab1241e13f821491df084410a81db04d510ce138843291bb06140ea48db85ce095c0c588d983b6083a464c6330c6e1562462c501250506fe1b281be81930dac06448bd807e443245ac58f2105229e26f924891470dac74648a18b1a3a1a44dc1bb214510e61bb843891030ddc732487585ea46ca24cc25709310f6e28383da8edb15d43b6485b8a224a6a41bc5171eb91fde1738fb08feb00e487b47f3805648e23f4c0311e511f9e01f91368e6b0c6c39a44138636104a137c16f04dd0eb618c83ac8e930b643a4473b8a2e1cea14fc2dd053d1f7e01891528f9f011c79b47b9805e3aea3d9c5a724b101c623880708f4b0c7c87a47a3808a1f3a3d0c6d31f591df62bf8eb28ee3071c79a4757873248ca3a9c05b21211d2627692988e8f068c02481ce8e770bdc38146f985ba13bc3ae8fc302663e6c7e5468f89ce035c16e81328cb70674871456d8a1614a229ac4990ab21ba413a8fd08933068431b8ffc88af141c2728528801300240a444298a2203bc0a4440b8a523dcc38143db891a3f621c9c301153d0d1616582bb030a083a163c23d048201d47c642ad85ce3c14146429f89de04d2127c05321a10936221915684530c2c90d4217878a0f2c26d41f98af24b520dfc58d004e1584250849b245a0cb20dac04b20ad060e23686c282f7175c078c5a70c7d03260238e8c8153039c0cd80028067470c0cc400381ce0b441638003019202a432d8c6b18ee00cc62b817b01e231cc2d0916b18de0dd40c18c670476086c0df81b5176906fe1f2915b190506d600180a918d600cc62b818318ce086c16382d1047603c4639831f02560b3409681b502e2007c02c82a5174906d600180a901e231cc163803305a2060c11d8c6b18ae319c10d8129036a01641a78c5f159203bc5e141b5858e0b4411d81cb053d060e00180a901e2200463940f182f602a4001803318ae032463b8c6b0cb6039c09584cf09aa04b41a083e306d242946338173068a318c0c18c6f063a45a400f805718be120422b8b5b0b8a068c0cf80f11749060e63b83690682133c26a83250ade00c41cf8f1918b603cc62f8481245105ee05480030066315c0648c7718d6196c0738c7b0cbe0e040bd8c73074a0f8c020858d22d20d1c75c8c6e82f7032400180a918ee31ec1c08c6b0cbe00cc62b865b01ce049c096831f0f66319c10d8e65235631bc3bc83cf0f1a026c0f4824c81e3086410f821b19061ee46334033800602a4078805518e6032463b805118be014c633859b006631ac07383691cc63cb43e88c830f5a322c3be85a50ada3cda078c003015206d432d40d581aa36fc1ba8da481ab0d841b48da88153039c095812d03f202fc86083cf015205cc00f831f037e070441740a983f202fc0948f6d03f202fc07380d501e20d7c86083cf030604b4168812b058e08ec0548875106a20dc00f40a981e20d7c07381f9017e035486083b7079e04b4093809503d2060c054812b02f6050418f83931b5a007c32f885a83f303c406484cf09aa013c02680650092012c24082c705a2) (ReplayFast.packedGroup 6 0xae415452ed85b24bb27b9c43d1ee54c363ae868ea61710ec14753098a1614344ba530780ae16c2982cff30f954c0e02b90de9f771be414f82cb1f754c0613a86930d094bfe3e58998a5fb48442e652fb8b5e156297cc44b08921a6c19d4f11879e3c4297bc1e50bc54b6696b8e3525b2391297ac2d9026543b687687d2a5bb05c496e52f38a061bf2978d20d07414976029925ca5df138c2728954a5db0b745c552eba02e074a974c27301ba402a63fc2e918fd1d8e20c8762a5cb13942708948a53b09d494e52c9a59227725c7c129171d4b8e0718290a5bf1be43ea52d7a5ae3e041b38f8ea5bb05d410752d986ca38f296bc37306fe3de2969c4e109be306a967c57d0c39497692e826d23f94b2e27084df1421260e4c18980a45348a44ad52c987fa277a888c57922221872962c5730aee0a32961c57506794b0627184df1849312624f849518914ae63e486f2a56f1be44b952b58df229ca787c2e71e1d4ace7ae8a30a5630bac94386fc8817142c20552af8a824bca955c93b131e3d744c352a985d235d4147828d02e234a2952c50107a14a66867847ea42305c494c476384e648420a3c50d0ec6051a951d02d047d4a8634d828ca53f138c27284e115354a763498568a537138c2708a18994f15ec3394b3985ce329a552c4e309ca137c5524b07960e2ce294cc17303954a0e182870c85270b0c15c8292a4e70c14359918ca4d7013c036525b8a1a1d8c0a44f218dce09c47905255829a033a4c1c3fd130549462bf869ca49b16242db52498a4e059a920c05100a63aca91dc4e309c22baa91cc2e9024e336e7f38cdb05ad3d5e10f821b1ead3da61108f68a45b152429e869c9d1b05c40bb85570a8a3a32914c7cb12e5488e14786791a63400c6984c918a0e118259dc00d19212c1e59d82db160d2ce659c8ee71675486e1798428a40704a490181549dbb0b743ae8fc3053e3b7404191a4933721d47f6899aa42b3fb437a520f834a074a8e1c5810d3d02d68e180b50ab1482e2be8190a4070b5c14dc29b240519fe7ee867f09b502d631680190169480e065827d8d0209f2667c2ed199d47fe290910ea2670c0489951f98836136a8f9c41d019e0b3c26d50958b5642528afc53d22bd47be3068bc29f630bdc7d890469afb0c040ce82f70a2e196c6be82a6a3db0bbc16b51e7830e08428efc18703993a1e2e08e86a3b308342eb91d78afa185a8e1c017002202d28dfc07d076946de00a800f017146ce27c84db078e113a8d2c5e50421464e33e869e8d071a0c20e827ca253095417d82e12251463613c82a6a30b094c0ce83011b95460e129819d06023ff28bec41f0d0945b6374827b05ad1e1e7df88130f0d45ae0b881730399457e29f8648a2b709dc15451579026411a8a9c61f0489453e33c86c09b430c146d051498b4215628a3c41108593d1e1818f46a28b19e435186c0a28706741c9823f210b0b2c842513b8602067412c913b0ed2207439d87050d52187c935513b84b20bdc28b90d70292027c075822384460e4a690c14701d649b432d87091a41088e165865a8327064c1115137835208ea0c7c577031d44ce7df881317ee0b2c3c3512983b63fc440b87650f0d449619a85849fe30b74277875d1f863fc23c3c2f70f0d3fc614f8ff10de9445e2b9869ea21b005c04b4c6b991e074231dc63b18d5400617590010df9441e83e900aa1f720c40e950f7826e402a87ac0190129439628b82f702914386175869909f61bf286bc2f72249431627c83d909a2113a65ec54b0b4a32f400f50bb869a0e92859c1e1011e485a857c5790c3942b62568415203f0cbc80f40fb81f647e2854c5790c3142163849084a14705d40b9823ca14306a48fc8051047d3d2e28f870c8ff70ba406f900a8de31c1417b85171e9507d637887fb03e9427e0248f6ca12f15f430c5091834208fa845c6eb2151421611882a6a107105425684f9065e111a834c0fb01ea007a659c6e91965419e120823b0b5206ca828c4f920a1415e0068094a0a7323c034504d8cf2174434e4d53861603fc6a95035883a136a818c6991a29407634380d11fb5402e801818d05152fde28b82f71f7e204c5fb5003851616041474ebb80b204226e3c3031b8d2e3e1388b8e844b0764112491981be345414882751231124628884911d754006146857d19bd3f262898fc89ff30b6c7734707903a1c1a7ecc1cd03aa01348154fcf99820b5a7e6c4ff0c121bf27d8c81d0ed210a27d6c57d20013e6e07f8eb29f1b14840aa4dbf84e236fa3efc3bd0fbd3dce27c83d09ebb035c6ff4f478a4203fc0aa4f378b561b02112c62504491d063a0881c9e67134c26284489ccb167473240098a220022796c1db04a6083a794c4e901ae04ca78dc1ad04893c66024804d04753c3e1658281041d3c2e06b8fda9e13152c2a8863e9e0b019c771c00f01c535f635480eb1af93afe16e8fce9d7710440044eb9a05a320a6bcc2f70a2e35e43824dcb85ee372a759c2710549323e0258c8e9d2304dc5644def810637ba6b8c2dd09de35c201ac03504193a3634e828c9d13012c0814e878b761562732c59f0e1926d627e89b49cbf0b5c26b80809bf713bc34780d71bf506c62d68053036138162cf86c09bff0b747e7876123cd37ee3e18fda9bef0bd48234df384fe0b5a6f7c741053d37ae0a680809bcf)))) (q (q (ReplayFast.packedGroup 6 0x46ac1338f3f0dd2133437384d31986349c02484871a7215946918481008e1b2488a85a51a65159637584d705aa13342628171063e16ac84a8f490afa160468f8d2f0aca34d2243cd27099a134c35491730906065c691821d0e1634ca133d1ab0b1e43e466190f1032e348c10e83911d6234ca022c1b9059e0b2402082a5065a423437486e71a2e121c3208d6b008a1e8c1a483471b06114c36485a507c235ea020c1b903860cb45d182050fc6403c02085870b1e099c3204041865a19140209171008206e40e1832d1746423416482cf090e35ac1a48453119a3374153881499bb1bac16982c90dce16949a68648919b4cf48318ccc902b06e40da8cf71ad6070c1968ba3040a1f8c807908d1b0644ac6b78b3b210e0e5c6b3802f239644bc3968c9d1aee0edc1058098890f06e40e1832d174608143f1900f090e4d12133c2cf059206e424382a7063e1bac37484c509a605c47a485591ace16040c48d7f0f7233dc0da80c508de099a243c31f0dd6135c16a84cd098a05c42d591d5212a3d246b7857d0b02359c6bb85651afd01060dc81c3065a2e8c10287e3201e191437584d705aa1334262817100022334020831f0b56475423e90951e92160440a8d6f1ace121c6bf4815a356065c10c881519ba33542438cec808323340dc81c3065a2e8c32286eb0dce01040239349032e08749a38dcca69308640cb40418372233400081c3065a2e8c10287e3201e0b4c1649349047a16947a48d670e5a16947a48d671ad60104666804b0dd61ba43738171029a3db405b863f193a006446483c30afa35da9a4cd6b0082410c66648cd8372070c1968ba30c8a23349a493571ad601046665357a356011c66c5349859e0b249a45355859e0b240dc9349854e1dca466c2cf059206e4153800103860cb45d186450dd60b4c37388cd047626bc9a491ab043a4d4c67453498dd61b9c666821f26a635ea466c31f059e0b240dc82a703860cb45d182050fc6403c32286eb05a61ba40b89349032e3f5411e85a7119a15646b3857d225e35da9a9c5a70c914d2610c82cf059206e41538fd4974719145d18d62a3ef1b4c6d14ba38da6368c36e8d8f23aa43c46c5432d8386071c372879b1746364c36c8d9f0b021b4c6d186dd1b1e442c6c390130ac2108c196843f005e33ea5d1c7e10f3606e40e382c9059e08146b98ba31b8a011c9a486a90fa245041538d2b23ee1dec3d587fd08a6041c0a6934f87c633829a4c1c703721f841028d730f362e8c6e2859b008e37d49a481990ef61eac3fe845326a616949a753539ae64d467318deca69f1ba437386bea69b418c11d534b8a7a1afa9a4c1c71bea06e46b986eb0dce086410e8ded268f16943244f498dd61ba40b8831d0b0615622b2c565268d2e8e0e381b903861bac26b82d5099a13140b8831f1e9236bc5d18df5212a47542ad857d0b0237646f48df1268f10941de83269747071c0dc81c3063e1bac37482c9059e05c435482a7174615642c086cf1be14d0610c8648974735cc16982c90b4e08f46f6821d17460d341c88ba91bb2116408e8d2b036a341a7a4c31f1ae61bac16984d70dd20b5426682c9098a0b3c0b88583071a42542ac82a70b4e08f46f6821d1745081637584d705aa13342628171040a0c7c3e78583212a4d023e7c31f0dd6135c37482d5099a13140b887cf212a15642d38f4923c71b4c6de4f49a34e22963698e068f9f15f42c086550b1e1b646bf46558f1e11ae36c8dfc840b1bac3738655268e19042358219040a359c9a292010b4a478a102c7cf040a369a3e7c6e90dce1f3c3bd87ab0ffa114c45286d31e9236f2235c46b0c8316342c78d6a88d71bac373878f26921694320864b240211ac6d953498da636f44528dd4a68f1bac3748171063a160c2ac85a526814d163698d82a6831b7436c934126871b4c6f25341a2164cfe3698e088cab19546e691a70db21b746d38dd12216370232ac6550db2380c4528db722161b746f046558b1a19548d385b70abe4cfc7318d66a67f398c6bf86dd221635ba3a6c21d0e994cf68468645235635ec89a8d6aa67735bc6c791ab19b94ce66e28daf06ce31f23f3c5610abe36ea3a2c59b0fce191c3a25337808e00ca99ac03f043600ca035c04d037201aa999c57f1f894cc62ce85a9039d457613f915ca65f011422f834aa65b0d841de8567068e000419540338b1e00ca383c51705ea41e431587690e0d089605282248c7b1b9c31e532785c23fc23ecc0d71d7e1f64993532b8cae1dd2055c073044202aa85bc2011e291ff62cd90b68fe30f0c01687f10ff94ca610c87cea64f123422b532589e2111a991c4d10986111a990c5191f514c7e27c8446a5df13dc0a14fc589e212ac7e25297a52e185c8d1c6eb23454b962d083548c13139497792e5263e18244a983fb12954c7e27284df129a4bbc8708940a63b17fc90446958c1e1a5437e531b85ee411a98cc507092614a28bec2f5081506fe01d81be974b078c5d24d8585ea361213dc27b22f91ece02c87b2857f0b4400185e5057e084a163d0a3058d41ce0239072a4af016492b516d825645b2876cf5d15f53da628590ed0a513d5e71a83771c893d367c283791c953a5e146922105153a4e7a68e931d4e087474b4f4d9eae3da47a6531785b61bca98ac01501c54c4e27184e511214c4616c8134a61f) (ReplayFast.packedGroup 6 0x172e6b3859b05920b3c354913f054e1dec3d586e711f200ec357836d06910d2e1328115007e05c463e81c50aee0f0c63a834b1e92172c638434b98d2166c0238c6d05a60b2437382cf0b76167c2ce82a7191a08f46429141043a1dec5d588cd175e1eac22986210695172e19283c318ea31a437586e90dce15642e58c8d0c9a065423886be8c9b166c02386e90dce3a1435f45cb98da31a437582c90dce0b3c35482a70c9a23c446a85c50b9519361b08c7487871bac374831f2291099608a803f0b66074c326826518d20f0c63844058402434a1e1c03f080a31d436e8c7908de2eec37486e7078510162c7803f06ca1b4c64684050dba480436c8c79180a322423891f119091016023858f08091f9e37584d705aa13342628dbd1b4e1a9618f909484cb045401f85b303a6193436e86d30db21a9437486e523860a242c0869d1e661f9c13285310d8d1f9e2b28f328d4b1ba437387e71bc638246bf8471236200e435f8e030b56228c6e8464d99ee19343528c038dba1b646f146a5980611142c186e90dca1a941448c03823e0464682464d8c9a33dc6018d0f1e9216949a24d0f8076160c6bd8d331afe157c4514c0399ee19347a485830dd21b9460185a518ba38146874e578042008c6494d0f8db204646874e058b0610f419f83731cd21f8436c8e030ca622fc45a8cbb079e37f2601c6d3180634e62c18d338dd21b9462e4cf78b061ba43728cf718ba00fc68dc6d9191133de01f86dd18f119362c1831d007e1bac26b82d5099a13140b8864d18ea42545ddc6d31919193601f85b303a6193467b8bbb1b9133de326803f0b66074c2c1831d0dd6135c16a84cd098a05c484a8bbb182b1b4c060464d822a193402c8c15099a160c0b8831d098a1bac26b82d5212a1b4c67b4d17823e35ba67bc11f1bc9193601f85b303a619347a485871ad600e42028cf69a1b047c6e04cf7916a0d7c1c386d92302370421d8dd08c9b3d243258ba919ba37243268dcd0b4a33b63698dd499bb3d242c1831d0dd6135c16a84cd098a05c484a85a70da6381c32680c0982b11bc1c48356977719bc5d44bb9977618845dc4c078dce3c2246ac2d30592187c10e823d11a90f0e2d586be86f70f0c1954115822a07141bd8c07182a205262ec43b0d393056369837a982719ac6bd4ba98dd61b945d44c07838a00fc3698c7c980b1bac372864b0c9a32045d4c203212d172e31f8c8486f704540e282cf05920a9401f86e90dce0dec2e58f371919172e5d485ab0b952ea618f86eb0dd21b9c0b885590b02205460186c908da2ea2601c6d91c112ea637484cd0dce134c3608482902b044c695437b859e0b24152803f06f620525d1c37306fe369a40ac6e90dce20543608c8c902b044c37486e70d8234e21bdc03f06f631a40898d1686f700fc1bd85a5191a172e0898d3886f700fc2e58115038a0b3c16482a50b62161c0e2803f099a134c8b8877b0f560dec2298481102a348c0898c74902b00fc1a4835f102a0dcc6959339022246045cdc43d1a0d20561af803f18fa31841b2811118e2317421e918086f71b9c36141c39bb20dcc63c4115859e0b24152803f099a134c0e98041022a161c2dd85bd0b3a168424481c3191a360c69c8dd506f615946f241c38b960b4c164823d059e0a94479881503862e6c6018d1697371b9c3e88c07180a23343118d3291e70b4c164823d0dce362c6b58dcd043a233240ac2d3059208f437388151a2e35ec22f88cd182a188c60948158dce45043bd87ab102a34cc466821d1a3523365d486af175d2056373845f265e305460981110daa1884686913d1bc1070e2b28194822b05c416782c9054a00fc0e9857700821bac3748f490ab2074c08a84cd09a60c7c24482cf05920a9446681c3102a32346ea83671b7920563738814919b17142b2481591f21abc47945658dca1b9c2988722822b0b3c16482a5099a134c18f8489022a35ac6b78d8308aa23ca08ac31f032a13342698489022a34e469391731a45045637388f911e61abc64681151bc9070e16782c9054a23c20cac19518f237041b38daa832b065463883711b4d06561b1837d18e9010637486e71c0900fe0dc803f06be01040ca81c31cae159416782c9054a133437384d30e171204361456586be47542b2918123aa159421e910b0db2343c0888d348acb0b3c16482a50aca0d9468f86e90dca1b9c36c86c11b7614f434e8111087e33fa2b2c2cf05920a9437486e50dce348c0888d030db21b046e8853d04cf10fc34e41c3832a010401f835f04ce070c2b286d31baa0d946de4565a30210f43698d39022234420e1c1c30dba3702243c07311790cb62c1924283870dbc9a14041807e01040e381b91ae634ac16482d3038600fc1af82cf054a471411d86e71b26338410d8baf099a0554563851705ee1b945d682c1065a37c4367868d17361c0c5d38d15256a205a196c6e90dca470c14481111a0d099e01f804f2329081637586e726a5065601f804186be421a01fc1c70082065401f8dc4832b01040e3832d0c8a06e4022d0f11ae500fe02081c7065a19140dc8d730386364c0228ce1043600fc0ca4045838e06e40e180411b260cb43228d73008a34ac1ae9354808b1bac37380431e7e44542c38195268237b2020c32d0c8a070c0dc82c9059e2e8c10287e3201e010415280450b1e)) (q (ReplayFast.packedGroup 6 0x36ac36986651b790a8e0868c71099a0c7c0b884c50dd6135c16a8583212a32341af9181015631f41c08c7908761b2c644403f990a31a416982c9047a00fc636410d86ee008c055837918fa0d7c93540ab82e215dc1e1403f843a2c42011c0ab021a0d7c812810d004602ac0dd803f18ea0e146e2410d821a008c055817105461604299845107da369a228c17101560a8c2c08533004614dc6e481bb1b8a06dc6c5865f021a00fc37586e5064a0e8422883b7077e18741058ca888a31584013832b0f3e1edc2068527023e04646e084511a0514de05581bb004605c415185810a6637140db8d8b0cbe00fc37584d70dd213142f2853707a20e846d383bd120a30ac85886728a6f0434055802302e20a8c2c0853307db044c691811f02323704681843b20750a8e08680ab037600fc0b882a307da14dc2d785331e92156c2c585930cb216dc3f1900f0a72044c68f45939b5e34ac01383bd006e4af22c5c05b0b5e3ed42d7805b237914de1f685e50546043401180ab036e06ec6e28d8b0caa1f8c80781131a46047c08c8dc11a0614dc6d38539804e44ba29bc4d7098a10f4906912d07ad0fb6086802301560b4c26b817107da0c742c18f490a6606940d381131a46047c08c8dc11a0610f483e80c5204e44b40728deb25510fb61f682a3021a02ac0db85370afa06246d98d971bfa19543f1900f0ca21ee408984231a164364697453787da008c05581710a661b646e845338dd61ba418f92fa87db008c05581bb0dd61ba40b88dc51bd20c7c2d785328547043401180ab036e06ec01f86eb0dd205c42c38f4905460fb46e28de9063e14ce2be855887db02ac0dd81b7004604342c38f49007e05c415183ed0dd61ba42c4846b0afa156418f83a11b9a198c48643ed804602ac0db86eb09ae0b5426684c502e20fb432f858b1b16368c6cb831f0afa42521f6c023015606dc0dd86e91b2637146f48657063e15f496a8dec85470a8c32e86591b250a8e26b84c50bca0f442c386eb0dd20a8c1de83ed1326156418f83a112090a8e6d78da70b1636f40898d1f08fa0a8a1f6c4d7098a17941e885870a6614e401383bd06561e7c3f785f70a6e162c1f68dd11c12233436e846d1bc50fb634683ec8a6f371402d811f022637647da8d2a87db131437384d317ce2f7c5ed86ad088e12b446686d91be9043601180ab037600fc37586e902e231f463a831f0b5e14dc2ac4023807e008c1f6810d18e114de2c08d1a821b02ac0dd803f004631f42b0810d0b1a06dc636865f114210e43f187e118aa403c8468593190a165c99685370afa32022cbc5a90dd61b9c1f186490472316229bc58d0dd61b94902932d0002320429b872c8b2702ac0dd803f004631f42b081b718da22843f0908d0fc6403c32f858d0872315408686eb0dca0f84451932d000232042cd872c8a6f082c36443ed815606ec01f802318fa3d242d68bba868f01c48c0410d815606ec01f802318fa0d0484e4071887a4c2a011c36d015606dc0dd80711b2600ec1a086eb0dd20d1c18e8583216237b408687a90f5a1edc3a583ed0046341c3a6843d241a0edc29b410d80e202ac0dd83471e9216b46fa86eb0dd20c742c190b11bda06940d0858725b644d43d1845319c204346954347815606ec038803b068236bc013834707db02ac0dd83ec868f00ec3a1908d0b2637d42cb834711be0f846f648df8dd61b9c2d4864904724d3a2c9c6eb0dd21b9c2d688cd0d82114c0ce92db0b2619246f646c9876e1872038c0ab00e23d242d686d90dba1b4c6f28d391c1106fe32f86531b3501c636c80ab0d9206fc0388de3022634d43698e0911ab11c446640718156235414481bf0232044c6828cf300e21b4c68848d58dd21b948e146c98db236ec08f8119022636ac67f8d1f087e40ea151c6e90dce16b415186c8919b1ba437385ad0d7d1eae37486e70cc91de637486e71e6d1d561c08c788ccb16ac23686be8ca315841bf914c8b370edc2be820b0c3916662db9167108d0d2e6b98d930dd60b4c16486e70476338432490a50b4e3712132c6510ee907167a485a71bda07a401c932b1b25046e3328ba8822b046c68340ab838a099408a86eb0dd21b9c0b880ab06960c7c2ac85811be2166423e86be8b331b3c6fa434b838a09940558f491ae600fc6e293390c9a166a055c34b04ca07146b98039022a1b9c2c3854b0b3616ac2d28dc51bda1eac36191710ef21d542cc8cb1015633840a687fda0c2424a1f6cdc5007e018c1af933906e204648c08b9b1bb102ae01c83ed015516666f68dc50ffa33841b685988ffb05c40288075003e41a483047ab88e21d3608f8dd88b3709940e2834b1bea1ba437286cf1be2470c14483678232341a0e2c115099a0b2416784d302e215dc1e181c50b76167c15388cd0dca1b9c391872502b6041a0e2c1710aee0f0c0e2834b022a00fc37586e91e9215641b38da7004e0de437486e70b361afc2388d0c8b3735ac01c8dd5227e1dec882806286cf0b24167859b06ce1eac153874d059e0b2415386e70ffa23542e288f091ab1b542b28d6e919b159423f47fd91f21abc2e5474d85a60b243738da31b0623c42e28c07047a381c10e874d11c6188446f47ab8b360d9c37486e70d7e114c2388d170b9747d43fe459b8dd21b9c6b3859b0b9636f435f845308e20654878911d25b5) (q (ReplayFast.packedGroup 6 0x401780d10386043401184c509a601142c0844f023644bc802874a823737c41de842b169d01160038567000200bc0e1810d00461bac374811b06920ef4456832b16aa1e6c32786451bda42c402243498236001c0e18023077a19645aa411b800e159c000802f021a192c08d858d0b6e1f8c807912e8237192c00385670bca000401781c30682043401186eb05a61ba416083bd167a22b419583a10f361e7c3f7818d03d217e46f6866b2162084c1a58f411ae5001e003818f000203440038f3306820434011811b0b660e745a084270856378a08dc00101a2001c79981c30682043401183df0e5a10ac5a088b1073e0e743328660800f00040e1810d0046001c1a4811b07be1cb42b5842b168222c43328de90cc21b32332c0230dd61ba437281710f6a15f465885590b72185a1efc0d100460b042628083077e050c5a780d714b9046e0e1800706920004011858d07be0efc21c8b4f0cbe194c2158d9f1c06046c6fe43df8002001c1a480230e5a10ac4c343498dd21b942c0869c800f000406881c3021a008c26284d3089e16041a48007095a12ac59e8b4507e62cfa003c10d00461b9c003808907be2d0c2588b6307e62d6a1efc6e70d5e2d2c2588b6707e62d7a044cb590d5e2d42003c581021a008c37586e507be1ed430b861d0c9607a410186651bea32fc04480071c0d199637486e7245e233435f8d931ae616949a843df8dce37a491780c08693108c37586e50dce1634903864b0cbe185c6cb832986261c92000c1c3021a008c26286e709a619948d680010846111c1a4802d077e2cf44568b59065212b4258879b201e2d445a986450fc61abc36486df07be163421c83fb16991b7e37586e90dca05c42bb85590b3e16e430b80c08d9304343a586c907bf37d446680448693008c33291ad09a6131400084470846070c1a0810d0dd21b9437383df0dbe0d242f283bd167a2d6419383a1095a12c48078b510fc61abc3a58cb11bea042c39191b10ce51d2e2c6865924010d2601191ad0e5a0f7c3a587b506911d2e36c8de88e5b008c6fe87b519751b7e2b0856b1be10f7e2118023235a1b2436f83df0d9a1ed42b58dfc8dbf15dc086802305920b3c1cd8f4324320aa459446cd821a008c1ef87b5190200ec01392bb22991b262bb810d00461bac37486e50dce05c41de8b3d115a12c42ac84bd8b721c8a1eec5770dd61b94364410b8402042a1bdc02d06f500060118665235a070c37586e500020ef41df83dd0aee12f433086c98cda185a330c577021a008c37586e902e237f465a8f0d1b2e19842ac85a30b3a35dc356ce631bf1198645488b1073610946ee44bd804615dc08686eb0dd205c41ef87b51902009c4678df90b3a20bc2ac43df8aee043437586e518aa32d401386170cc2233c65c43dd877e0ef401191ad07ba0cb41a480230f6a3204089912d1a5d0f76011834107423c141df8023235a04dc1a4ccbb0db232c2000c1c300462d3c0e180230dca2d5c34686650046070c3728b5709ce04348d686eb0dbe31443568df10b1a00046fe87b50afa185c65d864b087100062b0858d0cb216dc3f187e1201e4234897932d00020f7c1ee8349082212f47ed46ad804622b437586e905920b3c0b885770ab2168c2cf82a71655199633286cd0386043401184c509a6108c2278f330b021b243568d068d9b008c1de83bf1a161ed464946c98dce2cf45ac84ad16a248bc3578d108d5b1bac372858d0d5a324c21c864b0cb2185c68546ad8ac2043401187b51e1a342c67d83bd248e1e3a332c1c30cca1ba4372869d00460b0416789128ccb008c16082cf0afa400c68583bd1645195622a8d828ca30134312c02300cd063e2c0818e88bf1aa41a084cd05920b3c2698d2b09120aa422f8b2e8bef1b4c6d745cd854e2ca22cdc64d1acd165e6fe8ddd0d9a03020c7c0230dd21b948d6818e8a6f14dc312862b186514de6188623185d0dfe10e8b12831f3ccc34e410d86be14dc0c7904b021a0dce1b6836118e1043629b835f031e412c0868c7506f2369a0c7c35f031e46040e1c02309ae13140e1418f8046135c262818f03870f4c3da83d0831f063c0e18537021a44f41a3c37f18ea0e0c6e0418f83860d7c01182c1059e173c1a38f35031e08041b9828f03860d7c01185770b9a16742cf85a30a6e043426682c9059e134c21d82a708fe0dfc4798dd486ff0db41b48c7886e7070c011835f0b9e0d1c3da84d7098a0f421a3c02309ae13141a38f1507a50d1e26b84c50c1a0f5a0e1c3470a6e04341af802305820b3c99c8c7d1b8a3c748c0837100e2070a1b2cba318ea0d946384347821a14dc1af802305820b3c1b98c7506de0d9463c834718e10dce086835f00460b04167837f06e60e1c6d38dc1068f0d1c78e4593822a412a2c5c21f178914de1af832d804601ba151c2a306ea0d846e042a39b4e0da46d5410d86be043419682a288a3087458c432d804649aa0e2c0ab02e2160c2998d730046071478a41158046135c262819b216e0f5a086c451015604346d784cd063e05c426286eb09ae0b542c190951bea0cb46ec81150d9a37c208ac023235a0452196c451015604346d7835f00460b048c08f1d059e0cb2228c10d06be0e1c1f691810da6133418f8171098a1bac26b82d50b0642540118f1d05820b3c6f2832d865a4c2a1f6c6e90dce) (ReplayFast.packedGroup 6 0x8641028db6831f0004086802d005e02ac00380270cb214e480787e3116a1f3c6b14007800200bc055802d021a001c013cdaf1ae6009c2b383bd00724af2003c001005a070c08680230dd61b9c32c855d000e359c45a80330fc20864322818f0782329478684050a7a33543fa86491b6d063e01780ab005a017c0e1810d00462cf41d3848b07d9001e086802d0002196429c900f0fc622d41de81c300462d5490085891825000601780ab063e1bac3748171000237a40038df90b4e15642c0846a8117163c32f8598800f000401780ab1bd205c40038d770a6616046fe86d71bba016c2d7901b08da0caa003c001011636cc1df8cb5005e02ac6f48561005a009c0e1810d007245848248ce5080a365a000c08b005e02ac18f802d0386043401186e902e21ed42be800702360f7c8f585330b4e00041df8cb11972328464e85610f9900060b8802f0afa02ac00084091b5d022e01781c300460b4c1648171011636cc0c7857d000e187c2998d87047a17dc6b3408b805e02ac18f802d038604343748171004e022c6f4857d000e046c1ef91eb0a66364c2c385a71ae637b410e8426811700b4013805f005e02ac04583a7038604342b090810f36403c32287e30692046c330864b24990d2601683491aee163c9664349805e05c429985810f560d22195c6cb0181022e0e1810d00462cf2017c02d00be070c000810d0046369c01783a1011637243da8ca9077e2cf2045c0011b4e00bc016805f0742070c086802300db0ef459e402f805a00046d380270386043401181710aee01b46e48567077a0cac3cf87ef005e07a41a58dcd0116192c403434b8c9e17e2017c0231e6900b60e18001021a1bac3748171005a15dc0558da718ea00bc0368dc9077a022c6e68045021708042f4408b8dd61ba42ce85590cce246a036c1c307b900be000802d015600bc6c581c30c96197408d8dc8805f00b400080ab18ea1dc40f48da70aee070c08680230dd61b9c0b880071e1a37246548567077a0dec3cf87ef005e192c327842a805f1bac37485f91b9a1674334891b0ab100b6000802300da31d46e28625005e32a4033800108723724024802d19b100be0858624805b00046d383bd021a008c373802d239601cc3cf874f0f6e022c01781e91b9a0d2c0c646258002369c6e280231b1619446b588811d7a33622f4c3e519b110e60008da70386043401187b5000e046c1ef8ca91b16192c0f4802d077e472c3cf900f0e9e1f8c9638cd90872174c8d38dcc8873190421c406d8386008c2f4862500da320463887b50236198462a864b0b1210e2085c1c30046042a330c31f0386008c37586e902e21ed42be811b0ab2192c2c385a7087232e20c7c31f0dd61ba40b88db31b6e15f42d3855880db01b418f81c30dd205c40c786610dae1b446fe8e0902360f7c2d591ea8cc30c7c37584d705aa133426281711bba378c2be86cb212a3792036c04f004601b2312c5e9063e070c01186eb05a61ba416481711bd236bc3da857d000e32c429985591b260efc6b985a71bda08f42fbc21d162917a601191d30bd101b61c8806c8bd317a418f86eb0dd205c463e8c850b4e15642c08c890d961b5c64687ab18f117a6327859b18fa31c42c485e918da17dc21c8c54805f193c01745f798e20ef430f81c300460b4c1648f0d080a14f42c08c5919120f9436b8c790bee406c02d8c69048a2ef22fbc46d0d9632322f4c59b18e20ef4327861f0bca070c01182470ce62d522f3c64f078207bc2fc459b809e1892017c3e5005d163616482cf0b3e168c2e64033807200ca2b5c2a5165112f62d588a480d7187c086802305a60b240358d651ad633641228221136510ae4188dcc884f00e489144098da61f9a1efc6eb0dca4b3a1a5c66b1fe90d2606086cb1bf90c5e37582d305921b9c31f80bd0b5208ea101c5a90c910806024862482371bac37291d681931fb42fc4089877e2452022cc35185224542dc8558805f0f0420440078dd61b942be82030c39000600380230002022467f91ad0191001e00081c3021a008c37586e502e215dc00380451b6600bc30b40c99b761b646d740898002070c01186eb0dca02246d9857d0c2e198c6db83e11309022600081c3021a008c37586e90dca17940038daf0b1a157432c85b70fc202244548b49167a2d1c2fa83c1161232941008673019242c47348d6681930434011818b164102260008007021a0d041ce80890a7a03246de859b11aa044468f40c98002001c2fb4089800e00046d791e30002001c6d7855d0dd61ba40b880890ab216b42d28d67019236da044c341000e0e740008daf0aba163408686590b6e1f842f281c3062e008c37486e51176207c45688b70bd21cbc1e08ca51e1a19cc8d884ad0d121a746dd40078002070c08680230dd61ba437281710aee011401780071b7a167c2ac88bb115a17b445b40458dd61ba445485590b3a36dc1f08b3e800f05c4011810d000215dc01781c306821b9c00383c1194a3c346c3865d16d2465c35785cb1acd00be37586e90b7215643338db707c222ba003c6a90dd61ba426686e50dce134c45680890ab211fc25784bc8003070c18b810d00461bac37486e50dce05c4000802f000e159c0228577077a2cf45ab88ad11562d6419585590f36161c2ce859f0b722d5432785e71c0e1aac3974045800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c0868023008e1ed40318ca91b1635ac01084270da608746ea85a51b99018e0008f4900463c540f48583063a1bac26b82d5099a13140b890950b4e06fc9a280390da6368c3ba8e06808f008c0008f1503d23d246e48d971aee169c66e80390eea37e2019c027000e00042c1831d00461bac26b82d5099a13140b8819b1b9202ac84a8032804f001c0008f490046009c85b819b190232d402388bf1bf1011e2ce85a5006730546f44027868200047a48583063a1bac37480270b4642c40198047074a008c0008f15209633140868063037e2d1a023c03300023d2401385ad0dd60c7437485832162168c03188a500c606fc000810d00460f8402388cf16ba46b421d8e571e2219ca031c007004637a46f687b5117e32c2023c03b000e22fc451855f0e5900ce1a086eb00020c743748583004e42c47a485a3000e008c78e8f1505820b3c6408c7d190a06fc1f08b5d0c1a412c90680710749009e0008f49004e00cc636865f0cae31f42ce8c848067009c325800700023d2408680230066197c32b80631bda37e40238d7a80c700047a48587021a008c373859d1bd235cc3da8cb10042440421340338076009c325800700023d24011810d0dce365c6b187b5023632841db80210066364c0df80630e86191499480bc8067358c32586e50dce16746cd83e1080e00be2938722804f001c0008f49021a008c013806b005e365c6c987b50b3a328445f8d9a805f04340008f49004e01ac0038023006616742d28de91ae637d43da802f20e500ce019800700023d24011810d1cc637e46f680478f6a167c0238e07004241ca035c2d3059231b46348c7d0b3a08f464283e1043a2ed42dc8bc4804f0434013806b18da31a47318c8480d7001c011810d007600cc93480630042011c3da86ad1b2d011e6508e63197100ce00380231aee35ec3da88bf1939009e0008f490b4a009c9a280011e9216940038033021a49a442340338b66008c01787b5182900be0108204804f00047a485a51775001e0008f490b06008c0b885e5000e009c08a802f18fa1964023803318e9011e63682d3059214cc2d38c690ce6321411e84508067008c0008f150bca0b4c16080270426043418e85831e92001c08a802f18fa19642ae804700ea161c1a0806b18d200cc99b85a5043232343e891cd18c101ae08a8007005e31f432c8023000217940138583063a1bac37490b10ce632141f08b5c808f31b463e86eb05a61ba41648c59266a31a42d790b118ea19cc6428241008a162a017c1150002009c7a4810d0b3600bc2d48201062e192c0238cd91b8a362c6b5855d2669011e01780230002009c10083170c963d242d285a9022a161c086806b07c633346788ce1008e15742db87d10fc2330c322908d238244ac99d406b80023d2401785a50b52008c8e782c9059e0abc596402f804617940138115005e19cc0358201008a2d72035c59b1b9a009c08a85e50ce600bc0118b5d000201ac1c6810a80d7008c935806a822b008c0008027000e3d242c3810d0b6602ac2ce85a3038600cc1cc806e808b0f8c1f08ce8806731d46368c8518d217541f0821d0ff242e2013c00700023d242c1810d00461bac37481710b2642dc08a8027073202ac2ce8c7518aa32141e0864f07c20112013c18f0046000478e90b7022a483463f85931e2a098c01384b102cd009e00080270b260e948e380010b26009c1d2802300660ca626682c90dce0b3c26991cf054a1c2a019c001004e3d2433585b0804f00042c9800707120e3463c86dd18f9001e2f280011e92008c2c1831d0dd6135c16a84cd05921314167817100be001c01380330b2642dc08a85b9074a14cc84a82a7040a0f044ef420599621b4c65f403380023d2401980ab0b4e19ca019c02300023d2408680330b722602019c02300023c5416982c10426020c02f8f49021a1b9437383a50ce6412c31b8bc314b62cfc5898b49169613bc16e81350e823612013c00700be008c0008f1503d23d24019818f038a070c10283a5004d081626684d30b3a167c2d1847f040a0ca41328d8f1b16368c1f08455188d099601c826486531334269847f1ad635bc1f08655188d081626684d308fe37347038de108aa2d920e1c65d0c9e364c2ce8d9a831f1b9437383288067001c02f802300023d242c186e50dce05c42d98659004e0e9429983290b4e0b4c16486e7047a2da45ae8b190c5612f2013c10d00462d1a003c5310002009c00391a10002008c78e82c1059e01c4906402f8cb2193c6f6402d8dce1b9439140278a6212d4003c001000e008c26b85e5004e4604160843b1e3a0b3c7b9828e804f008c0008f15000e135c26285e507ae024c04881151e923c742c1831d0dd2133437284d302e20e24197869d004e00b401785ad00a6122494980b6805f0b4c16082c9059e08f405c800f01c60a3a016c5a509124a4c8cd40278002001c2578389072a008c78a84d7098a17941eb8093012204547a4831d099a134c0b88027005a1694244929302c100b626682c90b6211c40aa8160804f00047a48583063a008c37582d30dd2133416484d3216216b4120848900ae415407c81ae800f412c256920c800300bc0008023201a016c2d780ab005a017c16482cf204a406c1d3846f11310006000802f015600b40868007004e19642ae818f1b0e359c01c80332092) (ReplayFast.packedGroup 6 0xc841e9801300321572044c4c5063a0c8404483d30026006432085e90abb157487a45e9833601142f446418dca131418e832101120f442f2848b0dce007442c892b124e232c285862589c60b6c18fc73d0de902260cd831f0dca007442c85510a860c7400c861d013217e46e48df91b6632d41f080888bf31b942fc83f3109117e649389150bea232a16ac5510dca150c30e84c505a916de16985b68bef388c1b68ef68bd3066c18f85e91b99179e7f687ca8bab0b0416980010419066e0cd8859003b14c400e419b83361142133c267051515760ab80b684031424495419b8aba0c8418e819b04024a9443280d510490806100855d0c1a17940cd845510d221942ea88171f86138c37a82db1065175630f87051055162e90a8704840308044128157108108062ae819b0a4e0804432455d8b1621642ae8f088ac315442a185610c351726293872a8b1714c42c545b78002083a2cdc2f71ed10d961b293388b330b640f781348b2724dc06a88968b1f000416982c104aa083a2c5c01d0b13155442c458784aa0e1a2b0c4ff0c31157e08c8eb485ab0c8418e83d105a9157622a855590be0fec428454b90ee03544704539892a03bc92d4533910a035449344bd89c6138448e446b824e14047ee44558e2e2102228c84907e6214221cc0011e3d066e27f819a862f0c8418e860d062d10ae30588d8884f0bc40a1440985be45d2202c3450fed0fb613882f905490f6617a8f68869724b406a8888862f140404983d8803b0fb4194801c83370c8418e926e803b00740cd834b063a13d419083d30032185404a815d1081066e2a5801d0dca10142a1831f063a171c2e4839f03920c5c00990c1017d007600e819b0dce1c645d983168337049c27b819a832f0954803401d8812065c196801d123a0fd4493401d803a1c940ae882488130cb4499801d111e057439241978696150c2a88619063a13cc19083d3012620940cb8864880f00046aa8de91bf232d47708d96880b0c7418f839d07db0cb447d815d10fe1c7c00e890e87bf146424043dd9eca3c5c0f88e6a870f0bec84d437b860a450a196c37b06590df696b8371070e0df47bd436f8a3e136a1b1c36306de38da196c32d063e0c741ee8e3506c238f21eec31f063a0db41bc8f7886e7035c190831d1e5204c416c8083202a234a1a5c4f32511035600e82010a620c7c18e834b01aa0c5a1a5c31f063a0a8a100c201003a128c42c432d87060c7c18e83dc840300741af812f0a96150c18f832d06f208041b0837706f638fc2e38f2b0c9619c43368e431c5e39042b3834b1c4e00c40f69089195617e21a5c567063e0de41bb83611c7e31d463980131e4638ac2ca834b0fd61914086434b863e00642f3834b0e623832196c01d06be0c7c18e837307be3dec1c2832d1c650f7e18f831d06e63de46d28da7003a0d7c277854b0a860dec2e38f2b1c6619c43368f7f07be020c14f875d0faa21641fb840487bf0c7418f8f7d1ebe36946d380131cda0f541e081ef04ca231c6318f4e86e700741b5836d06be0c741b9832d1c6d0dce00e83df06da0d7c277854b0a860c742e38f2b0cda0dec1b98c6f1c760f841f68083053e1d743ea8923080b0d7c1fe85290a0a3f7448a84f9096d0fb618e8e3907aa382c1e0891487bf0db418e837b1c690f761ba83691c6507160e28ebe872b09c417391da86f70d7c1964349a60a1d22196c01300d10ade0b6816f056d0ca618f8013063a0e7c1ce85c500cd0816070844c837f4c343ea401d908a3d74429801d037e12c442c41bf803a122c277820507e60c8c3ea81bf095a3d7448f4205803a13bc19487d51eba0812194c31d0eba0a7c0418fc3209e17941ea8848840b122c29481bf0a1212b448f41bf865214a200ec01d0aaa1bb42a181bf0d3a065c18e885310921a341008dbb1b720c5a00ec31d063e0e7400e85c5040a22ca00ec205063a0c7c1ce839f0a96150c2e481c710b204bc3768543003a15540df80e30d3a0a440cb88e710be0fd442843178a5614bc7ee4205863a0cb418b87d50eba3f0c1028323053e413c04185e507aa1a3c48b432d8a122142194c5090a0e2482191c2dd0eba3f0c6d6829e862f13bc253852885ab0b5448a840112490b561f983fb123508163ae8fc318ae3afa100c3bf077a35c20e2cff3209d06fe18e832309e206fc0e18448832f13cc0cb41c38d0e03446a541bf863a0c8c992419b8dce146c7ee419786420c7494483d30bca05fe0418d7080470f84011411b8bae176c1204115826e458c04e801503d2038c21187e8821b08740cb410b807600940bf40ab85b617bc27186f480e3095499340278892440c225402386c2447c3ef40078002200492f40018002008c0138007072e01ba003c0011e92001c2d685ab004e008c194406b8dba3772031c34d08fd011e36986dd1bc9001e00386dd2686001a019cd8b1b4611546c74007804e000401983990046001c6f4819b1b260e5c6ec859b1b8a3d2408680471ae616b436a8df4808f45cc7318df50b4a37b2019c32d004f009c0008f490b060c7401186eb09ae0b5426682c9098a0b3c0b88033008e31d429990950b4e00fe153803e808f009c0008f49008e168c2d785ad19da3712023c033004e008c0008f1503d23d2402381c51b8a362c6b5859d00724cac6e640478066009c00380011e92)) (q (ReplayFast.packedGroup 6 0x437582d30dd20b0401c81f100461594336820f037a0654019800105a60b041078b21160a0de41b6821d03da35148ac8d48843b36cc8ac8dc8832b065463641bd80264844743419596420de41b68d8722b2362a019c5611609008e37286e903e2445c00082d309ae0b0426286e709a606f42ba8571088e083c01185c10e4a1c8c0ae83d1013a01045bf8b7b1eba299a011c4d30dca1ba40f89117098a06f42ba84470ae2173c33380231b1e367c6c38c6d084a0e0c5ee40238046409410e402380020b4c160820f0dd2133437384d3032a008c83580330002165c1338c65023e3532133c1ed16ed008e000821d004635020dec01300021bac37481bc83e3004c00086eb0dd20b04167828d258a099c0dec1bd078615642d181f10396173a0f8c3470b7616320dec54d25f900ce0198d8a81e715c408c404180020dfc6a08ca103e2365a01cc031210e00e2011c0231b1500e626682c9059e134c01c912124620a940208f07091100e626682c9059e134c01c80410aaa0a94812848080730b2416782a9007200ee2d181c11bb500e68e282c9099a134c24182cf055200ec16982c904760b040008039041a03cc03441198cda1862079c011001e0c3437584d70dd2131437284d300de03cc0728013222e111c2ba87570ab216ec30c83d681e7004c00086eb0dd20b0437382cf051a4b1491085591e5616ec1518537180201146e6403980020b4c16084cd05921b9c16784d3246201a4006800f009e012c02482a50476055401c8481007604dc8b180e120ae057c0b083b7258a07a42ae87211e560a8c00281410a6e36da01dc03b0222045c682403b99e604746934039899a44842988041251d00c60008031007200ec91f81cc807701bc01cc0011aa20b041678c7d03aa009401d828d1be24894590876b0c8a00e4079902506c903ce6c980011aa2157458281ed03d6198201ccc7d1ae600e48a08df50c82189201dc00103aa31f401d8669204a19042a18df4807700046a88c7d004a07546c98dc5037a00ec1b883671b5e15bc08c8edb1a0e32c42a58df501e6117a2a5d02d10290dc66c982d3059235cc2a18df50c9a16942a58dec837b31f46e2836506e219546ec4031800235440188c7d004a06f46b980390ad618943208df522821ddc82292251be219a61c183791bb219546d74641a33a20522b5c031037a00040e882c9059e150c6fa8641233a15aa320c031037a00040e885431bea1bac37386410cd63ffa320c641167d06f663e881518fa06f43a9846f0e990d9e00086e905821b9416792210afe0a2c34f41bd98fa06f400082c1059e19a41b39221051a039408f843d1bb119a60628366837b31f46e2803b000235446d783650ade046468381bd01e632c20dec0011aa21fcc3ce90fc8063421c0008d5105820b241678d2b0cd20a3414592211b5e06f42b78031054a35cc02181810ed619148a090f11bea1de46e24669837a0b2416782a506262f32332cadf0bde2b82330ccb122d237a232ac6e90dca15fc62e4651870a1d52320cded07c23712312d09d18fa0db46e245f99b260dac6c545e986d633622e6cd7306d635aa2c9c4d7099a1314269821b254d162637586e70b5208e43244561800231940f68c8086ff00042b0837f1aa915860f681eb1969157600082d3058208348b485b686ff07bc64c4265955e2d2c5898329167d087616982c9047a0004160820f04ca158410e837506f231e210ecb09043a07b41bf8d76843b134c2628447000234f42ae821d176d158600082d30582083c6428de10ac20e0c58442658002359c6d98c711a8a36dc0f682648047358c6cb8d9b0046361a29bc53717722ed2019c4d3099a11fc6c780331b360da41f08c2c8ac300046ac81ed1bf1155637486e70b3e1afa2a5c23d06fd099e00086e905821b94167857304ce445a2a1c2c9059e14ce35485cc8a0b105425584468263035c09844bd8026084c03a801e893b004c18081db1fa6355c096801f248244da235c2ff1e95115616582bd05151146009857d25a90dce00992e68697004c939863a865b0cb41e083bd1cdd0cb673b83bf1f050ca66c28fbd20f10c861388bf68027004c420431d8a4e1c9a00ec7d50ad9004e00e88590026155218bc2f923f9066e285887481ab0bec12a8ffc8027007442c84550026066c38e8321062e0c742c984a70a1614a43e988130a6636142a591831176004c0cd918301aa21ba18bc01d10b2004c18b84508643004c00e8859097a0c5c989431d90f6035447a42d58d1a4c5a100c0df0d3d0226271931680330c4c0ea4013865a022400e885906420c7400983d307aa41ec2b084dd0a0213fc2f2845504020d2c24e85290faa1d747e1854306e62242009c32d0b12217c194801d10b2022438e8321063a006404a92a50bca004c235850509160b522c4c64b003a16222b0c321063a0f4c2b083d48aa30b6479442018a1608022a1c6f5209e0b6c439432d908a007442c83f710a10b56419862510c9022600e845110b1004e00e88590aa2150c37280890026187416a84a71bb90b5600e88590bf2004e0cd801d10b20b54044832d0592131418e832107a20ca437389110dca242448784e30bca230c16d86f5100a204c6c288d704ba0b4c009824085ab131437285510a86186494482d48abb00046a68d45084a3572009c31d098a) (q (ReplayFast.packedGroup 6 0x285c51d83f3144502b632f824b0f161e2480790450ea205f47458f27015a0fd4193407983b60bec20386130c22026c2f280031aae09b433181370a62038c04b816100f21c8c29183b88367374c0d9456596962d248948a5a880f0bec04d85e500063f4c0ed82df19663f9c6ab826d0416175c163830d030616741c381cd063e07e617d8959013b372c599409b85be0b3c37286e900020a3404d85b70af21a7416f82cf00020a2c17d82d30136083409b828d0b6e15e40688687003a1bac37486e50dce10fc22280dd04da19140c1872302b602740fc8d4b113a372c49a41f990d6372c449409d80d615542ce839c81370b7c16780010516034414686870dd60b4c37486e505f602740ae87212152026c34e80dd0ca2010449e8d4b1351026e37582cf05be000414686e505f6027439090a90a62056c0ae828b01a21a1c00e835f05a6135c26684c50dce134c2ad857f258a1a6c1e88565013607340ce907d0082413424186410c7a1e1c32a87bd0c3e07e42038d4b0cc22e4c2478b968c7b18f452446558f0e35e43de81f91a9603bc5cb41f994d629bc6928a6c813b0b7c167800105160a3437582d309ae1ba426282fb0caa04dc927809d048208ec0c181f90afe0f4232ac6e50dce1c8c17d82df059e000414580d1051a1ba426686e50caa036406e80c502c21a740aa92c50af2010433482390ce519a60e686808cab0bec16f82cf00020a3416986e90dca19a434e8c7f02c21a2433180410ca91a2612090a3063d19a617d82df059e0004145828d05a6135c2a292c50d3615e4071804102ae1a2478c801f00ce02040e682390cd11a2600081d512ed1a065878b0d1bfe295a334c2cf00020a2c14686e90dca058406f869d258a15e433946619b1e32b46d587f11bc1195600086eb0dd2060c10e8667039a227a328d24f04da19360c1823a8c8b000416985b7041a198c136464197322e547ae8a708c7b2b0c6ff8ac081374c5404d4565803a159478283a68c7713c419790110962134422446258c2a2f0a2fdc6e109ce1e422fcc1e3263917c62b990128bd3141c2a545cd883a03dc24145b3802a003c29945978d6e1ac40354593892a115a2b5cfdb0ad610a22c6c1db04763f94228820c8adf1d747e18ebf1fae1bca248c0ef092115ae3e087668ac307f410482d68abb167c340806a8ab30ec405c435780aa0d5a2aac5d70b4e01aa2a5c4df0a51150e28c91e4821b164408645379e220cfc2bf86fc8a6b176403c83b48027004c7bb453380264aa222fc0131671109600992b087c7004c6ba43e18026336a1bfc01324710dc60098d2886cf004c8344365802618ea1a3c01312310c7e0098ce6861b004c31e42c78026335a057c013015d0a9e0098cee8547004c633426d80260b1a133c0130a69099600992d483f3004c0fc421f802647aa10ec0131191086e009929283e3004c94841ed802617ea0d7c013250d06560099022831f004c85e4183802642c2045c01320ed01ae0098558803f004c00f4047876a110201fc03f1d4e0f8c7c9403f87c20f9474f4025809e4782011c1b724bd0076012806b059e1b9c1648025008e00fc045801d004616cc00081cd00de4272045d19d054a060a01fc08b003a008c02380250b66000403581cd00de42747588385000216cc0e682cf059200fa045c02500d600740238025004616cc00082d30dd20b240e6823b0116063c0ca8d63199a087c6bd91b108da17320cac5b30dd2065466882211b3646c423685f8832b1ba410d8593236211b42f4418f80461b9458d86e7163a1aa4012848b0db2042c2988b168217138c285840b0a520ac495c408b85a60b2411d80010b66073416782a7031e19549a28b1123ee086c1bb8cd4803b011c01280230b66000426682c9003a022c0e881cd0a620c4c0b2908702a9022e012808b008e0b2416785330dce011c5a5850b004a122c3728b4909c614a43e98813003a0b4c164917d0e02454c589401d8046011c2d98001238a074400e8313166900763738023008e16cc00091c503a22d2c3728b49004a122c16982c1003a0834584804105b61794036808b8a622d12036c4e30a160c7a00ec06d0046011c2d98001238a07443738b4b0dca2d24012848b0a6204dc9278b4514b63b74271801c80db008c2d98047000247140f64047832a008c2d98001247e075403680471a6e16a4012808b0dce2d2c3728b491626409459f862b1b0a37346ac8c85102e14c42b18fc3168a042c055917e808f065401185b3000248fc0ea808b00da133416486e7059e011c029815504c906560358024831f1b6499f408ba47e008c812909c80db008c812923f213a004c011802500d616cc000923f03aa05cc37586e905820b3c2988b290356156459092a1096d01ae29883130d8d011e13682a9035d0096012802300d61ba426686e709a641ac023406ba04a009601181950ca201ac011819500021b7463c8d8f1a9a35bc2b18025011501ae01185b3000206540e881f1031e19bc03584d7098a300c36e92211b560f4403641f1804616cc000819503db074416082cf05162c820cac023210e0b2416782a5008e133437384d30ef21c2a01cc6e9098a1b94269869f0d4215fc22440338d42439c2244031806200cc5bc85ed16f900ce2fa85ef17c500c65f28b7f0be22fc2011c031004619c40c740238062) (ReplayFast.packedGroup 6 0x150e25585428b9b14842e6417d861205f2328c2f920b5141627885048c9b13fc34a45358ae643a2153c2c5054d0f261e485348b6f0b042db46458c06317a133c8db04cd19062d68cbc8c7b049c69d45f785d243da2b2c2f51f910a9e16982a68a9709e434244d585e23f8430a8093199e46b447744c789c6263a203c1db23dd100e203817502ee091c41e82e125ba17940018403061e10aa201c40310711146253806c88071144123817502e20b841068093002f005c8b18402893b05d40bb86e705fe0b5a228c861048e05d40b882e1041a020c96e85e51ae22082215c6e523d90046008842b00d217148b5442b82e605c433681ce884f0c2416b420b85de082a203c2470501100e0bb817105ce0a2a1dcc4e30a710e1e1818f9a861b1a1c186422d990608b4114437d851a070c14543638a1a129c193c4e30a510c360688fc4859b127c2a542c785d24bba125c24b11d10a0605f883c8233140c21340bf861e20e416380bf05821b942a9854502ee05c4146828b1d1a046434380d101be0a0402088d11a9621c2163c0bf05821b948b588b902ee05c4146828b1d1a1a1c06880df1a9621b205fc311017d0a0600b8094817f05d40bb80bf05ad09b6475868d11d102fe0088017024e025405f403585c205d40b8801704c600d496e42658c2e4b72125c0d710f1082e12b842a83f3049c37282f11fcd06ce18081db0482049c17682d704ee09e42c6808d003d05f631c870c815b02b450483fb140502b620183f71445026e0ce905a80e31b3c36a8fa6800b01c404d82df059a0014145818502e212744be409d899e135423f8531121501c604d82fb1aae076c16f8fe719663f4404e8071015a1d7c1a2818b04da087408ad099131902b60388527013a0bec04d81db05be32cc0028d5704160a442bc80a904da082c14885790dee3f9c6ab85d70cc6185c18f809302c102a61208265047501c604e800500e202a41058d8881530bec16f8071013a026c7e98fd103b60d1478786fd1fc2140c0be407181520bec04d8fd103b602b43af8345031606cc056809b1fa601c44f3809d03b60bec04d8fd1068a3f4c16f815d0a6205f404883e11e3204541d2417da186374c833407183b602b43af809d01360bec7e8834501523f4c0be904b0126279c4c7809b1fa60bec0ed82df196602746ab875f04da43247e8853103160c341a2808300e2290c531829f0ec22044827865d1ecd01c60ad8943225201c414f88170ec220447e58adf15661b3c7f5417d85f60b7c0ed8cb301363f4c7e8809d015a0d143af818b1aae09b4186898b03b60bec0ae815b0a5e05f411d906703063ee46e9417d847207e2056c09d05f6076c16f8cb301363f9c0028d5704160a442bc817d012602441e7860307c209b41638f19022a0994186859d26620e841c3831f131602b4298807882fb001404e820b052215e405482fb0136076c6ab86170bae09b206acfb1182d02a604e82fb03b60b7c659809b1fce355c46d821d04d9027604d8fd305f6076c16f8fe7000a355c79d8fdf041a179404e9067013e0c7c06a817d091614c405487170e3a18344f389610a1a092c93d852905620bdc3ea8d5b182d092e26e8143253d02a604d8fd303b63f7c17d809d20ce02a465b85471e760b7c106857d1fce03540be85311aae0c7c002824b02c109fe30a87228497333c0a185030c2d03562be82fb1e4603542eb859d058d05f60ed8fdf013a019c04d82fb05be3f9c0ed820d1aae3f7c7e9809d20ce0c7c7e882811e7615f465980050152099465b900d0a8e16b412583a502f9092e38b87130e320c9c30b417d965205f419d807882fb183430a8ccf015a1dcc242817d0f423d9c32b85f7156e03bc5b2417d82fa0e041b48f9882fb3e7c1c28e488153026c17d82df1fce076c1068d571fbe3f4c04e9067063e3cec2be80a901a9027616f81db041a0bec04d8f3b0afa3f7c7e98cb31fce355c78c811504fe16342eb866308a20c3418f82c70b3a0d8c0be83a5013a092c03c8aae86c70b7c0028f3b03b608342be853106c6185c37d814302c10d8e2988327999e058213fd07100a60352125c2fb03b6045478c8f3b05be08342be8fdf20960e9433681b3a32e201c06a417d85f6076c16f820d01363cec2be8fdf1fa63f9c6ab8603058e06b41c380d5063e02a618681f8800b076c04d82df05f6001468082bf05ad001604d82fb1aae076c13680050ebe062c0c290a705f6076c002875f05be026c13f82d706e602a408ac05500b608ea054c1db000a1d7c16f82fb013609fc16b8373098e045426c83d1224e3c640c28289015204dc1d2890b0e3205f495f8c77070231ea0bec1290159045617d81db000a1d7c16f809b04fe0b5c0969162815b1594557400581360bec6ab81db04da0b7c2f285d7000632cc00283cf0af644243264005813617940018fd305f604dc0ed84070a7a184c884823b000a06ca03cc37d25b20dd41b18e32800b01e40ed82fb080e184c884823b0ae2156c04d85e500063f441418fd3041604dc6ab81e9043223740cf806901c60d7c056815b0a5e1414081800502fa04543b7878d04963bac08b8f60815b101c17d81db0136355c13686631fea0bec203857111ba04dc0b081450136355c071842303b6184c884823b033e01a41af80790ab609b4331820b03d208643848f67015a)))) (q (q (ReplayFast.packedGroup 6 0xc66293872709461f543ae8fc31d7e3f2c4f280d10d0e0c623bcc17304811dd616f827125bd1dc63ba8a34828b27dc0a28771146a1dd438c8a328eeb0fec50f47718e2e051651c814513760ca450f476f85be09c437c86de8ed71c744fb476784e235f20a2c14513a11d460ed84d504a6189233fc0db203d05163a88145146605744fb41458ea228e40a2852702ca1d54253867f13ca137c89d82710ff628a23a8ca39129e1d9c5198751146e1c7c4fb47518ea2268c4fb8721146a1e5c402881320ea287a33fc2f724b6102c33f89e48ecf051478947518ea226223aac25500091d468c289e48e5f0b145fb46df8eca205c39d90e50cff1aa40758316894713bc28582cd0a5228a424584a302fe2812190c15b14650c6e17c8320863310244e8431585021d0a097c315063204bc36f43198eaa1d44431867f062a139418d83190dc2048c3978ed68ea31c4c3a888668ec31aec18b4755894e19fa3a8c67f0a160c54272831b06321b8c09184a71dad1d3e0f082048e9b0c14359870c8e9704a437380ff0e820abc1658e008e83320c20a852304521d042414315862a19fa39ec52102e20552398c1df03ba386a385c08f003d1b762b985710d090c5625383148d4b0d3c2a6464183b21b7218ac823062a19fc32084e30dc61c2c35246d189fa105439846cd8e3a0592320c67f107e218c38e86cc864f105427e873d0d32438406f8c7f22d2113a18ac823062a0c9c36886408e87147c20a830b02e2320c0aa91ff0e8312242568eb08da3208c19386d08e7b140c20a869901be1cc6256844a864f19fc19386a58d4a20fa397c509109d1cb618586bb1b7d1c2e18d8319024a143476b46fb883a03dc06c923487df1ec41f743278a1a0c9a36fc31502cd0c9e092831906361b8427187910faa0c9a36cc6871fc11b4643388630e1e1b3642e83fb109d14de31c918285e30bc4281853702321df419f857b0d091a960ab88288cff0c5442b464192622404389892e862b20fc18a872110b90c563208315108519061fc884e8c7739942e3430d9f861d7475f830d1f95185e28c86d08bf71a647f04597803a136a2abc3550a7a0cea2a9c33b0a090d9e2d5829482ff0cbc1b3868719a64c8c2f2817f20f50c5641f815b062a20a228ac6870dea179466944318f863ca218ac3150e3e20fa1b8cfb900690c5643184310a2a10c441f815d0e420dc42cb81250aa60c54443888d0a6219047d880eb1116146488786a90aae1cea1b8c5970dc214c4092831b06320344088867f0c2e1d947e185fb06e213ac43e88ff0c7623f4197901f0126113426888c10d0e321c16d8d128cff04442cb872102ba154c44686419af21884441463b91fe18ec47e45978dc2049418d831909de0b743ca87910eb620143b28ebf0de61a1c2cb81110c2f4394481459781a2044487288ed081223da218c719107d0c56370831506360c64273868d0861155e3708125102e0dc427788228a2b145428b89288aab17b4827455390fa1c6444a454d8a423ea22a2c2df2169109613081870b820752201c1af02a901de0ac82e904e2037c63f8077084a055c093840300ee09c425ecc7f01be0ba43fd81fb0515127650c83f31449100e790872680ef31fc06f827105d20a2c0008b8f00ee100c1028762884b438434c8cca880709c46e3801e878709dc00f439b9d2236521ccc261030a373a1b8c31906361e421b3c4f91a963f2c068880f1bde48aa1b2c5ff00690d7e1298392869708e403a8d4e868f0e24244431f8c1a065a151c1e1010100460088554850300442cb41b3802206ca136c0110979099e008834a80270044009426580220f0a125c0110849087e008867e843b00441b8421b80221a92102c01106cd07e6008864083e300441b241ed80220d1a0d7c011063d065600882a282ef004413341758022087a0b9c011043905c6008821a828300440f840bf802207b205ac011035d022e008819480d700443ee40438022022a01ac01100d5007e008801e802f010c8a04011802e1b64416828102e605d40bb817100220b8496e85e500061274187842b039a19b439140118022005c0b340118db205c40ba882d05020bb410692dd006a004405a4035802e07e442a830f0d99005e00b871f1079006e28c901a802f1b64140801b002e057401a401791ca006c36c828102ea05c43af860d105a05d436c8281002e3f7a00dc6d9105a05cc0b8801b039502d636c85530a8a0bb4049826480371b6441682810a9a15140b9817502e207342e3839b0732006c05f8fdf11c9006e2a68545105a1b640b98171039a171c1af82810aa605d405a801b221a185c798401b8a8a155c34f86d9050207a400d83b70126081412540b58a9a151441686d902e605c40e685c706be100c14081e90aa605d42ab875f0c2e0edc41e815b000a02d41368e8302823a5236ec2f50f0909b64268827014a20d2125c5450aae1a7c00d80e102e2092c1368ec102823b1a05fc6d902ea05c48c380be8db30c4c41e46d785ce3c82368c4150956120a366c52702ca0c0c41d429d830e3cb214bc4ff0df900f614e829705ad002e01e807300151b262d4823922951ab613b92648d2b016c32a468585e24bca340c30521091586000856080470004011413189d204c2334c1291b85089612482248cc3000444d465580023c8a2aec1770ab9) (ReplayFast.packedGroup 6 0x1bec418830b0a3e1b9c1768c8308d218d43188839026e18f420d8035031611543af413b80d60464090883d106208a4185851f05da05f423491b7179a0aac1548053059609b208cc52702ca01ac08c86bb13b50466293806b024208a410a813b02321cac178813f026e12dc185851f0dce049c641906d0c7a0d2c75b91f308361fc42018c8f07420cdc36e86850e96276a08cc06b024208a42e48119045a01ac3da89da842b333c395824d0ea2156209dc06b0242147c37381270276023409f85c905e2085400f86fb0c021fd210ac229191e01541cf80ac8277149c0358121042a08a418582ed024e210c09d872b068e08b63ee8558842b08a428f82ed107e121424185cd0e560d341a7841b0fe21edc08c868507a6206c11690cc824301ac2938121094e059417680f7102203f4418821507a609848e7846908fa11c433884a3025e0392251c3a506720cb403c8a0088d319ac64143d3831e084a10ac0ff102203dc1e984c30ee62052090c52702ca129c075806b0a3e049c293830b01ee21140688215096e11c4234846f19061cac281929501ca093425192cb05e2190c73283a100be04843ac87d71081085642280fd102203dc035830b05da049c29380ad108e182c35886b701ca063c41082150f6e1caa305c81101ee45ec3058814908f03dc28f812708ea11f41a68c830e56140c94a864309460392422c8111087149c08c872a908314a428489f287a70bb41e98142907f12146418eb1045118063008f250d091f7618587dc89471bec28f84a31022100a251c2ed024e0c2c0ed8cb30dce19a42818119068e0b142518c82906b17748df43478d621adc3db824b058a35a2126c6fb0616140c28f82ed0126333c30a8fe1068e09ac34b822903be0934140882e829f20c418582ed04521cf4408814f03ba20d4641483d8d762f32097c165061618342038ccf0126147c37387b501b20d1c114824d090a1ac435b812e9077040407c801e855f0614130875e825f3654093812f08be0abc2bf83d48f6b0c2c28f82ed1b421aec7a387b501fe174e2e981409073084c10881dd031600d40b8818f0e7a106c93848358cd6084a419cbd90d1a2f52418c5fd0c0e0a043318c82905f44c4244406b80d60c721feca1907fa282a416c9c106522892415c2ed024e0b5c6b481db0c911a9627e86fb19fa31fc40886a50fe10f4e4088164863b27c41f989f2858b0b2c48342af831633ac69f414184e20aba035c52707a60c743948fe10c2a024c17688c50c2a024c280814107ae0ec4667809305da0594035873d01b20b1413546038c26180c01a420b8416007a414c4e309be28ba1e9c52707a601ac18e462d8d7a1ad4316460b829a05922b2c1db04a608321e9c09f199e024c17681270a4e05944da80d90a42054c0a68403049a0c7437286151fc209ac394828310361a4434b860b03ae1e343388d9508be014c123866b0b6226444bc89850d521592126cccf01b20bb4093824c84d718547f0881b0429093602a824d031e32ca126cccf01261404176812700aa08740c783b1104208543098603006a0d3400e83d3049a0f5a097cccf01260b2c680812f0c1a09aa413c6bd0b6110be346842e904b063c02a848490470cfc90685750af63252410c0011be5182e093860b0231207e17a8ba0902b03f40b8818f0101182e305818f050610aa408c08d02e11a9620a86a525f1100e1838402829f0bb409380f701fa053c0a681710536063c0468e5e8ab346dc072443f866a4c7a1a3c0fd029a05c4105c18f242d01ae66780930a02059429086151fc210fc3ef88110e52082c0358815096e0f5c268834707a901ae3518f25228a01ac7a38559201120562e680e49023333c0b2843f01ee039221fcfe10dca333c2808521024e105421f84db07620ebc0b8808b00860d4c2a6480f882a14842a6848909161aa420546558caa19ca403c0e5003e023408c47f984ee0a923fac015083a386a3f9c4070ea11fc6046801e8fd3137c3f447ef84ee10aa3f6c3b50a9e151c360460b8d0a182c39447eb83b6095c10647e989c230e23f3c055003d1f8e22a8fb705211f860c28fdf04221bdc67547df801e03923eec12703b60394063842a8fa3005406390588f9f0cbc258839e8f9b06a47f44581819608ea105cfe1041616040ed81290f3a0c1c79e842b093219f40b98645006919fe20c867e8f73033475d47b78c22180401a47b1830a09c43d88b8e8f6b04a40c282711e421ec622a8dc70f5f077410e47ad8eba3eea3d5c26123bd1ea6374905e825f049c1768093199e0b5c8ae8214801704bc0054739825e1ce23d1c12f0f5d14ee097853a8e6f04bc39b479fa0ae01a23cec3070252183417381db04ae236c65985b702e6355c344479b873a16ac645440784ae101a3c8c277035d1e3e12b81db05da0c1c09488db196605cc120868901b2355c13984d324a91e360498d908a2b145437947899fe21f523c2c19d06f6027c690477d99d611543438137234a1bba3b5c4a724f5190618b93030ca10df6315864086430b9c0c2827106f90c661708f21032a062c675414593ee05144b683190641128e30881f08197032c251431993ee1dac18c47719dce1f24166476b828a055c4b6431986321dc2251c05702110c663b587710946287c18c83f314250c6651c894f063228da251c71713ed)) (q (ReplayFast.packedGroup 6 0x6a42c3436f8dce0dba2bec2e100aa0d340c7813b0afa1a0e322828108d5167e1a6859f090919e625f911a8277452c09d42118c2a3f848d682108c6b147c6d045e38836085a0d8cee503624a3a2e8c5410ba1133e25684ce8b571edc391427d9faa1a0c13e455d8d7a0aaa1e8c055202e40fc0e9424d9216105412f82e10a42055c0a6824d095a420c3a184810cf216ac8db80550c0620c2126c24d07a2213494743d1803a1aec37e8722849b20e4126928e849f121424085bb08361b0201cc0bb049e00e419bc25f05c203fc8db83370e4602f430a86451062014c3ee8dc70556170c2ae433781fe14846d086bb1aa60aac16580530d9209b2127c039096e093c2f18160849f03fc19b83d0807302ec12f824f1faa242c18782e10a42055c8db80e300720e3c34f87231fc21f8c93086a3229e10ac244818f0c6a170c3ee469f8a420c3c12f82e10fca211c0e585bd0b8606141fb881a80731a7c3918fe10fc6451441280388d3f14843f281d3039616f42e181850c6a0fdc241424f896e093a13ec27d091118c633685bb10ae084a2f1c1570175093e41c8fd5090a093612781d30b3e09322acc55900d1133628f827f1ad9113e1a6882681031c747a38415061e097c170908702c213f403481a31d660a9431882ab05960cec31691930bfa113c09b8212808f1c74187825f05c2242c42780650b8a011c25f84cb099a14840b085e30e8218c40e681850d3e04dc040469f82861b443f8919324c9178e0328e89204e40a48ee8143251a0b5c19981fb0d3e0732023c84f0e2e1054023877309063ea427e85e2808f097c20a884f0b8a0e64485830f05c2011c0b0875901ee0774353803910850e660c28399039a405c23f40398072498a421c5c5082a112c22684c5071a210c1cc847e808f019417084fd02ae3a248139029002a4774368928d1ad200e4023484f8e3a1054034800d0096013402785590eb218c424284bf0676112422380df21d1020604581dd0101178e2d5838d229e111a09dc13b0c851566025804f1f51128e42e87231fc2172442786bd0946010a267c043069a16f41d1405d90a2133c42081a3055611b402e44cf803a10942f181a5204a3ea424284cf0d6a156414c45e3884a3acc15581d3039615dc15290e90cda412c0fd855d2646178a42fc1a50b611bf627d86b50d7a1edc12686fd0532077c02148518202210234fd017082a433c02b809d08fe40ac42884bf0a92409c34f844a8d4b097c30a8fe11e8e0c3c41f8161199e1f8430082110d461a940c3885490bb1aec2e4884e90b3097c0ab8ccf204e436402b919090af0b2c0ef82a910ab1ad401a454b8836152a428c52110a1214e867848090a303dc0c78842803300640e585bd2055213e155884f05510f4612f87231fc213fc30a87db07a23ee426884cb109a122435a86bd006a492c0c38018909f09dc0d1814e8fc706143f148478a3e0c3c12f82e10032074c46e818710120fdc0d3809d103520e680b8838871f0e3c423484da04a20e2116c2ab055206e411648499e8e058412f82e1020203e4420818f1fbe03946a38654908f0e449754845a5e20062421d2030d0611fa420cf4702c21fc409b86ad81f21ab241fc09101261d6241ec1870ab120e612685a103a5152e35a854a849b074c12681ca8aef074c0e585771e5520c60c7826c806700cc2254823a186065a40dc6350911205600a91b70e79204691e847e8fbb014c02481d28faf09540ed82e12032065a3dac00100311eae71881171c391dce0b0830f1f191d7e095903c8eb30584187873c8ea33324108474b830a33ac7ef474382c205348ff4741a02e434424246dd80d2074a35bcec302223bb2358c1df003e0ecc32a457d842615f410646a581ca17248ad469da2da180a341c4d30d060b5a32ac01f0fe2020231ec4e309c22f0231ac41b0d0635a401a46318b821eaa305d28102e906fe0df82cc8be3195411f45cb89822a7a2e4c10101f2053a2bfc5ed12a515660ef80348987061497144a3817a1912238c2e716dd11a650d83f3144d0fde38483f6887f1a6c21f44278c06326a1fec4ff04950fde322828087a70fec4ea439ba106070c856434b928e0fdc4a5434793920fdc4e643378d7620fa126c5770b8d08b61658d42842b04ac81a420b8836180a035c06b2491053e1058091003d029e05389ce827f04fc1fd83f3142d04fe5118401141d04ee0ef8212825f1b9c0ed84268233024c30a83d480d7149c0b2812f0a4e01ac08c81270dce147c20a84fd09b60bb41858831027626d467e8c7f0d4a023425683b50a7e35a419d844f1e1e09844c1413b80d60464097883d0a3e049c373841509fa136c09f874300fa053a097c52702ca149c0358119025e20f4193872a825f01ac08c87430e82023407f812198fe2f3208cc52702ca01ac08c8121027604fc097846d0a4e12dc358878f106208a438782ed042a1a742f8857f0316433464783a0842b01ac08c813b10620e6c4bf412f80d60464090813b027e1ac43c7883104521c3c17685270e1204bc10a869d0be215fc0c590cd191e01541d1867300f209844c04215827e1c2435b878f0df61ed441882290e1e0bb42298215045a323c02a8823073d08b61768533219a063c03e818b0bc60a0210ac7e50452129c19c905307fa0a544f1868d1eb23d342e58f94827f) (q (ReplayFast.packedGroup 6 0xf4c0f483f30716289402e82db08a10f4e1f98005133d0f460ab9228878729043e589a6877b29143e589aa876714242858af2858b0b141da439990a611fa1c5c31d06bf1c7409f433792961d244cf431f92ae021c4d542c58bc20b5a142c18f0ca909fe17687b084fb0a14410425185ce0b12126c48d0bd108b616584bc83f70be42a241df800a05120ddc38d246d06c60ed835e8353200434a409b8602026a0bbc25b02ed04ee1838688823300144ce40c9894e3da2061c0c30015027606b8bd480d7288c4db8623144d017650785f5133d014e1d992f68033076c1e1400580d6014c00c852700ba101c18f860d0b1e1634035801904aa00144e2405d80d6014c38b801904aa149c02e8081013a046400280c88233095402e82fb05c2076c3d485aa81930bec12a89d912be372c89d81a91eda1f5a04ec2fb05c2076c3d485868103277c1f989e080bb430415f405380d6006412a8005009b0f4c4e64047927e0ca44a54039938625d40528a26803301ac00c804d05c2149c38b8039008e02ec02e84ad00a60be4138890b02c235a463f8d151082214434d834f0c5a121202ec047017600e403580190e2e013438e826305c2149c00e805305f209c4485816105ae31fc4da84bd01020172029c9af13da258419489e0808f00e400c806b009a098c170852705fa055c09d804d008e12b403582e10032098c38e8717007214840ab84a703be182420a81bb013a0462023c06b003200e4290815705fa098c1708527008e0e1c07f8f4700a606c2023c06b05c20064131804d0e3a1c5c01c8157094e077c304809d1ed2011c0a6880f00aa40fc03488dd0191077e3048a4512ae289c28485290faa036e7e180da827704ec1c380ff24ba3d1a0ddc5c5073100e600c806b0e2e00e44ec895f135a069e19489cc80730134035801904c60b8417e803901fe3d1c0d384ad0a9a47fc40a834d069e1ad405c818f02ea327a0d3c52700d60b8400c8263009a0bf42908157007204ec7a380ff0e2e276430484a703620aac354917d135904ee7a380ff00a612b42e2854d23fe1f7440a834d0d6a05d441840539e8e03fc2908129003a471440a813b204a014c947818f053104ee21282ab0ee6074c2bb86bd037a05d431886451ba620c208ccf69019325e43158984807325ec0358019009a1c5c290815713b20274304841504c6149c2538f690816187c35480c9095a17143a18483198a00e2064c06b0032013438b815713b202743048263008e053440783d100aa01a2023c06b05fa148440a815501fa053c9644039808e00e40e940a78b4211fa038c62b13990136026813b023201ac00c871d009a055c955404d814e01ac00c871d04c60b84293816100e201343368d95026e11c2026c18502c223740e6804d0d4e02349168fd904e2210414587af1fbd02360c288dd039a0134299808d0e9501c629380a7003201ac253871d105204ec98485290fa6204c131864b03d2276435090ab0376069c0ef866d0b82171425b8071067a3dac7c282510ace0ef4064878a83bf01ac00c871d1052129c053813b261214a43e9881313b2069c30f90ab03761aa4350852702c2242c18787d51f86098c17080e9096e331405d81df138a068c42081fb109208b20fdc30f05c210943a0901700b616bc23786b1055209e401a41df80d60c3c38e826303a60e442d8867302ea17943b9908f13d5069e7b4870505ea2572074c7a11f41029e035801902760bf440a871d0a4e055c053866d0b8a12dc0d380e308e1029e0ab871d04c60b840538185098648b40718ed91fb1029e253882913b21a8405380e921563b4c36981bba2fa042c4e041a7894e1a8405380e921563b3a09dc0190e2e01aa08cc979130a264419489588033006408a40db9f8e1eb204ec2f5135d010e31183d88073405c94c401980d6149c09f8019008600e419b80ba8073010c00c813f00d6149c05d803912160124187825f05c2148436891b7017220c403a827f041a3f7c2be827d0ac100e601c80ba8087006409f806b0a4e02ec8e28039849a00e200cc13f003201ac17c852710ba128c3528722803302b400c813f00d6149c032814f083a0054187883f0eb2205466780d9204e036c021827f0e461a148a2809d099a122204ec38d0231010e28f87130d4216141fb8b910911006609f80ad00d6149c04e825f027602f4322827f0e463f840ef8043030a0ff40d3801880873f8402186a30375077e19784ce837740ac006875880873f8412f8ccf0c4a077402181a701161a8a021d02b00861f7a09dc30f202e097c170851f1946202442381a70b8606ec0ef8682813b04fc056806b0a4e097c170830f0396074c00081870b7a04ec05e827f0e4619147f08043006a453c33e84ff03f6027416b81dd0eb107ee1a7838b029e0f540fd916c89ff13fc04988590f22459441747918716046209dc25f05c20fdc235883f02751ac66b482770d611dce35a918c83bf077c3214741908a12b41d246fd9486100450d46d18092325a2c2c3310c26061c2e185848d93170401a46a7a0fe435410645a59fde169488c41df83be34221e1c1a907860dcc16b458d85f6076c170890b107e05843c882d68b0f0bec12a82e120e2161c2c681a9108106ce12a8587035206ca2d5c1571e8e03fc411855d02ea16aa2aec1ab0ab909fe306827e8d3f) (ReplayFast.packedGroup 6 0x2ac5348163031635a40ee868701a23f6c54a869b040a065418b44a385be09c437c8a1887ef09c41fb871715310fde16f86f90e2e30fa154c13f1e264a7c02e8131028a4c643ea8fc30eba0c1453f8be5053e413c04185e50e2e00c41708b2304be0aa41098edd0d661ae441e413f87ee04fa23fc4fb0d3240021fbc13108fe13841fb84e318821fa4605842d17cd11fe27083f708fe055c96984e108fe055c0988bf909c211fc03b856688ff11fc02e8131028a1c747d88ae488ff04c41fb84e3183e0fdc271813109c212e4251805d026230ec24a80ef05ee1abc00443f7826211fc610871d07ed11fe27083f70a161b8c098805d09fe051424a93190fa6204c3e2847f02ae2fe421686af208e1eec60d82b508223b5c64883e7183113fe098805d09fe159e098815717a513fe0a2847f8b621c7457243f782620fdc6108c4102622f9c270815700ba04c461e93190faa3f0c2838aed181614e413882b10ee21bcc68c8c3887ef138427f813100ba051424a93190b621f4c3ea88131f8611fc0ab8c1f17f20fdc6fb8b830f1e2ec223fcae515d6411c35782b108fe042a27fc05d026205142d88bd302ae2b4a270c13109c2139494f871d1521133e267875a89c304c478984e109fe1c744f844ff939627c498c87d31026125409482fd05be13fc54e8a9b0d5e37dc0858a8914ea1a1c346827108122a5414680fb01ba09f42b2c1e1003d13fe98c87d51f861d743e9881309fe310475f8fcb01a21a1c2048c0a89ff3f0c3ae9047056204cc0688a191f961a1c20489de89c304c402e8c3d183a01740988a970a16129c2948c0917c21f5413882df0df21c7461d44cf8f8a49121ddc21d02850d66850821c86330bbc1388d6906310ace1ac86430b521942131c25f0809062e170818b1db1058e170818b23f504c6098826300ba058c0a2849505661c3c1dd42b389c2051428382b2885b09c4818416384c604c40b143c385fe159a159c5290faa3f0c267416380ba051438984e10a0e125429487d51f861c5c1e141318262058c15989da8803379c0e542b380ba0acc0ab84e1028a10043aa89ae880311c44b042b384c61c4c02e82630e2e13840a284950a0e14a43ea8fc3128627ac2aa89e882c7271c09882630e2e10044f4413184c61b9c29382b304e204c43aa8fd30cd2049c0b141318566098c37384e100ba04c42168145136211c44b1827f12fd10b60989248863309c418283188317061437382e7171e07741828271025235a40c58195040a320c2e9822886331fdc05a86b9034a416a098c2b304c617a438b813103ee1a1c0ab871309c2125428385290faa3f0c21689711f1625ca0fbc3050dce0b9c138812705ae07746b483190a660c5c02b905a8263098c15985e90e26098c173871709c2125428385290faa3f0c13886e7085a13fc5c7813104be07dc1468687131e1be42bf86ee82630b9c13186e704e2138424a85070a521f5438b842d09fe2e3c8638fc3026225544a985ed0dde358449d413189c2125428385290faa1efc3ae87d305ce036c0988a2f131e06143fb869b0ea113fe95b8938885b13842388401137d0ace13184e100ba10b415989c70dce06cc0a2809f0a0e125429487d31f7e216c0ab895e885b01741598145138e13840ab895f08e226b2159c26300ba05144e3871309c2141c24a85290faa3f0c4a089d70aaa1c5c4ea413182461044794813101ae0aca1f9c1e109990ef61388185051640743fb43ab835e06c2137c26f0a750c8e0c2856484c7098c4ff832300ba098c0a28c2709c216c44b186e3092a14a43e9881313b6271c03b89f5208e104415a8ed7075627ca1ddc40113f50cde31089f286474924131c3230dfa098c02e8145092a141c27085290faa3f0c38e83bc84c7138402e8263028a27640ab833684c701744ab81450b261f543ae874904c626aa159c42d05660eea131c05d028a098c37e433792ea11c43aa89c284c7255c2c987d513b2098c38e82e112ae036c52243238646055c02e84e1028a16c419b871d09fd0f461e08e0e866f1384285805d028a125429487d51f8616c41e8805d028a125427085b1028a1384285852902ae1f4c409895f1bee1d544ae4323864617a424a850b09c214a43ea875d07e60cda24ec7cb12a90c8e2f483230802254c2c987d3102627543aa849c8c47097c3f0449d9bee26fa191c71d0bd2125428584e10a521f541f9894b06461272154c2130596077410282a88bd301740a245e19bee2b1a2d8c2f70a7116ae24d848d8d5e45f2238c2f30a7111a63108d7880bb017418e43f785b63b9c5e980771835017602e813e82330d8c3e480aa80bb017438b846880bb1c741fb805d02324a6c23843f78e2e017430483f688ff1a1c23f4471891a28621fbc3f708e116368d1861c8b0f04a47a380ff0b0b07ec11783ec8afb096c31b90908acf09643c24545833a0e4c11f81e323d21af431f44ff880225c21e1c4010785133e97f89fc899b0c0485a44c3833a484c1c940198002006225ec75d0aa1128e0ab8aea88ff142c3b88adb15ce11fc569448d85b6142c25387710a52277c50887d51f86022434389cb08ff037c20444718e3a2862228c6a9084b03fc18b43f7894e286c4a4850b13be14a43ba89ca87b30b6c3b843d38c4603221c5c62b0191017609f831d00ba0fcc38b8a2680bb))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c17b89c2862b1af40d28650861749ec4d782f904e22fdc01c42d58126188a03dce6700e301ec03881cb937e0fec4db407b83961c5c03d41cb80e201ec0e580711359072e09f871d1382072c0a2815709c64c643ea8fc30eba24fc75f8fcb01a21a1c20489ae83971c7417e81290a42055c4e0800505be0b540e5839b003a414466081fb135d0b563188a6514f20b6c253877100da29cc53b85e504e213e420a83ad09b6321c00e41cb937218f44e1407b936201c6038807b0193271c38b804c80e301ec0e589d90c120bd403880c884d74c5c7e58a66839701ec07ac157138d036e2df8cf481b3133c794408583124a8203dc08501b21c4c38b831300f6055c16f852306161b9c094803101b609c436b84a30316058c1348d6903ba320c0ca86b90d36109c771912d1a59036e0028523061604a43f280db030a10040e581cd0452323c73291b7219a063c659860281b7077c26393190faa296406d8b3080f700c4291871302ae0b7c18586e7025209ac35487170c1203d427c82d5028a129c28393190fa61f14128827103f618941d684db081e11940758229248201ec00f40f582ae182438b82df0a461b9c094825104e21cb425181fb1a620514771931901ea03ac22f42d58a461b9c0949051075e0a0434d908301590ace5128f5d143909ae373812919061c5c12882698566177c0fd425193d20fec4f040f58fa61f543e28fc307b6253451689a10f2e28ba06cc0850a4e059c13580d904a21caa06cc52702ce09ac06c83fb13f50366135852704d2377c395850305d2148c18586e70252129c01882d517f609c4251842d075a12cc26d842101b203d435b42d58e5a2fea135c52702ce0b5413583150ba600c218ac5070e1e27f44cc82db0ee227d403b89da85ab149c0b3870f028a129c396805d03be0c549608bfb0a1214a43ea8fc313fa266416a89f4862b148c373812918fe1844828808f0d360ebc18a426b869609ac24a85070a4e059c38789fd0062138c66789b50a52034424f89f4869709ac24a85070a4e059c38789db00ee4b0429487d51f862c1a135c1450e5a276a044c49304d50216042834b076e02241a5871d05ea0e2c30483d312a50e2e0ab834b93fe0224293803109aa27d426f82f5071627ca044c08906962514228800513fa129c27182f51ed218ac2858b8517f60b6c03b8771184511460a284a7091a138c26f8bfd00ee30921a5c9ff01130edc0ab803106960014044434b8a760512044c4511b0a205c7e18955127a0d2c16d80891dce1a1c841894c88a3129c55084e322fa1144545453b85ea14ec3158609019114ee17a853b2632138c550453ba2ae1f4a24fd1b506bd0ede0ab8956875b135c7e74085810a0eb427283b705ea0e2a1dbc9ff0e3a0fec52143ad875a29144ff850905ba139425385290faa1d747e18ebf0de60344343840913d90eb617a862b09ca0322042c13f0c8a021438e89f2810b289c1db8085092a0514512849f094a28741cd8a02810b0bd428586e309ca048c7b4917d0a52189c31487d50eba3f0c32a81df109628944cf82dd00da06fc14f8ebf0de617cc04280d30cea14ec3d18735075a3b5a32ac4e50919191651384a705ea13940358f68897b051462484570faa12f4517413182622f9231ec50b037d135617584d48c63142c2848aa28c4b03d43b1419b833627a230dc1dd242d109e213803489ab1a647e6872888bf46ec114427f89c61394541426b8d5e102a128c03105d61b9409486151fc2024c66789b509aa1ca4348869724f20364128828904fe148c22f826b0fca3994635818e8c23105467e8c7f215a00748d945e787f6289a2e9c60d1b6916a62f28d5e8aff15bc7ab422b84563ae22b7c37507020e0c71b405980b204122b3c035037a483a27fc2eb19f10fde17b8fbf1026435c872809f01d649dc6cc83f689f703bc6bc44e18d32420a261c1e31ffd128e8c4874c885f0f5c1d8801e87ef0c0426143c3859609d4054419385961cba0b7c1d7032647a20b6c16d02de1e4a1d5c6210b150d7e208842e8647179c823431d85ba15ba0e1c1851fbe1d2c0e1845484bf097c1aa4319891e451a177c1950e190b9e17786110539097e1ab825e8553076c18087ee84bf169c812823e836703ac30b408185ce0c8a018c081026200c44f8412f824e04bc13b83aa806300c40ab82a88063399c09f8713027e00c415482e9024e3c8418c81310bd206cc5758ae924764c643ea87bf1f8602ac55f825f15ce0ef4558425f845a097c0c2877c83670c64098813f055200c42f4831d03661f4c7df842905e60ac4283812705d23c841af83c3045a0fdc50c811913390fde61f8771186d0d7e5e08bbf02322dc20d9c1f70eaa1a1c0d9431da5364c620d9c7d30faa3efc7e1842905620bcc31e86f3178100c6733835f00ba04c409f82a907ee0c740a2929b26321f547e187d31f7e141c3738ad30a7211c442d82b1013e00c45e083c316ad00c637a803103662e721fbc13117a60c6638b813e855304fc098805d05523c4c1fb8713152205142c987d50eba139438787130dce0bac5c7827106322e0c16c85510266306c06890e10d32176c6c6861a86331c4c094830506322cda1fbc2a902620d7c5e942a9a4924a7c09f83050dce04c402e814526321f543df8fc31e2604a415482df04e22e3c1fb84a31536) (ReplayFast.packedGroup 6 0x2b20ffc1f70012149c0ff872309f21054183812906de08961d8873c83ff01ac0fb81f982ae02ae0558a41145a3d744a940f783fe42b2031c415060e3e3407b80fd0a4204a42568225210610fc8458693006a07e403141f780d6077c0fb421f8346409436e41ff81ba007a0dbc0b301620c1c09481b703a507de05680090dca161c389815709c2079e253807b0a161824294819b07f627a20dbc22f07c1068e2908481083a06ba0cdc7d50eba303454585511701065687f819881ab078490b406b8012149c0a2805d00d6059a055c3fb0566252a03dc5e7148501ae18386fb035e42cc39e40438abe3882004c02f00f6064c0388031092a0b7c229852700860bcc07784710972138c27280090d5202ac17c8271061e0c5c32891750516015c0008105002a04ac1f0806b0d32035439181951f622aa20cac9b50345035638b82f904d21c3426580d5154e0fec55040d598fe07fc64380ac80d709c416f80d50e261c7403540d589ba2a9466783628157010c23884e308a6041c055871d0e2e0352055c47109c600c4229852701561d8c4f58713032a17ec126419585e610a43b4881d08e213940cd8a8e815711c426f84e3181e1c4c7d88c10808700c42938195063202ac138803100861c740ca82df08a61c5c0d1838b26320bfc3ea86f90b5629520d1c71704e20b7c0938c7f01be06dc68a808f1db200040fd8e6103fe079c2a3918f062e194433086728157010c38e871715c2138c0fb93188087065401885270632010c05581950062114c29381a30e4506de13882df024e31fc06f8d150ff6023c76c8001036e07ec32881e70a8e463a0d1c27109f20b7c37290e10d32193480085e50bfe102414680dd0c82068c1f690df001a079c0fd83130005068e0d181a5003e0dcc1d88525043d010e055852715be1c8c0ca8453020e1d8c01885270bf6093424a8ae300861394526424d98fe1c2c06f8c7f05be438434c864d062617fc1e78291031a07b422684b5071e0c2a055c195049a138c98c80ab04e20b7c3ea86f90e263f0c1a8834b04e2138c68a8687262e256a055c0ab06a300c44da8f128157138c98c87d51f862aec0558ade863326d40b0424d8e2610020cac031092a065438e831b26321f4c3ea88130f7e093417f85071bee109c57d877106be0b6c0688ccf15890bfe2d58b02849b1c5c0cac19512d609343e988131bee0f6a0fbc7d31026178457141958062125416f8507032a138c98c87d50f7e3f0c17f831904e21be41a881f7149e0ef452341f7999e07dc06886871fb625aa1a8c2710dda2b04524835f024e140406883631e410c66018831915ba1f6452643198a0e138c98c87d51f860bfc55d87bf199e034456e84e3092a0d7a17fc0ab05b610820cac2df06a21c4c18d8af926321f543df8195077a2ae20cac31b26321f543df875d15f2104413882ff00620b7c2298ac30aa2294c09385011e420eb455c836301a2229c18c8687064a0a340c48641032a176c62d4363828634c42a7862e86a31c4c570430f85e6114c23880ef0972002435491fd2606416a017c02f028908465cc821114e10a0e3a4849c842306fc5ca411992aa25341ec893c805f0c3c03d819300e200bc03881930e2e1c741e984e3094e0bcc286927b0a520464108803882330bcc93d80a513c100be1418119005d0a0e2938161064e0464035c06b09be0d441fd8a1c80d7129c179927b014a00e4035859a844b42b4141908282330174293816108a21c4c002822509c60bcc08c83630ed504661fd8119133d089600282f30a1a0edc0a58fbf0fa60b346258c45044a2e4a1edcb0107f62bca1a5c34b14a10c3e03d819300e20f6c1874427a1da29521edc19300e21c7438b897309c60ecc25385290fa6204c4b48d8512e90c3e78983db005e00141878abb07b60174213845181be42b40564427880225a416d850907f610863b88af688032bfc1fd8af087b70c9c4b584df094e1c4c1d985290fa6204c1ed8aef00862bca1edcd8507f62c021ccd01707310f4e512832914890ede0528a248717138c2728a5286c70294511435198860ca4626434b949202ac529431b89c6137c57c42d592e20fec4b44193935a01c40c9807a84230c6c3e941938a4e05840c9895d04220d8c3e98fbf05aa077c38b8fb10072216a16ac21106c61f547e187d30a1a26bc17c827117ee1c5c2718b7505b64c5c3b886871a2a2f2a108c71d1381064e0188f13032608440ef89b5199e129c28382d501a214a43e987d510261f143df8fc306964c6c1a882d501de14e4158838b0d0e1b3c0fb83db17950e2e7ed86f317910d465d6835f174d0d2e566835f159508464ae834b1386084417c827117ee1f4c1b189c086972574253834b01be0d440a2821108121a1c1c584e313810e2e28685290a721f541588fc30de627021a8c95d061e08421a5c4a712ba143416a852904221f4c7df830f028a10a415889c10ee22f1c28681190ee22dca187c1270dce09a431a42d589c6137c5e44211975a2db408c8baa8327149c0b08193199e024c16a83130421064e09386e505be149c0c9869921c219341938c7f01be17fc18781ff079e023c148837f196611340c68035096a0d44185c5bd00ca0e820c9c95d0a1a064c16689b88327257438981270dca1f4c18584df17962e9c0c981fa8617257425387130fa6)) (q (ReplayFast.packedGroup 6 0x290a05ac19f00ca01740e9407784e21334000828c80d7076c15785fd02ed019e1b68f8e80c71304898405d847e08ec2ce82a680af15f417480630476090431981830d3607b201dc2df0afa02d4031823b0482067c33181730312264c6578068800b00c403580090a4e00ec02b825d000a01dc0b340058a4e00ec035800900ae097403385230cd6096c3ce800508a6059c18382e90ff608b497481af0806032c12240578076015c03b82710012149c0b3805d0cb605340f3405d8076015c312827100d600243ce800508a60c1c09482df01f601740d780ce80bb002402e801d0aca07ea067c2712016007c1d8928b0cc63dca033c4d50e4d017619780672509015e01d806b00120014229852700ba033c0b38c7f00ae06bc8d78762819f0c1c38b86c3253a03dc059c2df0afa02d405f80630476090431981830d360624892406385960214153405d807601ac002845300120c1c293805d02ae31fc02b86c7011e02cc116837e80bb149c0b3803b00d600243ce800508a60c1c16f871725d206bc361929d0012017403140b585be199c73d823f0596078c2d192c50069017627c832f00ba467c74083a10cda16fc2dc837080bb08fc11d866303c2025468e403b80d60024183852700ba02c4059803b04ba089c363837f02cd00ee004805d060e02cc058803b0a4e055c035812905d20f8c84581b7035e053410e80cf083e1e7480583e3043a0ba42998d310dee02d42dd8672807701740a68009000a114c094852702ce00ec138858521c62334219403b80120174293816700d61c7438b82df000a114c259879d060e04a40ff80db01fa08bc0d08cb3017e19cc904803b037903f62838453094e2a9429487d5001208f416581190df2066a06dc0b3060e04a431b8667046608e465986dd01b605ca02ec0fd000a0024035852700ba19bc335825b04ba42cc17484530f3a0c1c084822902aa1c9c6b686791f9a17e478a80b5026e17dc22a8f1b07c50426335867104b609743ce830702a20814084870f02fa08ac362824520260b2c66f41098e4e1b0c7e685f90d2e02d40c68da902123aec983405d80120014229852700d6015e85982e90f3a0c1c0ab805704521c9c7e686970d2205cc120823f05960a9c2be81ad043a402a02bc1570d8e42cc28082e9060e04a40a8820500ba422c0db823f00ae087400f8143019a136c1e485f1051506de31c86370cc60ff439340fd8a4e01ac00480fd04ba059a07ec06b00121e74002830701fa055425f84cb08a6141c29381670e3a129c55285290faa3f0c3ae8119049a020c1eb85e5209e066a07ec0050a0e114c035852702ce1c7400482df0f3a0c1c07e81e700ba41f41478687094e2a9429487d51f8606da07ec00508a6149c0b382df00120c1c07e8271220d06de08c8fcb033712f44d4413385b2139409940ab813606747fb823e815316f42e1803480d700c403589fb07f627ca035c0090152066c0948527005a161403580aa836b0b2c13a81f10479066e0a680a985be00142298009060e149c0cd8259036a08a40aa82230e461b0c26481b70ec61a64870864d19c617fc01a80a90342078411f801f0b3a074c03280ac836f00240da819b04b2088c0db41b58336002412c81570eaa0b7c0028453060e04a429381e7167601740558095211602140da87130c32417426881f7190608fc40185ad20820a3a0fbce7d260207c20dac085060e04a439186c30dca1a6416b828f0ad203740da82a70212068c0d08577198d079e12c874f072502ae00481570eaa079c38980aa834706842de81d28337066c16f8009060e149c3aa81a304521c8c189847f21c219341e141a380121d540cd82df0252149c0d1827108fe1c8c790868106264a8c64141a38626001422980090eaa0b7c0cd92e90212015c0ab8507060e08ec2538609059614a423f87d503461be44c741a394c20fec52f419b800a114c00483070a4e1d540d1822902aa1c8c25f819b0012068c0dbc15704521d540f341a380121d5416f81a304e2055c88341a38012001422983130eaa0b7c183815701f9066e13890e3062e40040d5918e81fb441c02ec2cb0b0100160a280050012017407bc14d00d71d8c0d740638a4e07da02ec05d000a01ac00482df0a420c1c0948063003a0894828400581ee002402e806b000a148412e87170a4e03f413480b3029a07e40cd84b7034640fc12741a38166087a0cdc00900d600140ab80f700ba129c38e8aa50e2e03f413481f90336142429487d51f861f4c409814d016602c4290825d0b8a06dc1f181af21d6107493280d10566068c2e681bb0d520f542f2821113d50ace55285290faa3f0c3ae87d3102600141cb839107aa12242f286a90422291420582b102662a32108caa50dea0ac416d8703042106de16f87b5036d09a6004806b01ee01740028157094e1c745528717060e3d1c0cd85090a521f543ae8119049a020c06a873c81fb0024035800501ee017438e81570e2e03f40fc81fe849b0a7c98889a88337129c38e8aa5033614a42858a2683ff129c55281ff0a1204644c381bf131d07fe0cd856d16bd07e638e82df04e2109407f85870aba1ad491184c509ae02fc92783d681fb0024035800505be055c07b825d060e3e347a380fd20ce0b2c88341f7a43a260207bc5e9028a01ac00481f703fe02c405981f901ee) (q (ReplayFast.packedGroup 6 0xd2064c04f06b5023e3328aba8117022c07487a10daa3eca045c6870d9e1e8436d8fa280f715fc2b7838506f23e02038c2ed031e1fc4106406d961600d202ec48f0ffe033a026c0051479002e00289f880131abc4f64005800a042408c82dd0dda1394091807b0a1603d400482190192265409f81bf139e01340a2839b1392129429487d30faa1d74126813300520344069800b138a257c0388f46809b042403d850b023206fc4e780c9027e03d44ca82dd0dda139402680090116097402e8453092a164c03687d50bca1d747e189cd049a04cc2cc826b010603443438d1d218a272412f90bf011d0466045804d0e3a275a084c05d128103d604581190212046c02e808b009a002438e827f03be04c42d8860d15ae03d45e8411b8232022c026871d019204245fa411980ba022c02680090e3a09fc0ef80c9150a04fc2d8860d149629ec07ac58f01e904260ef84950211002e4098fbf0dc60bdc86b90e50e0a1cec0b6800a821300240ef825505c21e2422b40f582520c040ed82e1032e0b5c0488277035e1a7c00f408ba492017602e800501e90176064811b000a149c984895f02ca001406489d905ee002409f8407132a0b8c38e89d7025e138c16d81450116273c02e87d3100a14a41a3848b0a29017602e89c48117001400480c9027e101c4ca871d07b2275a02ec8131f7e140486b90e50e0a1cec04f80eb0c3e1aa485987cd01161ab402e40718d5a06ba02bcfb112c500be04987f30c2a065a00cc1db06021ea40b9825703b60c043d48109035600640ba820e801301c4017800912bd00be0c98057005e069c03dc0c913b1015e002811900ae0b5400281cb034e032403d412f8772275a064c0050191046e002804c8233257c4eb84e308e1045605f83d6820b012c082410b879e485a084c2571ff9028e15d930e8143207c5ff400b80160fac05180a10f2a1ce422e8677082503f633d827a81ef13e421740db85da04ba067c4e706bd032e2748f0a816b143c93340b382560aa2057c0910c3502b61768ccf028613f4906820c815704ac3fa40a982561f42047c34307b9022612d83f680ef0c7c50d405d8e16050a018c12d07e5004e12d8778800b0014293816500261d540044013802600c202bc5270d9900ee0d58140802702a425380b50076138c009800900ba143429487d51f86015c13880770ff6345432d868701d61bcc158925a80ef0974271850d0a521f4c89987170faa3f0c03b81450a720ac47738a3080ef0974271850d0a521f4c89987170faa3f0c4d5871705b602ac7738b6080af00ec02e80130012015c38b89ec80af097417d899709c6143429487d310261cec35587d51f861b8416d931700da1a2c2f5805680bb02d409380130012097417d82df011209c4845805d18fe037c68a87fb011e400c349865b0ace02cc41d906280bb004c38b803b000a017401d84e30a1614a43ea8fc30fa6204c0448271016a049c009800904ba0b7c0579317015a1a1c0a280770b661eec0f0801f0c3e4282057c00500122b04346810b0d52026c55540ad8faa3f0c0448013001202d401d800505b602ac7738ab4811300144b0405d958a0b6c57d83b30ee1015e4098fbf024a0bdc3c390e50e0a1cec0eb80ed0b220adc13787928077129c009803b016a0174004825d04e20bec0448c7f0ff63454047809b0cb61a4c35480eb1076015c0a2809f028e12e48374089802600ec38b871d0112051405684df1f62313a056c5b114890226009803b016a0174286871d001202241668a2e8113097438b871d0fa644cc5cc80ab16d5017638e89ea8077004c38b80130e3a001405a81270012097417d82df16062b84138908b015a017406f8d150ff6400c349865b0ace418c01d405d800a2bf4357850b0dc6129c18d8af900ba022420887d3056a3b5c40987c50f7632441f38af0815b0014009871d001202d45708271015a31fc3fd808f1076196a056c00500261c7400480b515c22b0c55c80ab84ba09c4093871d05f60b7c18a819d0136196c3b9922301f220ec89680bf2166010406540a98a4e00140b2405d859a4c6457a4013806200240098527000a0594485816118fe037c01682df05f60c4c02e87230152023c05580cf015e02b2067c01f1eda1d8c1bd8106815f067c03281d30346170c0da80af0d263452055c0090026149c00281651216058416f82fb0626017439180ab12f902a627c84150a3e0dbc8d983af0d361a4c14081f108d5017663f808f01be438434c864d064e40c42ff83cf0522113429982750786063425a80a90fb9004e002852722a201740048527121600140b282df0e260454128830904e20dec790819d01363acc0f08013244502ae1388f2120160784340835880bb001429381650626149c016825100ba0014004890b022a02ac83080ca80bb0c4c004805d0a4e00b405a8127000a418412880cb85f60b7c9208565099902d60028f1280bb002408a85450012149c002811502c242cc39182fb05be017414b85330b66046c0cf823f21f63a240278065096e4b84242405d8a4e1c8c00486970d22017473d823f03420a9a02ec5270e461a4434b80050012058401682fb21b602d4065805c816b08c40cf837e80bb08ec02e82cb054e07342d38289090a499425b80b5003d032e07580050c3e032c2f383fb1af225a2065c9711af2) (ReplayFast.packedGroup 6 0x31e13e80c70ac219cc089811f0211054602d80011002055c0a58445204a0e240d480b90b5e016c80d807d08f2022a0a5d025071216bc0128043000220042d790250712055c02d814d02a2052a0abc4f1006100f6104803c8297112c92c814a82a310548d4414ba07211020a1c2e904fa050a099c6530cb23dd200dc5af00b6006a021c1330085051e2cf927e823f197432b8eff022e3e92089c7ab023e044c776407b80f60e9c002414187fe0012099c111022e044c70c412f89ea00c2092c3430009002600481448237181405f80d323f104662578030819f178c05f400b82b2055c005402d82b6055c01640798cda0f52033c3a500ce0012026c079000900c6005802d02ae051c0a08183019e05140268119006205f43b3812e806300b40678145009a00c408c404d805a055c0a3814103060ba40938f210e2e1c4c35d86350ec21a040bb804d0c3e040407c817d02c2063c179815102663fe4124814a819f00b40ab81471f62046406787130099033e0168157028e3ec408c816102a21b9c24d814103060be413882e9024e1bb4273811b0f7a201406780d122ea488c916905b062e04947fc8132824b3f4c1de8d368237139c370841101de14440928fbf0f8a1e5442d846307d2046a0b0c141030600b409382e91e42075c1388c7f01be10b468a822d01063b6402686870e2e06140bc816102660b6c0fa416182ee01340a0802d0bde05b44da8132829301f43f3403182ae00c40a3413b85d20eea09ac4f909de0b743ae8fc3063a04d482784d10b51001600289ee826303fc7a3854d06ce47fa07dc68d1bf50016002815b139225944ee800501f6251c38c81310ede2832098c0050e3e282a07dc9ef02ba001206ec4a113e9030e19d9333067102a6199818a80630ca408d402d82c2059c0a0802d0e2e02a416f802d0262030c0c1827101f605bc38e8031009a3d740a88625003d030e0be811903ee205c16f813101861be41388182818700b438e804c815302a408c80d105be00b417e812902621c7402681491d7e352c06e875b0d0e204c0c18271051a09f40fb817d03c203ec00f40a98e2e00b60168713028202a406880c3026200b40a0804d0152034406b815102c60c4c16f852305fa1d54099834902e604bc0c4813b174a062c0d3818283171c2494e81f0827704a484b8fad0bb6422c139813a82c705dc0b1818b0305058e0be82dd0266076412487970bde20343c081f302f2030e8bc8182815301340a08131005a05dc0618d4b0bde1a1c0998163030500b60988183015205440a0811903da05dc094827105be00b443a88170efe06bc37c804c835f0b7c13886e521c21a640fd828d03ae07f409982d9049213fa016c62505be09c40be80fb005a00c400f40a9830604640f68177026213a406b81af102e21d40be81410eaa04cc39192f50f8602a20d7c13101ae1efc7e18ed5009a0504054c6e5026213a421182fd025207ec05486871fb605147a38387248208bc8dd40a984e20b9437282fd025210241468ee320fa038c1f684330b5a06bc0f186bf0872153c0ce87f7015106be0948f47035e20520fbcd85023507b6289811a83cf01fc16b41af845e0a620d5c2572041019e0d58067035e38f20f1c5412695077e11d84c3047d072e7b7864f1ee105961df91cb244e05920dfc09d14f906f64a289f51eba27f20dbc5bb0d9106d60da8ef5022638f20dac117023e387a0d9c4ab0a860a6c7d441a38c1e0d92014c2dd0346145c37184ed0bda0b741d58028835b184c0d641af83560dac72241ad866243ca0d5c06707020da471f4067870a0e0c03341a7860a0bba0d1c51713350686168873083373b9c346880b0f82032a0bbc9fb02ee066c4b84193882a1074072417793f60684521817702ba254c38f8192834327ec38c81768337056c0bb41938dfe29040bb8725032628b407a8fb10289064e16e8ee702123f0c36f89e8831b08148ad801e824711dc3f684da816b1abc05a87c71fd500a609185ed0051047606984da8087010c08f811d1c2d05be1678001051505b60bb804d0bda05ca0a5c8050f0605ba0a4c04d02a237fc09840c3809a0714098402985ba15540e28d71100a00a47df816d0292030c0a5413f8cba195c32f8fae80770c0435e803a8213042456a813f02b62f5a084cbd7027e042438c8bf2800b00145034183800a279a0bec005137905de0028a3a82e7001450a4165800a10320a8c0051455051e002896e828300144e9413f800a2fba099c005134904c60028950825f00144c5411b800a288208cc005147d042608c8a8102360424002871f17dd046e5f48bed0d5e2c943838b9f22762f3a08cc00517de05745eb4109800a2fc45f780f51eba2faa07ac2f70a2e0c3440b87650e76052435481b281b70b744a040b199160d3c1ce4019a306006412980db01ea06c408480b1040a0aec32d41098032460c12980db01ea0bb4170815e81b7094c00c8301057e076c8c180db02e61ea4170849901a614dc13c882b036220d4393815f035e147420f852f09b5036e30391e68033094c0d880750212049c17680db02320a7400c40db8212046c18082ed03b6049c3d48253230606c40f880db1eda061c14e85710e8d046e084872502ba1c8a08cc5e50c0e000c00c4109a18606c207ac1db23b23f92074c4910d9e15aa069c6e90dd6)))) (q (q (ReplayFast.packedGroup 6 0x76c215802f05da1ea411891830362094c173805101aa180417888070a6200d402480550b3a013206ac031016606c48c187110e361b9409381491fee0aaa028c03105da0144849826d100e004406a423b8a6200c20a0c14102b501361d1804c83e3049c0ed830105da1ea40c182310032460c203879903e21c9211bc2cf054908d6018853100cd08ce3e78030829300c428c84ab029108c60c18b1e845f173c0ff85c6832f065c718814f1ec508b60e7901700cd08ae03e8075202108a620e83de844f0574141815a828305040bb421f93fe20dc4b14173a22605ca0dbc1590286008c719405383ce19b402981b6843b173c0ff8ffa83f307e40ac812f18f507e60fc8c76842700a40be81768053056c1fa802d12d20bdc014415b806227c40ad87191435056e1098a1913be272c4f881831292056c3b78966842727c4108c71f0061056e018815b13e105ee771806882bb2664018821304222684018815d02f50846018821f028a0844018821d0062057407a893c843f26640188719043d089631d81ff0b9d087e4d5821f1f62256a10fc02d1331087638c89aa84271c7c4d4421182b6256a105c1251f1d08263ab8ca7067d079e89c81ff1e55004e0f38012840f13cc8e4420585723c020ffc5c102ee170c0b68141141e170c0b689f30b8605b42b88575006245dc1d883d50ae605744e68263012907ee09981fa83fb0cec22181e98a7a07a4006902e81e701ec07983d483f73b2c0878ef883f304cc6eb40f3a022176407941f78a6201ea0face47029e3e420f9d18b1e721c320f3c1e709b507b60b181591f05066e5c3819b171107a629f83350769079673a83c11f3907661e88e4683af1c2c0af406d82ea01b20e5c415021506ce2209250819b033474441a9879e06a20d7c7eb057206aa0d4c66d00f5069e0d3812f02863a820d3ce9f02963a8a0d1c1e90e89052627884151f52052426d41a18b424b420cbc14302b238ba078c70901e1063e28c9050831b04dc771418b8a260df20c4c0310e3e29120c1c15d006105f6390803082f73d7449e41798046391a0b9c54b0345017602e8ee682df0b7416d893c80c31a3404489fc804f13c4013400580c200120b6c3f90009059e1f8800482cb12a4002416386f200120b0c377000905661c1800482a3125c002414f86da00120a5c36b0009050e1b48004827f0d840024133870a0012097c3810009047e2da800482170b4c0d041098606063206ac5190365031e1bb8164815f04bc12540a9858205ba044c711006101fe277831c80b7145c0444043a43e00f6972807a80470dd4002401ba21e10544084013858a136a003c5af0b0606a4400802300024094009810900b6031c01890cb00360e24003901701520cfc02185d9006a406c1da854b0d6a01fc349927d007a0642021c04309b502a6865901b004a00d41d78215003e07940858052804b152c35a867b24fa0ec441d4013800e16bc01286430b5e009401880070025009601280310036160c86580011002001c80b80c70b5e016c1d785d70bbe4a541eb901b083a3d1c0a7870b217e07ec0af40258062006c2c190cb1002001c2d7805b067e009494a8043882a406a012c64300271c543244007818e000440090250712160c0098025067e001c00884170062432c00d866302f61c4494b40079002008c0638007033a010c0f08e7b13b5010e018801b0b06432c0008801018e004c012833f00b6007c20c927509b500962d7805b079e0f141e580d50062054400f40138062004c3258583035220040119025021216bc02d90cb0036009419f901b082a4a5431f80a9023d009640081a90046031c08482370462016c0128001178642cc1bf90be804b16bc02d901b0036160c8658001100240941c480130c9606a401180c7021208dc1188025015e42fc13e813309b611d40214133875e0ec431f873d0e32057a057c0af029e1cf410a83c7032e057a08fc9cd07ea272a070c03113ae276407a89408027160c0d488010046031c08482370462004c070803102ee432c00d872102aa057c0a1819105da084a070c0130002160c0d4880100464094084823704620e242d7802500b6010c13e8191040e1d7c3f880e0802700040d488010046001c0ce81090f66047c00983cd08ea1ee2009c801204a0cbc2c181a90046001c0638109046e08c402d9217006205dc00f871b00260d748b6827b050e1a8208fc583035220040118007018e0674084823704620cfc018817700260d7494e87211799031e40080230352052c11c80c7021319cc0bb813f0266072a063c5af2352031c90683cb029608bc11a8001100240941c485830b5e009408f8159099204240b0819104121a720b0c27304fa49920acc3cb078a000426d841b0c0642fc13e804282a3406c00d82148297031c9068001100216bc2c190170296044c0a883c502b211e405d85210866136c105819082b316bc8d441518b064094063920d0296044c1c485af2352405c2d7805b22aa018e0318d6d07ae120c1d788548297405c2d7814b01f246a20a5c801018e483400085af00b6007c03a8113239246a408fc47508f6085a089c4f30061031e0008157029610dc06380c50211031e0a5843702ae000440090250712160c2d78025004606a40a88239046a08bc13e8191018e0426400805b003e01f4018801b09b5) (q (ReplayFast.packedGroup 6 0x140e281ce80c7060c13180df026e0cb45e9405f80be10540318027826e009a031c05f02c2059402f824503b207fc09f825c80bf064c0938149082a165c0b0801d0306017c03c8335079a018c090407983aa01ec09b807880bf0914059401b83260524093805f022e092c20a82450b2e06d400d80b3835218341e280f28037064c02f811701ce049c00e81b50496052420a8597075e060c0ec80b303fe40fc00d862d13b502ce0c984150496049c0ec80b3066a0f340318c7f032106d602f81170496059402f81170496039c0a48415048a07640ff825d027e04dc9298448827f064c1258c7f0a6a006a073c24b03b208d409f81ff0cda039c0c9824b082a00740c18127079a018c4ed411780be002c0a2812502a208ec08b82350cce3e4c0d18e9f0ffa06d20e2c15b03b209840ae85f513f901ce0398042822f08ec0a2815103064b9439981fb01be271a088c25b03b1041e72d81171cb903062e281d8811f05140608211030603bc526811115c22b3c0e28d4b0bca1a1c5568313080a05f404740c186261b0c0838eef02fa05dc32f86570cba3bf47819033018107660be897e83a71ccc1ab80c2836f0f9475740418082057209dc149027506c60b5918b06ae39241f28e1282e307dc0968170835702944b141a192ae011e0238938814b02944d8419b80ca007a074c32902d5036628880ef01ae13a407482b103421b3c06c4063822647241eb883b00c61af493e412b9eba25aa06ac12b02ea181c2fe80d4824708fc13381de818b066c5c540a9882a09141188015018a03e485680330152048a001c0030235068e1f2816a834310c406541999dea3bc47768edf1dd239fc0d18dde831f08ec0114125828a04940b5418d84364a0a0c0c0311f8100d60898035075e0452008c57b002104fe1cf813e82f3058c0b5c17d13e5059e0a49036813306ac120928b057a02641284161849605820b2c07b02ce019a0acc1651c99055620a80a70165053e03d81d300cd050e0328066818f3ab472c8e99018e07ac74e90bf1d1d04ce10b833e80ff055c03f408782b6021c4cc412f82b205ac09784591c45043e087815902863832087ce73029e383a076c11307ad039e09f923300cd030e0fb81548167092c03d4037875e0ec401a8353003d00ae138875324ae3aca010c5d90c390036006802b02b20082015c00d1c82050c010c23b03e9005e4ba8973042624e2006c00d04760c940f68178801b001401580370266003406190251eb6039c07691b90f4a3bec06080170eee4114059824d08ce092c08783cd23023b4473c8f45248600842ad8180816703b48dc8efb016610f40878ed081db05647ce40c3801a4094002802b006e04cc07385a125ca0a54961824b031e0f1c3b681591eaa3a947d284871ced003601581331f0e48f4779800d021e3b12006c02b1f0e40fc972800502660f540f6824b0319001601580370266039c81280731f0e3d442d092e5207e48f414a800d1d3607b40d083b50bba0012039c557049a066406140379bd236cc2ba8264800b3e2411085951de600dc002810f01da3b1403991631ce1068607381b11d6d04ce0158e391c9e15d419d85a10aea320407392e5204a0a547168e15067a063c1e38e110eda01cc45e8e52805704cc71c802b025e391a015c1a104960ce40d0824b230238a42b1846f1c4a11b40608467049a320407383cd1c2240940158e2d20ca005a0d0c0b3087639543d2832a833307f419c40b381660d520cac16504763e5a0b5c12f02b239420a0c223268e088c10182aa81db05040768194828305ac39b877b0331013e02781b70cda0502037c1cd164d013e812823b0342050433781d9009e1b7403741d982ce01ea0dbc23b2332008a0a5c23b02b60cb40ec81e503ce052c0db41e79ce6052c73a41d98eae08ec0ec81f5029e0f0473941b787823e420b3d2330672155c00e8415049a055c0fc84db03d20cea0b1c16702b5058612685588047008c0b0403f827e01e4918819303ce19c43368163028a00fc005806f238a01a43cf81c7009608140aa403fa13e08fc0a8803f1d2626da0b1c13f049a172c8438480827f06dc0b18e35027e38f20b4c16d1309058e0a781631ef104367b18f531e5e3b247c98f9702d2191c08640f1849a134493e85dd01e21202011c12f0286008c7bd422f905a29120c8c26b032209840e9416d82da05da096c113025a3f8a10ec15b02ee0fd44f940a7849a08bc10e80a683ab105413141d383a6001c0ea426b83a2075412d9016845708ac097814b1f2508ae7cf81431f3105860b08f7902963e020b0c13f02c23e3a018c22b006108a61148030840f081c01840f381e600c2134d3210061009e013803084c74744018418f831e00c212fd1770061030e061803084bb154c01841ad835a00c207ac0f50061096630b803084af0b1c01842558a8600c2129c505006109469778030849f4044018424d8a3200c2125c4ab006109262588030848b1c6c01842318e2a00c210dc51b006107de28e803083e31c6401841db8a5e00c20d8c52d0061064e2958030829313dc01840fd806220ec11440d5843603f2059c53d0679021e043894480ab1bac37290ae805f00bc1184051806214648138054805f00bc0ce805080ab064c241402f805e01460c18bcc809b07dc018402f806207c40598301024e) (ReplayFast.packedGroup 6 0x64c2ec84d70016076c01080ab00b500be0ec8013047e0014060823b004e19cc017807b03720e740cf8063001605f462981db048a000c019916f027a01e404c82c305920a2c23c804a8067064c00281d9018208ec017807b0166018c005824504620a8c0d7819b02764abc20e86c100a2059a017c19300c605f462981db0af6034c067802109b6105419f4021848a07641e48021010200ba009c16b00660014060823b00260434029861f0ce6009c00581db048a00d403c803d0006444401c403d802600d403c8005018208ec029861f0ce6009c00582450792095c3508038806b00cc00280c10476004c08680b100a6187c33980270016076c0be916f006a000c01f83b10276482a01ac027000a0304029861f0ce600cc01a8005018208ec03280268073017c7544035848a4abc8888579040100ce00280c10476004c03d839d00a600f423e81b68027064c029861f000a0304339857b004e002c01a8039002605f462981db048a192c01980cf0086136c20a841b1e2249440ba82572156031c0ae40438af60f2493a802103ba02b2019c19300a6187c00280c10ce615ec013800b006a00e4009817d18a608ec122834d008613448bd83c90266095c019404383260014060823b0a92014c30f86730af6009c0058035007205f4629824503663aa201cc00501a601141a68cd8806b05f411880390c5626c2009c193000a0304029861f0ce615ec013800b02fa314c11d81db22de04e4009804300d20cfc1e2811b069a049401a84850d52068c0be8231043d01a60c9857b02fa314c0ed8245000a0cbc20a858c8087064c00280c10ce615ec0ed8121041a072c19f4013804e01a4009804280d308ec00280c104860196754800b00bd014e013800b00a5017e0be81aa80b708ec11881030ba249f201fc193000a07640be8c530476076c060823100060ebc3248673017e00947ec403583260014060823b073a0764032817d18a6076c01f833100b603e441d90ef004a1c2c10380350cc6217a02dc193000a0764005823b018203341cc81cc807f0014060823b073a0764026825521de373a009c19303b6009c00281d900ca000402f84d1030a00f4176817d18a608ec1c6917b053600fc906801301520a8201fc193004e05f462980930b92085c01f403d832600140ec8065004e08ec0ed824500b600040c2818700be134493e90e91b62134411d801900d2024c01e40698326076c00280c100d2005405592750bba19ca034c2ed0fe20394128405f83260854142405b83260bb400281d900ca08ec0ed80df00e2005420e822902160d34107927501a9014e0be823112c627fc05286f0809b08c419f915f0411012e350808a8093001437481470b6d010e11d80050182053c0ec403f8476001406082310ce603b42d2917a806f09140be89fc805709140be92ed02de2a4a013c17d02be3d1c007c17d13b5003618180c2800b05f400240098012023a002c00502be076400789db060604c44e3802b04e2371c034823513b608ec00684d1001e0764002815f18a6007409889c704e2371c181802b0c4a19b40b58163004e0ec401f80f6801b003c002815f02620c0c0e98193001e055c6298597082e00140af8303001a01a4024804b0185003601b81d9046a017c02d866d0cce014c006806d012a05740cb81ef021d00fe0c983cd012d00de1898037000a057a01bc16b047619ac3388037046a08ac8e283e5034d00de338866b047608c401b814502d6487c3998f3906ae074c181812f00123eac1f28eaa806f064c0b5800b0626314c088803f02ae092c20a81610b2e08c401b84d7026204fc05084830d52091418989ff128a27f46ce807f102d00fe189800f801e27d201bc24b0ce20592001c19304be1794001400f801e052c026823b007e05e2007c14b001e08ec021400f82f2064c0a5804d00be00142118113207e48f40078ee302b20f542e5825f20ae136401b824502fa08ec24180252026045c5e641598cda01320a5c04d08464b0a026c005084601340bd814b23021f6c84391c502fa057c061830305262f320a5c04d246e063a026c235204a0764211804d23020742002c2450009052612281728067055c01941478232182a09fc41502e10456089811481fb005407e4131849604c209bc119028d049608c90ba82430304662406b80d6076208bcac903b1043608c928080470e7401140e98ba60762073c2490cfd037e027878c819336540ec40b3a4ee076203cc24b03a901ce125826880c715f40ec405f8b82076202dc5bb03b1013e13081d8807b18341ea401982ae111a002c019000a060c00dc23113fd00660c1800b12c500160028183007a006407489b0803307644ed801b0032057201ec005030603a44d8840702ba006e0ec89fd13ea276c16d8ee700b62012002c23b0036060c005805f028a04940a880051c7a421c77a80ef12c50016002801b00be05140a8803d037606c201ec043004f00fc011400580be05140a881250462006c0ec804f000a009c01e80230296199c33881c7038204dc7bc844d245e043201ec01d024e01ca013c125007a38f2002c00500be05140a88231003610d4092833b0a7a078c2ba802701923e3c0ca86cb1f29009e72581590d963912002c05f009e05140a88063004e412c192804f028a0544122818303b2052c3a981bb2466))) (q (ReplayFast.packedGroup 6 0x258c00289ff13e60ca44d8897f0ece271a007c0010326000c003800513fe05dc09480ff1e8e027c4f986210e4a1b94007825920a201cc35483a9068200ba007c0010006001c00480050232002c392817713fe27cc310894501fe0c0c09489f501ba035c4e3800f017a20540718ecc801f0bac13886e500763f4c8458149015d00260008003000e05b44f940058002000c00389f302da000c0038005001e057c0028003000e003c00486bb002a004c00d86350dce049c00883b10276271a008c1930226093c07684db0836004200dc19300021aec00a81190226022431a86e722f6057c10a824f01da0a1486e4015823204046c040138006001c002800f002603e40eb40138002064c0018007000a0464089800f0c6a1b9c078821503ad002608c86bb001246bc6c08f6c801f1cb44e340098232022431a80bb0472099c19881ad030203ca002c001047605140018007060a05dc4f9800f00260cbc0028c8b0f36008c2d3818c800b00040a28003000e08ec0bb830513e6004c007808913fa00144a2800b12c603bc24d80e7065e002400a8233033604140c081c1038e07248598198802b0c148cf80591d66271a009c0010326047c112815103e6082a002c001000a05b2007c1930002000c00389f5011227f40308009028a03ec4e3894504e20ba400780d11a62488c04d84a2801f000c00380fb128a002c4b184e700ba0ac42b54009800625fc003c1f1000208ec0048145000e1abc0bb802d03063ec449c821112e63d744b58135102e3fac4b440098476084400380090622060c016800f002a006c07a8012803724ec3b38046802b000420a8313030608440168973127225640028161014e213411a400f805a003c4b9812b1271003e01680070dbe003c009c98f0ece08ba007c2710df224ec3b381a08013060c016895f13ae25040708f5d139d001e0c480010326060c4ab800f00120be47ae801d146227641258161082a0b7c1388155014e04b474b82351076001c759400f80020be40a2802d030625d44ab80d91462084452289d905be09c437c876510b6486c4c8809f1386026c0428313033a048a001c00313b607c44f640098422060c522895725660016124817e8007276c016800301d60012001c00103061bfc0168009062608440018073001e05844268168801f00b40c186ff00120844001800f065e420c09b914e801f000437f8009001e05dc12c89e11fd6205c3ae894313c61a3c4f5400f8d5209640014005800205dc4b0846913c1000e4f189431eba27aa000c24502fa27f4009817d0006000407489c68003004c0278005000604840078219047605f406081d9002a06140008321045a1e9c0374001802a000c000817d000a004c30680c90122013c0ec8345030a057c0908a87055a371c8f88108802b05f453e8003047609140be800502fe20cc04e8d4a800705f44e38001028a003c0018df7102e0054009804f02fa07640c28edd128900560be823113fe004c176800b009e003c000814502fa07646fb8fb1102e2b945688fc309d6061400a85e5041e03240ee9163072a2b6200ac013009e001406081d90dde1a1c0464013801e00040a2823b048a05f4002823100262e345c58df71f62205c55e875d001600ac49e80c5053e05fc0434013801e00040a2823b048a05f4002823113fe27f417a80570646002c0ad894502fe06f2007c001028a05f4629823b048a001411889b113fe27f402b89c700160c1c4a281bd00d605fc0ae834902b500060be8001022226c4007800b02d60004088804f048e05f4118815d0356062c4ff400f82fa08c4009800f13fd004e000811102fa26c2007c001009e05740b58d85102e3f0c01b8001048a05f43e5815b037a19bc0278005190e34741d8809480030004007400382fa006a000c0210026000c00f803300ea076401a81a5004a00540139043017600fc0058001083611cc01c803d02ea028c418403d82fa021a01cc003002600cc010801f00ea076401a81a5004a00fc0008473002a02ec00580e3208608ec2198039020d00060c98013000600cc00a80210176002c0719043003e01d40ec8035034a00940be8c530476076c26d82cf058200042ea828b0072021c08340218326004c001801f006601d40ec8035034a00940be8c5303b6001406084150042136c02482530b1201543394025832605f4629823b03b6009408a40358026000c05d8013000600cc03a801f02fa314c0ed814d006a134c20a841b007a00fc23c82aa807f08ec00280c1073a0134033403d800a030410381150cc6113a01cc17d037d00d60c980130006054c0a6801f02fa314c0ed823709b500ce01380b8803f009c03e80b88007004c013800300fa007c0ec80f904ee196a017c51307de1c02001c19303b206741808013004e08ec0ed8005005e005407e8215069a0b4c00080b7047a4ab40058663000601248618040805f064c0ec819d0602009c0be8c530476076c00280c1003e078411e86630c6e00bc1ce80330002136c23c847524d900ce00280c1039a0762017c01300ea081c00280c103b2008490681cc8043064c0be8c5303b6001419984150239004e0078013004218cc11881d90726078441d8140804f08ec00280c103b20d3c0a140218026009c0be80050182076433980b3047e067c01783c9004242cc09d8bcc8043) (q (ReplayFast.packedGroup 3 0x29142f681830626255c6b8808300ee27640e18990801307c4003c001000b0874001c23b0006001c4f980010006001c008800b128a001439289ff001e051435781771fd6205c3ae87bf001227d42a880cb0db22662004c001001e05140028003000e05dc4ff86af1fd6206439f80110936143c310801301d6003404f801508c20d041818009065e00c44bf82330046066c0e087f8802b12ec22d802e802700040028003000e05dc4ff800f028a1abc7f588190e7e126c00487250a1e02d423289f5138e103c1978699003100460008003000e00144ff817712c60cdc00781450006001c00284fb13fd003e0018007001e) (ReplayFast.packedGroup 2 0x20014000800302b600b40c1800702ee08441fa8a24800f000400180070dfe056c0bb86ed0bda00a427580170012036c2c58621129500260008177000e000c37f86ed002e00a44a186df0eba3f0c11387550341001e000800302b605dc00380090422)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37004 : (runProg 6 (evenMask 217) (s37004,get4 s37004 0) p37004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h64 h66 h72 h76 h80 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,(R (R Z4859 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u40 Z2044 40),(R (R Z5664 u27 27) u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2769,Z6684,Z2769,Z2769⟩⟩,⟨⟨Z244,(R Z4158 u103 103),Z244,Z244⟩,⟨Z1342,(R Z5123 u26 26),Z1342,Z1342⟩,⟨Z2237,Z6012,Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z7082,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,(R Z4535 u32 32),Z558,Z558⟩,⟨(R u93 Z1590 93),Z5309,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),Z6198,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3232 u64 64),Z7390,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R Z4789 u8 8) u20 20) u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u40 Z1835 40),(R (R Z5446 u27 27) u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2557 113),Z6442,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,Z7748,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1167,Z1167⟩,⟨Z2133,(R Z5724 u32 32),Z2133,Z2133⟩,⟨Z2795,Z6772,Z2795,Z2795⟩⟩,⟨⟨Z315,(R Z4258 u20 20),Z315,Z315⟩,⟨Z1405,(R Z5170 u103 103),Z1405,Z1405⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6056,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z2995 u124 124),Z7139,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4628 u103 103),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5342 u20 20) u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),Z6258,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3310 128),Z7510,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z969,(R (R Z4806 u8 8) u72 72),Z969,Z969⟩,⟨(R Z1867 u104 104),(R (R Z5521 u27 27) u32 32),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2604 113),Z6486,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z7820,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4008 u8 8) u32 32) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,(R (R Z4899 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2179,Z5816,Z2179,Z2179⟩,⟨Z2835,Z6851,Z2835,Z2835⟩⟩,⟨⟨Z406,(R Z4327 u32 32),Z406,Z406⟩,⟨(R u93 Z1488 93),Z5215,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6106,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7212,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z715,(R (R (R Z4755 u8 8) u26 26) u72 72),Z715,Z715⟩,⟨Z1765,(R Z5375 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6356,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7549,Z3337,Z3337⟩⟩,⟨⟨Z1025,(R (R Z4824 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u40 Z1940 40),Z5557,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2667,Z6576,Z2667,Z2667⟩,Z3710⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4042 u8 8) u72 72),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1240,(R Z5084 u20 20),Z1240,Z1240⟩,⟨Z2210,Z5968,Z2210,Z2210⟩,⟨Z2867,Z6946,Z2867,Z2867⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4416,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1528 93),(R Z5256 u27 27),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6148,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7314,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4772 u8 8) u27 27) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u40 Z1819 40),(R Z5402 u20 20),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z7645,Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z4841 u8 8) u27 27) u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1983 40),(R Z5619 u26 26),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2726 113),Z6640,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1139,(R (R Z4864 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u40 (R Z2053 u8 8) 40),(R Z5674 u27 27),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2774,Z6704,Z2774,Z2774⟩⟩,⟨⟨(R Z269 u8 8),Z4164,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1353,(R Z5129 u27 27),Z1353,Z1353⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨(R u60 Z2947 60),Z7088,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4560 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),(R Z5317 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2384 45),Z6214,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3242 128),Z7492,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z924,(R (R (R Z4793 u8 8) u20 20) u72 72),Z924,Z924⟩,⟨Z1846,(R Z5458 u32 32),Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6458,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3545,Z7759,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3983 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,(R (R Z4883 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2152,(R Z5753 u103 103),Z2152,Z2152⟩,⟨Z2805,Z6801,Z2805,Z2805⟩⟩,⟨⟨(R Z322 u8 8),(R Z4276 u20 20),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1409 u92 92),Z5192,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6068,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,Z7155,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4647 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1734,(R (R Z5353 u20 20) u27 27),Z1734,Z1734⟩,⟨(R (R Z2458 u16 16) u64 64),Z6270,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7527,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z979,(R (R Z4811 u8 8) u72 72),Z979,Z979⟩,⟨Z1871,(R Z5526 u27 27),Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6542,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3645,Z7825,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1205,Z5058,Z1205,Z1205⟩,⟨Z2184,Z5841,Z2184,Z2184⟩,⟨(R Z2839 u103 103),Z6865,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4338 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5227 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6115,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,Z7258,Z3051,Z3051⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4759 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1789,(R Z5380 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6368,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7555,Z3357,Z3357⟩⟩,⟨⟨Z1034,(R (R (R Z4828 u8 8) u26 26) u72 72),Z1034,Z1034⟩,⟨Z1960,Z5570,Z1960,Z1960⟩,⟨(R Z2676 u124 124),Z6584,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R (R Z4048 u8 8) u72 72),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R Z1251 u72 72),Z5093,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨Z2873,Z6953,Z2873,Z2873⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z4442 u26 26),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1532 93),Z5281,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6156,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7325,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1823 40),(R Z5414 u20 20),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2529 49),Z6414,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7669,Z3465,Z3465⟩⟩,⟨⟨Z1095,(R (R (R Z4845 u8 8) u27 27) u72 72),Z1095,Z1095⟩,⟨Z1990,(R (R Z5628 u26 26) u103 103),Z1990,Z1990⟩,⟨Z2742,Z6656,Z2742,Z2742⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,(R (R Z4869 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u45 Z2084 45),(R Z5692 u27 27),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,Z6726,Z2778,Z2778⟩⟩,⟨⟨Z283,Z4184,Z283,Z283⟩,⟨(R Z1357 u92 92),(R Z5139 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2246 12),Z6034,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2979,Z7093,Z2979,Z2979⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4588,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5328 u20 20) u27 27),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2395 45),Z6228,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3293 128),Z7498,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z934 u66 66),(R (R (R Z4798 u8 8) u20 20) u72 72),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1853,(R Z5484 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6470,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3559,Z7777,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3990 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R (R Z4888 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2161,(R Z5767 u103 103),Z2161,Z2161⟩,⟨Z2815,Z6822,Z2815,Z2815⟩⟩,⟨⟨Z340,(R Z4288 u20 20),Z340,Z340⟩,⟨(R u29 Z1468 29),(R Z5199 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2279,Z6080,Z2279,Z2279⟩,⟨Z3037,Z7165,Z3037,Z3037⟩⟩,⟨⟨(R Z693 u16 16),Z4707,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1750,(R (R Z5361 u20 20) u27 27),Z1750,Z1750⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6278,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3319,Z7533,Z3319,Z3319⟩⟩,⟨⟨Z985,(R (R (R Z4815 u8 8) u32 32) u72 72),Z985,Z985⟩,⟨(R u109 Z1906 109),(R Z5533 u32 32),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6550,Z2626,Z2626⟩,⟨Z3684,Z7835,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z5069,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2188,Z5942,Z2188,Z2188⟩,⟨Z2844,Z6872,Z2844,Z2844⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R u93 Z1496 93),(R (R Z5236 u26 26) u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6124,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3060 60),Z7278,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4763 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1801,(R Z5384 u20 20),Z1801,Z1801⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,Z7592,Z3382,Z3382⟩⟩,⟨⟨(R Z1039 u92 92),(R (R (R Z4832 u8 8) u26 26) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1971 u104 104),(R (R Z5596 u26 26) u27 27),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2680 u124 124),Z6592,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,Z5992,Z2225,Z2225⟩,⟨(R u128 Z2884 128),Z6996,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z525,(R Z4476 u27 27),Z525,Z525⟩,⟨(R u93 Z1536 93),(R Z5290 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6164,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3180 u64 64),Z7355,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4780 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z5422,Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6426,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩,⟨⟨Z1114,(R (R (R Z4850 u8 8) u32 32) u72 72),Z1114,Z1114⟩,⟨(R u40 Z2031 40),(R Z5648 u26 26),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2750,Z6664,Z2750,Z2750⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z4874 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R Z5717 u32 32) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2782,Z6757,Z2782,Z2782⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z4194,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1401,Z5161,Z1401,Z1401⟩,⟨(R u12 Z2251 12),Z6048,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2991,Z7115,Z2991,Z2991⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4604,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5336 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),Z6246,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3300 128),Z7505,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4802 u8 8) u32 32) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6478,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z3998 u8 8) u26 26) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z4893 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2175,Z5801,Z2175,Z2175⟩,⟨Z2822,Z6843,Z2822,Z2822⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4306 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5206 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,Z7205,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4751 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1760 u66 66),(R (R Z5366 u20 20) u32 32),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u49 Z2495 49),Z6288,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3327,Z7537,Z3327,Z3327⟩⟩,⟨⟨Z1018,(R (R Z4819 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u40 Z1925 40),Z5547,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2660,Z6558,Z2660,Z2660⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4032 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1232,(R (R Z5076 u20 20) u27 27),Z1232,Z1232⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨(R u40 Z2852 40),Z6898,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨(R u29 Z1508 29),(R (R Z5247 u27 27) u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6136,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7308,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1814 u103 103),(R Z5389 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z6388,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7615,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4837 u8 8) u26 26) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R (R Z5606 u26 26) u32 32),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4138 u26 26),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5114,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,Z6004,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R Z4512 u27 27),Z554,Z554⟩,⟨(R u93 Z1580 93),Z5296,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6186,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3196 128),Z7377,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z883,(R (R (R Z4785 u8 8) u20 20) u72 72),Z883,Z883⟩,⟨(R u40 Z1831 40),(R Z5434 u26 26),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2553 113),Z6434,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,Z7734,Z3501,Z3501⟩⟩,⟨⟨Z1124,(R (R (R Z4854 u8 8) u32 32) u72 72),Z1124,Z1124⟩,⟨(R u40 Z2036 40),(R (R Z5654 u27 27) u32 32),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2757,Z6676,Z2757,Z2757⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1134,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1134,Z1134⟩,⟨(R u40 Z2047 40),(R Z5666 u27 27),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2770,Z6692,Z2770,Z2770⟩⟩,⟨⟨Z247,(R Z4159 u103 103),Z247,Z247⟩,⟨Z1343,(R Z5125 u26 26),Z1343,Z1343⟩,⟨Z2238,Z6014,Z2238,Z2238⟩,⟨(R u113 Z2939 113),Z7083,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4551 u32 32),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),Z5312,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2365 109),Z6200,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3234 u64 64),Z7393,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z908 u26 26),(R (R (R Z4790 u8 8) u20 20) u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u40 Z1836 40),(R Z5455 u32 32),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3536,Z7749,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3979 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1170,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1170,Z1170⟩,⟨Z2136,(R (R Z5725 u32 32) u103 103),Z2136,Z2136⟩,⟨Z2796,Z6773,Z2796,Z2796⟩⟩,⟨⟨Z318,(R Z4260 u20 20),Z318,Z318⟩,⟨Z1406,(R Z5171 u103 103),Z1406,Z1406⟩,⟨(R u60 Z2259 60),Z6062,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2996 u124 124),Z7152,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4632 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5343 u20 20) u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),Z6260,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7522,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z970,(R (R Z4807 u8 8) u72 72),Z970,Z970⟩,⟨Z1868,(R Z5522 u27 27),Z1868,Z1868⟩,⟨(R u113 Z2605 113),Z6488,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,Z7821,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4011 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R (R Z4900 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2180,(R Z5819 u103 103),Z2180,Z2180⟩,⟨(R Z2836 u103 103),Z6852,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4332,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z5220,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6108,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),Z7231,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z722,(R (R (R Z4756 u8 8) u27 27) u72 72),Z722,Z722⟩,⟨Z1770,(R Z5376 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩,⟨⟨Z1027,(R (R Z4825 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1943,(R Z5560 u103 103),Z1943,Z1943⟩,⟨Z2670,Z6578,Z2670,Z2670⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4043 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1242,(R Z5087 u20 20),Z1242,Z1242⟩,⟨Z2211,Z5974,Z2211,Z2211⟩,⟨(R u128 Z2868 128),Z6949,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4420,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1529 93),(R Z5257 u27 27),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6150,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7317,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R Z4773 u8 8) u32 32) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1820,(R Z5403 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6404,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z7653,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4842 u8 8) u27 27) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1984 40),(R Z5621 u26 26),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2731,Z6644,Z2731,Z2731⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,(R (R Z4866 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z5679 u27 27),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2775,Z6721,Z2775,Z2775⟩⟩,⟨⟨(R Z270 u8 8),Z4167,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1354 u92 92),(R (R Z5130 u27 27) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u60 Z2957 60),Z7089,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4574,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),Z6216,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3244 128),Z7494,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z927,(R (R (R Z4794 u8 8) u20 20) u72 72),Z927,Z927⟩,⟨Z1847,(R Z5462 u32 32),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6460,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,Z7760,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3984 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z4884 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2156,Z5757,Z2156,Z2156⟩,⟨Z2807,Z6809,Z2807,Z2807⟩⟩,⟨⟨(R Z323 u8 8),(R Z4277 u20 20),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1410 u92 92),(R Z5193 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2269,Z6074,Z2269,Z2269⟩,⟨(R u60 Z3000 60),Z7156,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4648 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1735,(R (R Z5354 u20 20) u27 27),Z1735,Z1735⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6272,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7528,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨Z980,(R (R Z4812 u8 8) u72 72),Z980,Z980⟩,⟨(R u45 Z1873 45),(R Z5528 u27 27),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z6544,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,Z7828,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5060 u26 26),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2185,Z5848,Z2185,Z2185⟩,⟨Z2840,Z6866,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3054 60),Z7272,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1791,(R Z5381 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2513 113),Z6374,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z7559,Z3359,Z3359⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z4829 u8 8) u26 26) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1967,Z5571,Z1967,Z1967⟩,⟨Z2677,Z6586,Z2677,Z2677⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4122,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1252 u72 72),Z5095,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u128 Z2875 128),Z6973,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z512,(R Z4462 u26 26),Z512,Z512⟩,⟨(R u93 Z1533 93),Z5283,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6158,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7333,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4777 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1824 40),(R Z5417 u20 20),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2530 49),Z6416,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7670,Z3488,Z3488⟩⟩,⟨⟨Z1107,(R (R (R Z4847 u8 8) u27 27) u72 72),Z1107,Z1107⟩,⟨Z1993,(R Z5634 u26 26),Z1993,Z1993⟩,⟨Z2743,Z6658,Z2743,Z2743⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,(R (R Z4870 u8 8) u72 72),Z1145,Z1145⟩,⟨Z2107,(R Z5694 u27 27),Z2107,Z2107⟩,⟨Z2779,Z6741,Z2779,Z2779⟩⟩,⟨⟨Z293,Z4186,Z293,Z293⟩,⟨Z1358,(R Z5146 u32 32),Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z6036,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2982,Z7100,Z2982,Z2982⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4590 u103 103),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5330 u20 20),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u45 Z2396 45),Z6238,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3294 128),Z7499,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z936,(R (R Z4799 u8 8) u72 72),Z936,Z936⟩,⟨Z1854,Z5492,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6472,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,Z7778,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u72 72),Z88,Z88⟩,⟨Z1190,(R (R Z4889 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2166,Z5785,Z2166,Z2166⟩,⟨Z2817,Z6839,Z2817,Z2817⟩⟩,⟨⟨Z343,(R Z4296 u20 20),Z343,Z343⟩,⟨(R u29 Z1472 29),(R (R Z5200 u20 20) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6082,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3038,Z7174,Z3038,Z3038⟩⟩,⟨⟨(R Z694 u16 16),Z4716,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1752,(R (R Z5362 u20 20) u27 27),Z1752,Z1752⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩,⟨⟨Z986,(R (R Z4816 u8 8) u72 72),Z986,Z986⟩,⟨(R u109 Z1917 109),Z5542,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z6552,Z2628,Z2628⟩,⟨Z3689,Z7840,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4024 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1228,Z5071,Z1228,Z1228⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u40 Z2846 40),Z6874,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u12 Z460 12),Z4364,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1497 93),(R Z5238 u26 26),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7280,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4764 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1811,(R Z5385 u20 20),Z1811,Z1811⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,Z7598,Z3384,Z3384⟩⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z4833 u8 8) u26 26) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1972 u104 104),(R (R Z5599 u26 26) u32 32),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2681,Z6594,Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4132,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5103 u27 27),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z5994,Z2229,Z2229⟩,⟨(R Z2889 u104 104),Z7002,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z538 u27 27),(R Z4492 u27 27),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1567 29),(R Z5291 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6172,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z7357,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4782 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5424,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z7676,Z3496,Z3496⟩⟩,⟨⟨Z1117,(R (R (R (R Z4851 u8 8) u32 32) u72 72) u103 103),Z1117,Z1117⟩,⟨(R u40 Z2032 40),(R Z5649 u26 26),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2752,Z6666,Z2752,Z2752⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,(R (R Z4875 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R Z5718 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2783,Z6766,Z2783,Z2783⟩⟩,⟨⟨(R Z298 u66 66),Z4196,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1402,Z5163,Z1402,Z1402⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6050,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2992,Z7132,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z580 12),Z4608,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5338 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6248,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3304 128),Z7506,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4803 u8 8) u72 72),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1864,(R (R Z5509 u26 26) u27 27),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6480,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z7789,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4002 u8 8) u27 27) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R (R Z4894 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2176,Z5805,Z2176,Z2176⟩,⟨Z2828,Z6844,Z2828,Z2828⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4308 u20 20),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5210 u27 27),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3044,Z7206,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4752 u8 8) u20 20) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1761 u66 66),(R (R Z5371 u20 20) u32 32),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,Z7546,Z3328,Z3328⟩⟩,⟨⟨Z1019,(R (R Z4820 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1931,Z5550,Z1931,Z1931⟩,⟨Z2661,Z6560,Z2661,Z2661⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4034 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1234,(R Z5078 u20 20),Z1234,Z1234⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z2853,Z6901,Z2853,Z2853⟩⟩,⟨⟨Z492,Z4388,Z492,Z492⟩,⟨(R u29 Z1509 29),(R Z5249 u27 27),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6142,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7310,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4769 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1815,(R (R Z5391 u20 20) u103 103),Z1815,Z1815⟩,⟨Z2522,Z6390,Z2522,Z2522⟩,⟨Z3451,Z7618,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z4838 u8 8) u27 27) u32 32) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),(R Z5608 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2714 113),Z6634,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4144 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R Z5115 u26 26) u27 27),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u113 Z2927 113),Z7029,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R Z4516 u32 32),Z555,Z555⟩,⟨(R u93 Z1581 93),Z5297,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z6188,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3198 128),Z7383,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (R (R Z4786 u8 8) u20 20) u26 26) u72 72),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1832,(R Z5436 u26 26),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,Z7735,Z3505,Z3505⟩⟩,⟨⟨Z1127,(R (R (R Z4855 u8 8) u32 32) u72 72),Z1127,Z1127⟩,⟨(R u40 Z2038 40),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2763,Z6678,Z2763,Z2763⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,(R (R Z4862 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u40 Z2051 40),(R Z5668 u27 27),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2772,Z6694,Z2772,Z2772⟩⟩,⟨⟨Z255,(R Z4160 u103 103),Z255,Z255⟩,⟨Z1350,(R Z5126 u26 26),Z1350,Z1350⟩,⟨Z2239,Z6016,Z2239,Z2239⟩,⟨Z2942,Z7085,Z2942,Z2942⟩⟩,⟨⟨(R Z560 u76 76),Z4556,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5314 u20 20) u26 26),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,Z6208,Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z7489,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z920,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z920,Z920⟩,⟨(R u40 Z1837 40),(R (R Z5456 u32 32) u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2574,Z6454,Z2574,Z2574⟩,⟨Z3540,Z7751,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3980 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1172,Z1172⟩,⟨Z2150,(R Z5736 u32 32),Z2150,Z2150⟩,⟨Z2797,Z6774,Z2797,Z2797⟩⟩,⟨⟨Z320,(R (R Z4265 u20 20) u27 27),Z320,Z320⟩,⟨(R Z1407 u92 92),Z5176,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2260 12),Z6064,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2997,Z7153,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4636 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R (R Z5348 u20 20) u26 26),Z1712,Z1712⟩,⟨(R Z2433 u103 103),Z6266,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7524,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨Z971,(R (R Z4808 u8 8) u72 72),Z971,Z971⟩,⟨(R Z1869 u104 104),(R (R Z5524 u27 27) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2612 113),Z6534,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,Z7823,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4012 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,(R (R Z4903 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2182,(R Z5821 u103 103),Z2182,Z2182⟩,⟨(R Z2837 u103 103),Z6863,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5221,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6113,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),Z7252,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,(R (R (R Z4757 u8 8) u32 32) u72 72),Z724,Z724⟩,⟨Z1787,(R Z5377 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6364,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩,⟨⟨Z1028,(R (R (R (R Z4826 u8 8) u26 26) u27 27) u72 72),Z1028,Z1028⟩,⟨Z1956,(R Z5562 u103 103),Z1956,Z1956⟩,⟨Z2673,Z6580,Z2673,Z2673⟩,Z3716⟩⟩,⟨⟨⟨Z177,(R (R Z4044 u8 8) u72 72),Z177,Z177⟩,⟨Z1245,Z5088,Z1245,Z1245⟩,⟨Z2212,Z5976,Z2212,Z2212⟩,⟨Z2870,Z6950,Z2870,Z2870⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z4426 u26 26) u32 32),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1530 93),(R Z5259 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6152,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7318,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4774 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1821,(R Z5404 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z7655,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z4843 u8 8) u27 27) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1987 40),(R Z5623 u26 26),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2734,Z6648,Z2734,Z2734⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,(R (R Z4867 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u40 (R Z2056 u8 8) 40),(R (R Z5680 u27 27) u103 103),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨Z2776,Z6722,Z2776,Z2776⟩⟩,⟨⟨Z281,Z4175,Z281,Z281⟩,⟨(R Z1355 u92 92),(R Z5136 u27 27),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨(R u60 Z2958 60),Z7091,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z564,Z4576,Z564,Z564⟩,⟨(R u80 Z1640 80),(R Z5320 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2386 45),Z6220,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7495,Z3263,Z3263⟩⟩,⟨⟨(R Z932 u66 66),(R (R (R Z4795 u8 8) u20 20) u72 72),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1848,(R Z5463 u32 32),Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6466,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,Z7761,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,(R (R Z4885 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2158,(R Z5762 u103 103),Z2158,Z2158⟩,⟨Z2810,Z6813,Z2810,Z2810⟩⟩,⟨⟨(R Z324 u8 8),(R Z4280 u20 20),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1411 u92 92),(R (R Z5196 u20 20) u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2270,Z6076,Z2270,Z2270⟩,⟨(R u60 Z3004 60),Z7160,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4668,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,(R (R (R Z5355 u20 20) u27 27) u103 103),Z1736,Z1736⟩,⟨(R u80 Z2474 80),Z6274,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩,⟨⟨Z981,(R (R (R Z4813 u8 8) u26 26) u72 72),Z981,Z981⟩,⟨Z1894,(R Z5530 u27 27),Z1894,Z1894⟩,⟨(R u113 Z2616 113),Z6546,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5061 u27 27),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2186,Z5849,Z2186,Z2186⟩,⟨Z2841,Z6867,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4342,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),Z5233,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3055 60),Z7274,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4761 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,(R (R Z5382 u20 20) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z6376,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,Z7571,Z3373,Z3373⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (R (R Z4830 u8 8) u26 26) u72 72) u103 103),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1968,(R (R (R Z5587 u26 26) u27 27) u32 32),Z1968,Z1968⟩,⟨(R Z2678 u124 124),Z6588,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z4126 u20 20),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨(R Z1253 u72 72),Z5096,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2223,Z5984,Z2223,Z2223⟩,⟨(R u128 Z2877 128),Z6992,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4467 u26 26),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1534 93),Z5284,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6160,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,Z7336,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4778 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1825 40),(R Z5419 u27 27),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2531 49),Z6422,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7671,Z3489,Z3489⟩⟩,⟨⟨Z1108,(R (R (R Z4848 u8 8) u27 27) u72 72),Z1108,Z1108⟩,⟨Z1996,(R Z5639 u26 26),Z1996,Z1996⟩,⟨Z2748,Z6660,Z2748,Z2748⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z4871 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R Z5697 u27 27),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2780,Z6743,Z2780,Z2780⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z4187,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1359 u92 92),Z5158,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u12 Z2249 12),Z6038,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2989,Z7108,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z574 12),(R Z4592 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5331 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z6242,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3298 128),Z7502,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z4800 u8 8) u26 26) u72 72),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1858,Z5493,Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6474,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z7779,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3994 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1191,(R (R Z4890 u8 8) u72 72),Z1191,Z1191⟩,⟨Z2170,(R Z5792 u103 103),Z2170,Z2170⟩,⟨Z2818,Z6841,Z2818,Z2818⟩⟩,⟨⟨(R Z347 u72 72),(R Z4298 u20 20),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1475 29),(R Z5201 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6084,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3041,Z7181,Z3041,Z3041⟩⟩,⟨⟨(R Z695 u16 16),Z4730,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,(R (R Z5363 u20 20) u32 32),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6284,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3321,Z7535,Z3321,Z3321⟩⟩,⟨⟨Z988,(R (R Z4817 u8 8) u72 72),Z988,Z988⟩,⟨(R Z1920 u103 103),(R Z5543 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2645 60),Z6554,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3690,Z7844,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4030 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1229,Z5072,Z1229,Z1229⟩,⟨Z2197,Z5956,Z2197,Z2197⟩,⟨Z2847,Z6875,Z2847,Z2847⟩⟩,⟨⟨Z466,(R Z4376 u27 27),Z466,Z466⟩,⟨(R u93 Z1498 93),(R Z5243 u26 26),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z7285,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z776,(R (R Z4766 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1812 u103 103),(R Z5386 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z4834 u8 8) u26 26) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1973 u104 104),(R (R Z5601 u26 26) u32 32),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z7016,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R Z4508 u27 27),Z550,Z550⟩,⟨(R u29 Z1568 29),Z5292,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),Z6178,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),Z7363,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4783 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1829 40),Z5430,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z7678,Z3498,Z3498⟩⟩,⟨⟨Z1120,(R (R (R Z4852 u8 8) u32 32) u72 72),Z1120,Z1120⟩,⟨(R u40 Z2033 40),(R Z5652 u26 26),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2754,Z6668,Z2754,Z2754⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R Z5719 u32 32),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2785,Z6767,Z2785,Z2785⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z4246,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨Z1403,Z5164,Z1403,Z1403⟩,⟨(R u60 Z2254 60),Z6052,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2993 u124 124),Z7134,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4616,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5339 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2412 109),Z6254,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3305 128),Z7508,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z967,(R (R Z4804 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1865 u104 104),(R Z5512 u26 26),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2602 113),Z6482,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z7818,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4006 u8 8) u32 32) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,(R (R Z4896 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2177,Z5806,Z2177,Z2177⟩,⟨Z2831,Z6849,Z2831,Z2831⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4314,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),(R Z5211 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,Z7208,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4753 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1762 u66 66),(R Z5373 u20 20),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3331,Z7547,Z3331,Z3331⟩⟩,⟨⟨Z1021,(R (R Z4821 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u40 Z1936 40),(R Z5551 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2664,Z6564,Z2664,Z2664⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R (R Z4035 u8 8) u72 72),Z139,Z139⟩,⟨Z1236,(R Z5079 u20 20),Z1236,Z1236⟩,⟨Z2205,Z5964,Z2205,Z2205⟩,⟨(R u40 Z2856 40),Z6910,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z495,(R Z4392 u103 103),Z495,Z495⟩,⟨(R u29 Z1510 29),(R Z5251 u27 27),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6144,Z2329,Z2329⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7311,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4770 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1817 u103 103),(R (R Z5393 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7625,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4839 u8 8) u27 27) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1978 40),(R Z5610 u26 26),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2719 113),Z6636,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4147 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5116 u26 26) u32 32),Z1304,Z1304⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z7054,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R Z4519 u32 32),Z556,Z556⟩,⟨(R u93 Z1582 93),Z5301,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),Z6194,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3209,Z7386,Z3209,Z3209⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R (R (R Z4787 u8 8) u20 20) u27 27) u72 72),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1833,(R Z5439 u26 26),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,Z7736,Z3506,Z3506⟩⟩,⟨⟨Z1128,(R (R (R Z4857 u8 8) u32 32) u72 72),Z1128,Z1128⟩,⟨(R u40 Z2041 40),(R (R Z5661 u27 27) u32 32),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2764,Z6680,Z2764,Z2764⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1138,(R (R Z4863 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u40 (R Z2052 u8 8) 40),(R Z5671 u27 27),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨Z2773,Z6696,Z2773,Z2773⟩⟩,⟨⟨Z267,Z4163,Z267,Z267⟩,⟨Z1351,(R (R Z5127 u27 27) u32 32),Z1351,Z1351⟩,⟨Z2240,Z6018,Z2240,Z2240⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨(R Z561 u76 76),(R Z4558 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z5316 u20 20) u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6212,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z7491,Z3237,Z3237⟩⟩,⟨⟨Z922,(R (R (R Z4792 u8 8) u20 20) u72 72),Z922,Z922⟩,⟨Z1838,(R Z5457 u32 32),Z1838,Z1838⟩,⟨Z2575,Z6456,Z2575,Z2575⟩,⟨Z3542,Z7754,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3982 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1177,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1177,Z1177⟩,⟨Z2151,(R Z5742 u32 32),Z2151,Z2151⟩,⟨Z2802,Z6797,Z2802,Z2802⟩⟩,⟨⟨(R Z321 u8 8),(R Z4274 u20 20),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1408 u92 92),Z5188,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6066,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2998 u124 124),Z7154,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4644 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1733,(R (R (R Z5352 u20 20) u27 27) u32 32),Z1733,Z1733⟩,⟨Z2435,Z6268,Z2435,Z2435⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7525,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z972,(R (R Z4809 u8 8) u72 72),Z972,Z972⟩,⟨(R Z1870 u104 104),(R Z5525 u27 27),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,Z7824,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4014 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R Z5057 u20 20),Z1201,Z1201⟩,⟨Z2183,(R Z5824 u103 103),Z2183,Z2183⟩,⟨(R Z2838 u103 103),Z6864,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),(R Z5223 u27 27),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),Z7254,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4758 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1788,(R Z5378 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,Z7553,Z3353,Z3353⟩⟩,⟨⟨Z1031,(R (R (R (R Z4827 u8 8) u26 26) u32 32) u72 72),Z1031,Z1031⟩,⟨Z1957,Z5568,Z1957,Z1957⟩,⟨(R Z2675 u124 124),Z6582,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R (R Z4047 u8 8) u72 72),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R Z1250 u72 72),(R Z5089 u26 26),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u128 Z2871 128),Z6952,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4436 u26 26),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u93 Z1531 93),Z5278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7323,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4775 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1822,(R Z5411 u20 20),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6412,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,Z7667,Z3463,Z3463⟩⟩,⟨⟨Z1091,(R (R (R Z4844 u8 8) u27 27) u72 72),Z1091,Z1091⟩,⟨Z1989,(R Z5624 u26 26),Z1989,Z1989⟩,⟨Z2736,Z6654,Z2736,Z2736⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1143,Z1143⟩,⟨Z2083,(R Z5691 u27 27),Z2083,Z2083⟩,⟨Z2777,Z6724,Z2777,Z2777⟩⟩,⟨⟨Z282,Z4176,Z282,Z282⟩,⟨(R Z1356 u92 92),(R Z5137 u27 27),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 Z2245 60),Z6030,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2978,Z7092,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z567 12),Z4584,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5325 u20 20),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2394 45),Z6224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3292 128),Z7497,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z933 u66 66),(R (R (R Z4797 u8 8) u20 20) u72 72),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1852,(R Z5473 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6468,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3550,Z7776,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R (R Z4887 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2159,(R Z5764 u103 103),Z2159,Z2159⟩,⟨Z2812,Z6820,Z2812,Z2812⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4284 u20 20) u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1412,(R Z5198 u20 20),Z1412,Z1412⟩,⟨Z2273,Z6078,Z2273,Z2273⟩,⟨(R u60 Z3005 60),Z7161,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z671,Z4703,Z671,Z671⟩,⟨Z1749,(R (R Z5357 u20 20) u27 27),Z1749,Z1749⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6276,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3318,Z7532,Z3318,Z3318⟩⟩,⟨⟨Z983,(R (R (R Z4814 u8 8) u27 27) u72 72),Z983,Z983⟩,⟨(R u109 Z1905 109),(R Z5531 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6548,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3665,Z7833,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z5066,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R u40 Z2843 40),Z6869,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨(R u93 Z1495 93),(R (R Z5235 u26 26) u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6122,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7275,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4762 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1800,(R Z5383 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩,⟨⟨Z1038,(R (R (R Z4831 u8 8) u26 26) u72 72),Z1038,Z1038⟩,⟨Z1969,(R (R Z5594 u26 26) u27 27),Z1969,Z1969⟩,⟨(R Z2679 u124 124),Z6590,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z4128 u20 20),(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5100,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u128 Z2881 128),Z6994,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4474 u27 27),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),(R Z5288 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6162,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),Z7341,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4779 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z5421,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6424,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨Z1111,(R (R (R Z4849 u8 8) u32 32) u72 72),Z1111,Z1111⟩,⟨Z2003,(R Z5643 u26 26),Z2003,Z2003⟩,⟨Z2749,Z6662,Z2749,Z2749⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,(R (R Z4872 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u109 Z2115 109),(R Z5707 u27 27),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2781,Z6748,Z2781,Z2781⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z4188,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨(R u60 Z2250 60),Z6046,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2990,Z7111,Z2990,Z2990⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4596,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2398 45),Z6244,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3299 128),Z7503,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R (R Z4801 u8 8) u27 27) u72 72),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1859,Z5497,Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6476,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z7780,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3996 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R (R Z4892 u8 8) u72 72),Z1192,Z1192⟩,⟨Z2171,Z5798,Z2171,Z2171⟩,⟨Z2820,Z6842,Z2820,Z2820⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4300 u20 20),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),(R Z5204 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6086,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3042,Z7202,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z708 80),Z4732,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1759,(R (R Z5364 u20 20) u32 32),Z1759,Z1759⟩,⟨(R u49 Z2494 49),Z6286,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩,⟨⟨Z1016,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1016,Z1016⟩,⟨Z1924,Z5544,Z1924,Z1924⟩,⟨(R Z2651 u20 20),Z6556,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3691,Z7846,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4031 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1231,(R Z5073 u20 20),Z1231,Z1231⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨(R u40 Z2850 40),Z6876,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u12 Z472 12),Z4384,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1499 93),(R Z5245 u26 26),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6134,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3066 60),Z7307,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4767 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1813 u103 103),(R Z5388 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3422,Z7614,Z3422,Z3422⟩⟩,⟨⟨Z1042,(R (R (R Z4836 u8 8) u26 26) u72 72),Z1042,Z1042⟩,⟨(R Z1974 u104 104),(R (R Z5604 u26 26) u32 32),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2708 113),Z6630,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5108,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,Z6002,Z2231,Z2231⟩,⟨(R u49 Z2907 49),Z7017,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z551,(R Z4511 u27 27),Z551,Z551⟩,⟨(R u29 Z1569 29),Z5294,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z6184,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3195 128),Z7364,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1830 40),(R Z5433 u26 26),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7680,Z3500,Z3500⟩⟩,⟨⟨Z1122,(R (R (R Z4853 u8 8) u32 32) u72 72),Z1122,Z1122⟩,⟨(R u40 Z2035 40),(R (R Z5653 u27 27) u32 32),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2755,Z6674,Z2755,Z2755⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3910 u20 20),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1158,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z5723 u32 32),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4254 u20 20),Z300,Z300⟩,⟨Z1404,(R Z5168 u103 103),Z1404,Z1404⟩,⟨(R u12 Z2255 12),Z6054,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2994 u124 124),Z7138,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4624 u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6256,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3306 128),Z7509,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z968,(R (R (R Z4805 u8 8) u72 72) u103 103),Z968,Z968⟩,⟨(R Z1866 u104 104),(R Z5517 u26 26),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2603 113),Z6484,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,Z7819,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4007 u8 8) u32 32) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,(R (R Z4897 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2178,Z5812,Z2178,Z2178⟩,⟨(R Z2834 u103 103),Z6850,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z4316,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),Z5213,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6096,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),Z7209,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4754 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1763 u66 66),(R (R Z5374 u20 20) u103 103),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2507 113),Z6354,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7548,Z3333,Z3333⟩⟩,⟨⟨Z1022,(R (R Z4822 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u40 Z1937 40),Z5555,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2666,Z6574,Z2666,Z2666⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R Z4036 u8 8) u72 72),Z141,Z141⟩,⟨Z1238,(R (R Z5080 u20 20) u103 103),Z1238,Z1238⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨(R u40 Z2859 40),Z6918,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z504,Z4408,Z504,Z504⟩,⟨(R u93 Z1527 93),(R Z5254 u27 27),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6146,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z7313,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4771 u8 8) u26 26) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1818,(R (R Z5396 u20 20) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4840 u8 8) u27 27) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1982 40),(R Z5618 u26 26),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u113 Z2720 113),Z6638,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5118 u26 26),Z1341,Z1341⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z7061,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R Z4527 u32 32),Z557,Z557⟩,⟨(R u93 Z1583 93),Z5308,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z6196,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R (R Z4788 u8 8) u20 20) u32 32) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R Z5441 u26 26),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6440,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,Z7737,Z3528,Z3528⟩⟩,⟨⟨Z1131,(R (R (R Z4858 u8 8) u32 32) u72 72),Z1131,Z1131⟩,⟨(R u40 Z2042 40),(R (R Z5662 u27 27) u32 32),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2768,Z6682,Z2768,Z2768⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37004 ok37004)
