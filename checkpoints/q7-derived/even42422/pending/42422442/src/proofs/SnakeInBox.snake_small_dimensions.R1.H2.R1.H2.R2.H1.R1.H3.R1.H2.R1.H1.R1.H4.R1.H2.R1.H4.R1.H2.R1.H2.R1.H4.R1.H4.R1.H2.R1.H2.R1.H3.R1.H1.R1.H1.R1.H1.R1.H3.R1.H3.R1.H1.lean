import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25599 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 136352864600136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120959836651660) (lf 6789149498030877360148) (lf 120959836651660) (lf 120959836651660)) (lf 1957999)) (node (node (lf 1006739467) (lf 14362001475) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 8855446054063609479208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 134151425392676) (lf 135804250415303) (lf 135804250415303)) (lf 139104664461493)) (node (node (lf 963857191810515078) (lf 1135043456478969976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 9371954905720602493000) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 135252279214136) (lf 794719) (lf 794719)) (lf 136904835801273)) (node (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 8707745983091911983112) (lf 15369576645) (lf 15369576645)) (lf 15638257863) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 925713) (lf 127553281785876) (lf 925713) (lf 925713)) (lf 1144046262788374758)) (node (node (lf 3154255887) (lf 774706001822973982) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 9372080991117006307372) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 107764488110136) (lf 53332287348821) (lf 53332287348821)) (lf 69826975031351)) (node (node (lf 12819095703) (lf 16107044880) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 9372063005305799114848) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 9003056051943247773766) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 57727112224777) (lf 105564659515436) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 8781713103371979554824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803303) (lf 3178809))) (node (node (node (lf 13221798021) (lf 98966985670672) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9076626829067826954262) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 10134659219) (lf 1116987276527599660) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 8855337974269622157364) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622493385) (lf 135253218738246) (lf 123709622493385) (lf 123709622493385)) (lf 140204310192311)) (node (node (lf 1368227) (lf 1116991671687872528) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8559964864919107715080) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 135255500439656) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 1044936279962452104) (lf 138550143057966) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259970569) (lf 107761535320076) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579048063144) (lf 3195205))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 8264916056523206393896) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 127554355527716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528305913909)) (node (node (lf 116558232961156) (lf 954868679756505152) (lf 116558232961156) (lf 116558232961156)) (node (lf 1116994424628740264) (lf 9371954895824997842998) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1728715) (lf 107764488110136) (lf 1728715) (lf 1728715)) (lf 66528306077753)) (node (node (lf 8412490009117514285188) (lf 1135043453861691408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 107761266884616) (lf 12953559225) (lf 12953559225)) (lf 15638241445) (lf 3473693)) (node (node (lf 90673421238057828838834188) (lf 131953610063926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044945627757707400) (lf 8560172033800502018062) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104396091627) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 123159530176596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129757137633420) (lf 108861583835156) (lf 129757137633420) (lf 129757137633420)) (lf 7584210991)) (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 7379481350381815316524) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 129753513033766) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040563618513076)) (node (node (lf 156134677839884) (lf 1144052852273938499) (lf 156134677839884) (lf 156134677839884)) (node (lf 8389140541) (lf 9150593983432754987092) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 108864805060676) (lf 8523604055) (lf 8523604055)) (lf 1121531562716496056)) (node (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 7969885227341442498568) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 3408175))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 3691405331) (lf 139654083887216) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 9002749780780306956310) (lf 5839167571) (lf 5839167571)) (lf 1144045712696983726)) (node (node (lf 783713206178758790) (lf 774711505823563816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 8855337970971087274030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 129754720993336) (lf 66526963769431) (lf 66526963769431)) (lf 136905775538359)) (node (node (lf 15101075615) (lf 1116979577059786768) (lf 15101075615) (lf 15101075615)) (node (lf 4362592303) (lf 8707493781512778776584) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 130855172161606) (lf 843877) (lf 843877)) (lf 1720444884026638398)) (node (node (lf 128104447402149) (lf 123156845821996) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 134149546344456) (lf 48933166964805) (lf 48933166964805)) (lf 136904835915945) (lf 3473723))) (node (node (node (lf 2617319431) (lf 136350381572112) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 8855337962174994251806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 107762206408726) (lf 119311307530437) (lf 119311307530437)) (lf 16443662547)) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 9371909858729212428340) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117012018962530504) (lf 1769560) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 9372063017957968232630)) (node (node (lf 29140078370853) (lf 1135007169977434128) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 6789140484234552836104) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 134156391448686) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 11745468587) (lf 109963242962996) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 90169483231246) (lf 119310502125765) (lf 119310502125765)) (lf 9150666052578913616040) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759972) (lf 9297969753449839362088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9002839860469435924516) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028083)) (node (node (lf 1237015) (lf 1135017065582231619) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 8265042170506912530496) (lf 499755) (lf 499755)) (node (lf 794717) (lf 108863999754296) (lf 794717) (lf 794717)) (lf 13872496543863466033208)) (node (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 129751499767816) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3408159)) (node (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 876619) (lf 108861181181966) (lf 876619) (lf 876619)) (lf 15906726061) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 139652204838996) (lf 131403384971407) (lf 131403384971407)) (node (lf 581647) (lf 9076626827968315326484) (lf 581647) (lf 581647)) (lf 8523735087)) (node (node (lf 1140957195) (lf 16644333688) (lf 1140957195) (lf 1140957195)) (node (lf 135802505339063) (lf 7822320301741961707564) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 8560118003799113007142) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040562678857908)) (node (node (lf 1279072875734794252) (lf 11677319184) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499757) (lf 9150593984532266614870) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 9076843027138708570180) (lf 8523603999) (lf 8523603999)) (lf 1711436585662906428)) (node (node (lf 31338833174565) (lf 117659019165736) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839052807) (lf 9002902895471056437256) (lf 5839052807) (lf 5839052807)) (lf 9076870068535266164902) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 101165136543766) (lf 16309215443) (lf 16309215443)) (lf 7584194665)) (node (node (lf 95668115988614) (lf 1134999476013858856) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953558581) (lf 9371954891426951331886) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865737) (lf 1507384) (lf 66526426865737) (lf 66526426865737)) (lf 136905775440087)) (node (node (lf 15033958558) (lf 810743593928343568) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 7305550239107557474312) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9076843038133824847960) (lf 1892581) (lf 1892581)) (lf 140204243140798)) (node (node (lf 101716168319113) (lf 139649520484396) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028807) (lf 78074720927756) (lf 7047028807) (lf 7047028807)) (lf 136904835899593) (lf 3375425))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025331) (lf 9298113863140357341214) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771093) (lf 91270471270436) (lf 134704738771093) (lf 134704738771093)) (lf 16309182643)) (node (node (lf 5704425491) (lf 1116991674574110772) (lf 5704425491) (lf 5704425491)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 761939) (lf 1900648) (lf 761939) (lf 761939)) (lf 2039929)) (node (node (lf 99517413531813) (lf 1144019866924613648) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 90169080578056) (lf 1581121) (lf 1581121)) (lf 7852630117) (lf 3358987)) (node (node (lf 15772016811) (lf 136351522422836) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 108861181181966) (lf 119310502125705) (lf 119310502125705)) (lf 16040943819) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 13423108168) (lf 110512261111943) (lf 110512261111943)) (node (lf 9002857885867424645268) (lf 7896107275837910876200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 107763145932836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 134706483601589)) (node (node (lf 10256777031044682629126) (lf 1144030862041055299) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371881738282) (lf 9150593972437638709312) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305045) (lf 118759604551736) (lf 15101305045) (lf 15101305045)) (lf 136905775554793)) (node (node (lf 88859811084653856798556166) (lf 105563719991326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 7231952413996934955016) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3522847)) (node (node (lf 1062944631225090188) (lf 131954281152576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906463941) (lf 135249460641806) (lf 15906463941) (lf 15906463941)) (lf 16980517101) (lf 3162467)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 138552827412566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 925769) (lf 9002893894868871446548) (lf 925769) (lf 925769)) (lf 132507192058031)) (node (node (lf 94567463469188) (lf 16912449603) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617327796375) (lf 8855446056262632734764) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 108862791794726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 66528440148023)) (node (node (lf 1288081174635470870) (lf 13422362640) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559213) (lf 9372062999808240975958) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 8560262136579375169606) (lf 17114587351) (lf 17114587351)) (lf 139104597409980)) (node (node (lf 57728185999399) (lf 138549740404776) (lf 57728185999399) (lf 57728185999399)) (node (lf 127007083520135) (lf 8707836055084459556872) (lf 127007083520135) (lf 127007083520135)) (lf 62129453998121) (lf 3408183))) (node (node (node (lf 11074117765) (lf 548880) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 9371729702649489375262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1228822) (lf 1744981) (lf 1744981)) (lf 132507124990184)) (node (node (lf 1140973577) (lf 963864889196724268) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023607) (lf 8265006135112823734324) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043093) (lf 1605700) (lf 136903762043093) (lf 136903762043093)) (lf 140204310421687)) (node (node (lf 319523) (lf 1116988373152940048) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 7231790284410349322248) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 129757942218856) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 828755251310133384) (lf 117659421818926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973286981) (lf 101164465455116) (lf 5973286981) (lf 5973286981)) (lf 136905372803241) (lf 3506497))) (node (node (node (lf 11208302727) (lf 11544059948) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 9298275992726942973982) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 91270471270436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415221)) (node (node (lf 10182981059645083369476) (lf 1116992774085738550) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614280873) (lf 8265105215404137693238) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810643) (lf 1949806) (lf 1810643) (lf 1810643)) (lf 66528440295513)) (node (node (lf 99517413499013) (lf 1117002666804314128) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 8707610875103090622472) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3277079)) (node (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 7305739393590442262542) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930667) (lf 3490135))) (node (node (node (lf 900812293645844612) (lf 14227767363) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424767508503) (lf 8855392010868080934952) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 8707908128071660404772) (lf 135804250415315) (lf 135804250415315)) (lf 136905641205973)) (node (node (lf 100615985488007) (lf 1135030259721961539) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 8855401035659521736776) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 129754720993336) (lf 16980353237) (lf 16980353237)) (lf 136905775325369)) (node (node (lf 127005338443943) (lf 123155906297886) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 9076626821371245559816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798631) (lf 3162407)) (node (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 9002686729286012026900) (lf 14832672909) (lf 14832672909)) (lf 139104127590573) (lf 3211625))))) (node (node (node (node (node (lf 1106053) (lf 3195253) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 138551887888456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129755929673868) (lf 9002758786880050085908) (lf 129755929673868) (lf 129755929673868)) (lf 69826572574823)) (node (node (lf 9814001136676590682123) (lf 15033720928) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 93696104730989123407855638) (lf 9150593959243499175976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 101166210285606) (lf 119311441649815) (lf 119311441649815)) (lf 139104664330421)) (node (node (lf 963870386419851410) (lf 1135043453861691459) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 9298239987019668127816) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 8560181070686570725444) (lf 8523620447) (lf 8523620447)) (lf 1121531563521933528)) (node (node (lf 127005875298439) (lf 94569274638376) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490495621) (lf 8781532959386884407304) (lf 13490495621) (lf 13490495621)) (lf 15638257831) (lf 3391789))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096329) (lf 134150351650836) (lf 7584096329) (lf 7584096329)) (lf 1080995317913796782)) (node (node (lf 3154370575) (lf 783715955963707422) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 7379508373079091216430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 108863999754296) (lf 48934106603593) (lf 48934106603593)) (lf 113038991888536552793096246)) (node (node (lf 12819095695) (lf 16643981328) (lf 12819095695) (lf 12819095695)) (node (lf 1135012671898681516) (lf 9372081019704308629600) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321433) (lf 9076843028238220197958) (lf 15101321433) (lf 15101321433)) (lf 1720444884563640414)) (node (node (lf 57728185999369) (lf 109962706092076) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 9003074032256896827400) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506789404873) (lf 3211577))) (node (node (node (lf 1105927) (lf 100066497314832) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 101165136543766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913395)) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 9298059832039456702516) (lf 66524816023593) (lf 66524816023593)) (node (lf 136904298930389) (lf 1622086) (lf 136904298930389) (lf 136904298930389)) (lf 135805189939383)) (node (node (lf 1400995) (lf 1135006070465789968) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8707538817509052563464) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 130857722298476) (lf 1925283) (lf 1925283)) (lf 3416479)) (node (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 108861046964236) (lf 7047159881) (lf 7047159881)) (lf 8855486620552901755048) (lf 3260741))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (node (lf 103915996881045) (lf 7379508369780556333096) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 68727329300565)) (node (node (lf 116560313360530) (lf 1135012667535679552) (lf 116560313360530) (lf 116560313360530)) (node (lf 1116998273120780456) (lf 9150666024534118629430) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 122060556353738) (lf 7969885253729721565240) (lf 122060556353738) (lf 122060556353738)) (lf 66528305946681)) (node (node (lf 8412526037914533249156) (lf 1144050653250650128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 108860778528776) (lf 106115624304824) (lf 106115624304824)) (lf 16443613413) (lf 3490077)) (node (node (lf 11068532865973856010252) (lf 136351656640566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044953874296258696) (lf 8781532962685419290638) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175177963) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3342711) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 131955623329876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 614471) (lf 134150351650836) (lf 614471) (lf 614471)) (lf 8523735147)) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669491) (lf 8264925065921484406828) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 130853024677926) (lf 135804116164759) (lf 135804116164759)) (lf 9298276040563618382004)) (node (node (lf 156136825323532) (lf 10603446288) (lf 156136825323532) (lf 156136825323532)) (node (lf 4094074925) (lf 9298167936022699835476) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 8560262135479863541828) (lf 6376054815) (lf 6376054815)) (lf 1121530463204868280)) (node (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 8560181037701221892104) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 138555109113976) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 9076536757075279380502) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 86871016292486) (lf 810740302842593320) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651826838) (lf 8265096203806836424750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 130854232637496) (lf 66526426882121) (lf 66526426882121)) (lf 140204444672231)) (node (node (lf 1573022) (lf 1144001175226662928) (lf 1573022) (lf 1573022)) (node (lf 4362592287) (lf 76974940848136) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 134153707094086) (lf 827427) (lf 827427)) (lf 14093884494345342271550)) (node (node (lf 101716168335497) (lf 131952938975276) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 135249057988616) (lf 57729259987013) (lf 57729259987013)) (lf 136905372803301) (lf 3506491))) (node (node (node (lf 4764803079) (lf 138549404860432) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 9298059819944828796958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 8560181045397803286550) (lf 134704470319301) (lf 134704470319301)) (lf 16443662515)) (node (node (lf 14161436819) (lf 1135002771931029550) (lf 14161436819) (lf 14161436819)) (node (lf 101717107974313) (lf 9150593965840568942644) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454570696) (lf 129757942218856) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9150697582724241866934)) (node (node (lf 88255274378863047984037892) (lf 1144014369366392848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 8560027915313891016712) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 135255903092846) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 91268994875406) (lf 128106595147973) (lf 128106595147973)) (lf 7449976939) (lf 3457359))) (node (node (node (lf 40134926016521) (lf 12886237248) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857885867424759956) (lf 7379517376979811090472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 101166076067876) (lf 65426780905495) (lf 65426780905495)) (lf 136905641320661)) (node (node (lf 47830836371475) (lf 1117009266760155220) (lf 47830836371475) (lf 47830836371475)) (node (lf 516147) (lf 8855337980866691924032) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 8560262128882793775160) (lf 8389369941) (lf 8389369941)) (lf 113643491687329514818043960)) (node (node (lf 56628003282983) (lf 95668115193886) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 130851011411976) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3440927)) (node (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 614411) (lf 118756785979406) (lf 614411) (lf 614411)) (lf 139104396091621) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 123159664394326) (lf 105015105872015) (lf 105015105872015)) (node (lf 909327) (lf 101165002326036) (lf 909327) (lf 909327)) (lf 140203907735787)) (node (node (lf 3020038157) (lf 16643981379) (lf 3020038157) (lf 3020038157)) (node (lf 101717107859607) (lf 8855337969871575646252) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 9002839861568947552294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023543)) (node (node (lf 1302559) (lf 12080021520) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9371954913417183887446) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 127556503011396) (lf 15101321431) (lf 15101321431)) (lf 1711436585126035516)) (node (node (lf 22542605918217) (lf 123156577386536) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9076689871766028861448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 3424565))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 108861718052886) (lf 14430134419) (lf 14430134419)) (lf 132507192107241)) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772813353) (lf 7379517383576880857140) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769417) (lf 108864805060676) (lf 66526963769417) (lf 66526963769417)) (lf 136905775440055)) (node (node (lf 1835200) (lf 819750793317302288) (lf 1835200) (lf 1835200)) (node (lf 8523341879) (lf 8707502788712033533960) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 9076897081329353392216) (lf 1925349) (lf 1925349)) (lf 140203706269886)) (node (node (lf 128105521160357) (lf 100067235512366) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528713) (lf 90169349013516) (lf 4899528713) (lf 4899528713)) (lf 136904835899561) (lf 3408193))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 8855446048566051340318) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 6789149506826970382372) (lf 134705007206597) (lf 134705007206597)) (lf 1108019665060905138)) (node (node (lf 3556941829) (lf 1135006073083625524) (lf 3556941829) (lf 3556941829)) (node (lf 136901614297257) (lf 8265042165009354391606) (lf 136901614297257) (lf 136901614297257)) (node (lf 778323) (lf 130857722298476) (lf 778323) (lf 778323)) (lf 66528440393833)) (node (node (lf 95119098552453) (lf 954873077803057168) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 91268592222216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3457297)) (node (node (lf 8633859947400709554314) (lf 138550545711156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 127552879132686) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (node (lf 1499191) (lf 8855337967672552390696) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 8560181053094384680996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 139104933028069)) (node (node (lf 10256777044238822162438) (lf 1117010366271782998) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 8855392028460266979400) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 9003056044246666379320) (lf 1843421) (lf 1843421)) (lf 136905775554777)) (node (node (lf 88859811120682653817520134) (lf 109961766567966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7305739390291907379208) (lf 1728707) (lf 1728707)) (lf 7986864231) (lf 3178789)) (node (node (lf 1062952877763674252) (lf 136352327729216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13624713357) (lf 6051207677487115059220) (lf 13624713357) (lf 13624713357)) (lf 139104396091565) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 139652339056726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 598033) (lf 8560181044298291658772) (lf 598033) (lf 598033)) (lf 140203907735727)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 9150593961442522431532) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 8707908129171172032550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69826975260759)) (node (node (lf 1288081174635470862) (lf 14227767312) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980123837) (lf 9150666047623862812768) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 9076770970644182138950) (lf 14967038111) (lf 14967038111)) (lf 139104597278908)) (node (node (lf 57727112241161) (lf 139649252048936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 118756383326216) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 66527500509225) (lf 3424567))) (node (node (node (lf 13221601413) (lf 89620801110032) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 7305739397988488773654) (lf 64327403610181) (lf 64327403610181)) (lf 16175186156)) (node (node (lf 1140957193) (lf 1008900885470511148) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 7822320306140008218676) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509769) (lf 118760544075846) (lf 123709622509769) (lf 123709622509769)) (lf 135805995245751)) (node (node (lf 352291) (lf 1135002771930857488) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 7305577260705321746440) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 9076870068527682142312) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 1044936279962468516) (lf 123156980039726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 107761535320076) (lf 7047028805) (lf 7047028805)) (lf 132506789159081) (lf 3522881))) (node (node (node (lf 13355786375) (lf 11543273516) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 7379472340983537303592) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 101166076067876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867109)) (node (node (lf 117110136283283) (lf 1144014371850010678) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184553) (lf 8855401025763917086774) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810635) (lf 1998964) (lf 1810635) (lf 1810635)) (lf 66528440295481)) (node (node (lf 125906229502117) (lf 1144024264971190288) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 8781397851398063046664) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733) (lf 3375389)) (node (node (lf 11068316684945203691532) (lf 116560447045686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906121) (lf 8781478919489890746382) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930605) (lf 3359067))) (node (node (node (lf 900812293645844612) (lf 14228676692) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 30239992635415) (lf 9150539916047970631720) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 127554355527716) (lf 119311441748119) (lf 119311441748119)) (lf 136905641205941)) (node (node (lf 118208171532423) (lf 1144037463741677664) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 9298122893429356281928) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 130854232637496) (lf 2072797) (lf 2072797)) (lf 136905641238745)) (node (node (lf 100616656707719) (lf 131951999451166) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 101164197019656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6912794663) (lf 3211559)) (node (node (lf 25841409253391) (lf 117661166649416) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 9076473705580984451092) (lf 15906414733) (lf 15906414733)) (lf 15906676909) (lf 3244397))))) (node (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 139651399532616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137682572) (lf 9076545763175022510100) (lf 129757137682572) (lf 129757137682572)) (lf 8523751535)) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 93696104703966975552176150) (lf 9298167911833444024360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 108862791794726) (lf 135804250415255) (lf 135804250415255)) (lf 134705544077493)) (node (node (lf 963870385950048390) (lf 1144050655733727352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 9371909876321398472788) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 9002902928456405270596) (lf 6510338079) (lf 6510338079)) (lf 1121531563521933496)) (node (node (lf 6715398561535624495238) (lf 95668786282536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369674949) (lf 9002893888271801679880) (lf 15369674949) (lf 15369674949)) (lf 16577847527) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (node (lf 7583899665) (lf 6125057705276382412822) (lf 7583899665) (lf 7583899665)) (lf 1144046262788374702)) (node (node (lf 96217938911371) (lf 783713201077731358) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 7379517380278345973806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 118759604551736) (lf 66526426882133) (lf 66526426882133)) (lf 140204444672243)) (node (node (lf 14966579343) (lf 16912449552) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 127556637229126) (lf 15101305049) (lf 15101305049)) (lf 1720444884563640382)) (node (node (lf 101716168335525) (lf 116559775957036) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 129751499767816) (lf 1646665) (lf 1646665)) (lf 132506789404841) (lf 3359035))) (node (node (node (lf 1006706695) (lf 116559171977232) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 8264961087021922041886) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 7305793441184017317910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13651122103080490516530)) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 9371846808334429126708) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136903762026697) (lf 127557845188696) (lf 136903762026697) (lf 136903762026697)) (lf 9372063017957968363734)) (node (node (lf 1466531) (lf 900819985864507408) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 6125057697579801018376) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 134156257230956) (lf 1990819) (lf 1990819)) (lf 3449251)) (node (node (lf 3154485291) (lf 100067638165556) (lf 3154485291) (lf 3154485291)) (node (lf 5973286921) (lf 127552744914956) (lf 5973286921) (lf 5973286921)) (lf 9150634525732254580904) (lf 3293509))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 134702322458773) (lf 7822230227550390878248) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 1343524) (lf 65426915254343) (lf 65426915254343)) (lf 68727329169461)) (node (node (lf 954862087049461892) (lf 963880277192015907) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120764072) (lf 9372026953419035902006) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321749) (lf 8781541992974418231352) (lf 6510321749) (lf 6510321749)) (lf 66527500640313)) (node (node (lf 8412526040113556504708) (lf 1144052852273938448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 118756383326216) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3522845)) (node (node (lf 95119232770189) (lf 138550679928886) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 8560181040999756775438) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507057873069) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 136353669906516) (lf 96218744414351) (lf 96218744414351)) (node (lf 909387) (lf 1212436) (lf 909387) (lf 909387)) (lf 7449960495)) (node (node (lf 909820592747806859) (lf 16107044931) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 135251071254566) (lf 135804653068487) (lf 135804653068487)) (lf 9150688575524852891828)) (node (node (lf 156136825651220) (lf 11274616848) (lf 156136825651220) (lf 156136825651220)) (node (lf 499765) (lf 9371954912317672259668) (lf 499765) (lf 499765)) (node (lf 1040479) (lf 118760409858116) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 109962437656616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 8707754990291166740488) (lf 5839069255) (lf 5839069255)) (lf 16577781927) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 139654620758136) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 91269531746326) (lf 16309199059) (lf 16309199059)) (lf 7584211053)) (node (node (lf 95667109314694) (lf 819747502097350696) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 134152767569976) (lf 53332287332425) (lf 53332287332425)) (lf 140204444672215)) (node (node (lf 1835166) (lf 1008898681950502928) (lf 1835166) (lf 1835166)) (node (lf 8523358271) (lf 78074452492296) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 135253218738246) (lf 942183) (lf 942183)) (lf 140204243271902)) (node (node (lf 128105521160359) (lf 136350985551916) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 5460875833932270125068) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388489) (lf 3522875))) (node (node (node (lf 1543626759) (lf 138551552344080) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740197) (lf 8265096195010743402526) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 108861718052886) (lf 134704738771141) (lf 134704738771141)) (lf 16577880275)) (node (node (lf 945853788350218387) (lf 954862087988478004) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 136901614297269) (lf 9298167918430513791028) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454554312) (lf 130857453863016) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 9372063017957162926262)) (node (node (lf 88255274414891845003001860) (lf 954868679756480528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 8707601867903835865096) (lf 17114325151) (lf 17114325151)) (lf 7047258181) (lf 3211529)) (node (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 101164599672846) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9002839869819446395028) (lf 8264961092519480180776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 7305793448880598712356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104664576213)) (node (node (lf 47830836371463) (lf 1135023665269669972) (lf 47830836371463) (lf 47830836371463)) (node (lf 516139) (lf 9298059838636526469184) (lf 516139) (lf 516139)) (node (lf 761941) (lf 9002983986652628320312) (lf 761941) (lf 761941)) (lf 13872496543862660726840)) (node (node (lf 30239724199943) (lf 98966650126366) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 134149546344456) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3473695)) (node (node (lf 846771849111306380) (lf 117660629778496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 127552879132686) (lf 1925323) (lf 1925323)) (lf 16175177957) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 131955757547606) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879004368910) (lf 7305793440084505690132) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 132507192090799)) (node (node (lf 11610988683) (lf 16644595832) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 9371900847131911159852) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 101166210285606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69827109511255)) (node (node (lf 1288063580368977934) (lf 12214255632) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1024061) (lf 9150666042126304673878) (lf 1024061) (lf 1024061)) (node (lf 17114603743) (lf 129755526299716) (lf 17114603743) (lf 17114603743)) (lf 14020088509751603462204)) (node (node (lf 57727112241189) (lf 131952670539816) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 108860778528776) (lf 127008023060679) (lf 127008023060679)) (lf 66528037642313) (lf 3522869))) (node (node (node (lf 13221568645) (lf 286736) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 8855220868584682405918) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 118757322850326) (lf 16309182611) (lf 16309182611)) (lf 132507124990184)) (node (node (lf 9346855575561) (lf 819749701120606252) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136309) (lf 8264961099116549947444) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509781) (lf 118760409858116) (lf 123709622509781) (lf 123709622509781)) (lf 136905775308983)) (node (node (lf 1335331) (lf 900815587817930768) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 9076437670186895654920) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 134154915053656) (lf 1990885) (lf 1990885)) (lf 1148553160883421374)) (node (node (lf 128104447385737) (lf 105564793733166) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 91268860657676) (lf 48933166964745) (lf 48933166964745)) (lf 128108474212521) (lf 3440961))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573461) (lf 9150593953745941037086) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 8560036937906308562980) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 5704425477) (lf 1144013272338382900) (lf 5704425477) (lf 5704425477)) (node (lf 106115288703145) (lf 8855337975369133785142) (lf 106115288703145) (lf 106115288703145)) (node (lf 1558297154291384394) (lf 1933420) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 66528440393817)) (node (node (lf 125905692598437) (lf 1008916274136809488) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 6789149491433807593480) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3277077)) (node (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 130851414065166) (lf 128107668906181) (lf 128107668906181)) (lf 1071986469458493610) (lf 3408215))) (node (node (node (lf 92368171745412) (lf 13423370312) (lf 92368171745412) (lf 92368171745412)) (node (lf 31339772698647) (lf 9298059825442386935848) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 108862657576996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104933028053)) (node (node (lf 100615985488019) (lf 1135024764781297750) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 9298113886230101524552) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 9076843020541638803512) (lf 16980386013) (lf 16980386013)) (lf 136905775456473)) (node (node (lf 100617059377319) (lf 116558836432926) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 8560117987306438590472) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 3195173)) (node (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463885) (lf 6124994653782087483412) (lf 15906463885) (lf 15906463885)) (lf 16175177901) (lf 3309923)))) (node (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 131956428636256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 925793) (lf 108861583835156) (lf 925793) (lf 925793)) (lf 140203773485231)) (node (node (lf 25840603766799) (lf 17046986878) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 9298167914032467279916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 127554489745446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975260727)) (node (node (lf 10551960982613777367054) (lf 14362001424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685058221) (lf 9372026976508780085344) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 118760544075846) (lf 17114587295) (lf 17114587295)) (lf 139104060407996)) (node (node (lf 31338833158153) (lf 98967589650476) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 8707908112678497615880) (lf 963880284776317062) (lf 963880284776317062)) (lf 108807751488355205487820872) (lf 3473719))) (node (node (node (lf 11074183301) (lf 94568939094032) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 7822230222052832739358) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 7969822184643240591382) (lf 48933972254741) (lf 48933972254741)) (lf 16175186152)) (node (node (lf 1224988445433233416) (lf 1080958479508570156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953542185) (lf 7896107282434980642868) (lf 35737953542185) (lf 35737953542185)) (node (lf 136904298930391) (lf 127556637229126) (lf 136904298930391) (lf 136904298930391)) (lf 140204310323415)) (node (node (lf 417827) (lf 1144009971319816208) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 81372987424776) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 130857453863016) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 1044928033423917192) (lf 131953073193006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4899512329) (lf 108861046964236) (lf 4899512329) (lf 4899512329)) (lf 136904835670185) (lf 3547567))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 7822194198753371848744) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 108862657576996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867093)) (node (node (lf 117110136283269) (lf 900825483422728227) (lf 117110136283269) (lf 117110136283269)) (node (lf 864792845495992488) (lf 9150593966940080570422) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 2015350) (lf 1827027) (lf 1827027)) (lf 66528440164409)) (node (node (lf 6641602578041397330052) (lf 1117009263874179088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223011896) (lf 91268592222216) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645) (lf 3391773)) (node (node (lf 11068532857727317475340) (lf 117659958689846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258756) (lf 101164599672846) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68726792429613) (lf 3391835))) (node (node (node (lf 109962438189190) (lf 14362001443) (lf 109962438189190) (lf 109962438189190)) (node (lf 65424633159703) (lf 9298113868637915480104) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 129753378816036) (lf 122610110881991) (lf 122610110881991)) (lf 136905641074869)) (node (node (lf 118209782210711) (lf 1135039055815114819) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 8855446071655795523656) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9076897063737167347768) (lf 1826911) (lf 1826911)) (lf 136905641238713)) (node (node (lf 127005875314855) (lf 136350046027806) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 7969876220142187741192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040927463) (lf 3260711)) (node (node (lf 61026049810471) (lf 123158724870216) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611341) (lf 6125057704176870785044) (lf 15906611341) (lf 15906611341)) (lf 16980484269) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 117661971955796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970471896088716) (lf 101165002326036) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 69826572574767)) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 9298275998224501112872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 127554489745446) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618513108)) (node (node (lf 963870386419851398) (lf 1144052854756982908) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532541) (lf 8855446078252865290324) (lf 532541) (lf 532541)) (node (lf 778327) (lf 9076689904751377694788) (lf 778327) (lf 778327)) (lf 1121531563521802424)) (node (node (lf 8486322024707362447522) (lf 98967321215016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295801989) (lf 107761266884616) (lf 14295801989) (lf 14295801989)) (lf 16040911047) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 138554572243056) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7305649325995941199894) (lf 1728595) (lf 1728595)) (lf 1144046262788341934)) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 7822320302841473335342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 127555697705016) (lf 53332287348809) (lf 53332287348809)) (lf 136905775538391)) (node (node (lf 999903581552427150) (lf 17046683664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 76974940848136) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 129755660517446) (lf 123709958095064) (lf 123709958095064)) (lf 1720444884563509310)) (node (node (lf 92919941079177) (lf 117659287601196) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528773) (lf 130851011411976) (lf 4899528773) (lf 4899528773)) (lf 136904835915977) (lf 3391803))) (node (node (node (lf 1543577607) (lf 117658683621392) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 8560172038198548529174) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577896691)) (node (node (lf 12013723795) (lf 819750800632234030) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242388008) (lf 8265096207105371308084) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 136904298930377) (lf 135254426697816) (lf 136904298930377) (lf 136904298930377)) (lf 9372063017957968363702)) (node (node (lf 1351717) (lf 1116992771199516688) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 90169080578056) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 135255768875116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 7181033515) (lf 105565196386356) (lf 7181033515) (lf 7181033515)) (node (lf 7047028745) (lf 82472901722126) (lf 7047028745) (lf 7047028745)) (lf 9150666052579047833768) (lf 3162439))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (node (lf 6936804533563976614036) (lf 9150395800859894513704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8560118002699601379364) (lf 48934106488855) (lf 48934106488855)) (lf 112434528969722038816768052)) (node (node (lf 116560313360516) (lf 963880277192015939) (lf 116560313360516) (lf 116560313360516)) (node (lf 516157) (lf 7822320312737077985344) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 9076689898154307928120) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466164280)) (node (node (lf 1368103) (lf 92369580261406) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 127552476479496) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3359007)) (node (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 9076689875064563744782) (lf 1663051) (lf 1663051)) (lf 16980484331) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 138552693194836) (lf 131403384971431) (lf 131403384971431)) (node (lf 909383) (lf 9002839851673342902292) (lf 909383) (lf 909383)) (lf 8523735143)) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 9298023798844391161900) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1359910) (lf 122609976533143) (lf 122609976533143)) (lf 9298262528114529304756)) (node (node (lf 156136825651212) (lf 11543085072) (lf 156136825651212) (lf 156136825651212)) (node (lf 8389107765) (lf 9298276022413756923988) (lf 8389107765) (lf 8389107765)) (node (lf 778271) (lf 9003056050843736145988) (lf 778271) (lf 778271)) (lf 1711436585663037532)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 6912925767) (lf 8781541966586139164680) (lf 6912925767) (lf 6912925767)) (lf 15503777959) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 139654889193596) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 91269531746326) (lf 14295916691) (lf 14295916691)) (lf 7584211049)) (node (node (lf 95668115988618) (lf 1008898681950724136) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 135252279214136) (lf 66526963769429) (lf 66526963769429)) (lf 140204444672183)) (node (node (lf 15033958558) (lf 1135001672419213328) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 7231763262812585050120) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9003056061838852423768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204243271870)) (node (node (lf 128104447402121) (lf 138550008840236) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973286983) (lf 6789041407241773760524) (lf 5973286983) (lf 5973286983)) (lf 132506789388457) (lf 3350935))) (node (node (node (lf 2617434119) (lf 139648916504592) (lf 2617434119) (lf 2617434119)) (node (lf 101716973740181) (lf 9150539910550412492830) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 135249997512726) (lf 119311307415701) (lf 119311307415701)) (lf 16577880243)) (node (node (lf 1220629) (lf 963869287243235380) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 7379562420672666271798) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 134155988795496) (lf 778333) (lf 778333)) (lf 9372058511608756486326)) (node (node (lf 88255274414894044026257412) (lf 1116998268757737488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 8781388844198808289288) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7047258149) (lf 3260681)) (node (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 107761669537806) (lf 128107668906183) (lf 128107668906183)) (lf 15906726091) (lf 3424597))) (node (node (node (lf 9740205152082650513412) (lf 13422362659) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 7379562412976084877352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 8560172045895129923620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104664576181)) (node (node (lf 47832447049751) (lf 1135023662652096579) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 9371846814931498893376) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 9076770962947600744504) (lf 1024093) (lf 1024093)) (lf 13872496542763149099064)) (node (node (lf 88858040197222780681601030) (lf 100066161770526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 1114120) (lf 1630403) (lf 1630403)) (lf 7986815079) (lf 3490079)) (node (node (lf 1062952877763674276) (lf 123158187999296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 130851414065166) (lf 1663115) (lf 1663115)) (lf 132507057823917) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 136353804124246) (lf 131404458745999) (lf 131404458745999)) (node (lf 794697) (lf 8560172037099036901396) (lf 794697) (lf 794697)) (lf 140203907735783)) (node (node (lf 11610988677) (lf 16912769148) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 107763280150566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69827109511223)) (node (node (lf 1288081172555022350) (lf 12885426192) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559221) (lf 9372026971011221946454) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 134153572876356) (lf 15101321375) (lf 15101321375)) (lf 139104597410012)) (node (node (lf 31338833174537) (lf 136350717116456) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 8560262102494514708488) (lf 118210990497927) (lf 118210990497927)) (lf 66528037642281) (lf 3359031))) (node (node (node (lf 10000375941) (lf 1335312) (lf 10000375941) (lf 10000375941)) (node (lf 16308920467) (lf 9150368773764572102686) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 135249997512726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132507124990184)) (node (node (lf 1140973581) (lf 954857689941966892) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558569) (lf 7379562419573154644020) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 127556503011396) (lf 119311441764553) (lf 119311441764553)) (lf 140204310421719)) (node (node (lf 303139) (lf 1080959575597105168) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 78074452492296) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 135254426697816) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 128105521160329) (lf 109962840309806) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 6789149493632830849036) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 3473729))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 9371954882630858309662) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 8707610890496253411364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329415253)) (node (node (lf 5704687637) (lf 963870386754863158) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184565) (lf 9371846809433940754486) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827037) (lf 135255903092846) (lf 1827037) (lf 1827037)) (lf 66528440393785)) (node (node (lf 99517145063557) (lf 1080973869248479248) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 8560036922513145774088) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 3211543)) (node (node (lf 59926403964965) (lf 105565330604086) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 1163278) (lf 119310502109321) (lf 119310502109321)) (lf 1941613) (lf 3424599))) (node (node (node (lf 109960357789828) (lf 14228414548) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508519) (lf 9371846801737359360040) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 118758262374436) (lf 119311441748167) (lf 119311441748167)) (lf 139104933028021)) (node (node (lf 118208171532435) (lf 1135024762163740739) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 8265105225299742343240) (lf 1548459) (lf 1548459)) (node (lf 1810645) (lf 127555697705016) (lf 1810645) (lf 1810645)) (lf 136905775456441)) (node (node (lf 96218610196615) (lf 117658348077086) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734143692805) (lf 9002839845076273135624) (lf 46734143692805) (lf 46734143692805)) (lf 7986798663) (lf 3309861)) (node (node (lf 1062952877763625100) (lf 139650862661696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611397) (lf 6789077440436839301140) (lf 15906611397) (lf 15906611397)) (lf 16980484325) (lf 3178857)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794641) (lf 9002983966861419020308) (lf 794641) (lf 794641)) (lf 140203773452463)) (node (node (lf 2080514063) (lf 17046683715) (lf 2080514063) (lf 2080514063)) (node (lf 105015642742935) (lf 9371954890327439704108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 135251071254566) (lf 1777753) (lf 1777753)) (lf 69826975162455)) (node (node (lf 10671546511) (lf 15033171984) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 9298276029010826690656) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 8707908146763358076998) (lf 1843297) (lf 1843297)) (lf 1139544861982818492)) (node (node (lf 57728185999397) (lf 100067101294636) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 127552476479496) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 108807751488355205487820840) (lf 3506487))) (node (node (node (lf 13221666949) (lf 95668450738192) (lf 13221666949) (lf 13221666949)) (node (lf 64324987412501) (lf 9150395795362336374814) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 9002839852772854530070) (lf 64327403610133) (lf 64327403610133)) (lf 16175169768)) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 8265042163909842763828) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043081) (lf 129755660517446) (lf 136903762043081) (lf 136903762043081)) (lf 140204310323383)) (node (node (lf 1351843) (lf 954862082686615568) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7231799291609604079624) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 9076897090125446414440) (lf 1892515) (lf 1892515)) (lf 3260675)) (node (node (lf 1044936279962468488) (lf 136351119769646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166948361) (lf 1146892) (lf 48933166948361) (lf 48933166948361)) (lf 9150666052579048063176) (lf 3178821))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 7895981175048344272936) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 118758262374436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867061)) (node (node (lf 98966046916740) (lf 900825483422752832) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 9298167919530025418806) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827019) (lf 8560172056890246201400) (lf 1827019) (lf 1827019)) (lf 66528306077785)) (node (node (lf 8412526040113757855906) (lf 1135023662652096528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 101164197019656) (lf 12953575609) (lf 12953575609)) (lf 15638241477) (lf 3440925)) (node (node (lf 11068532865973856059404) (lf 123157516910646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972888033719779464) (lf 7305793436785970806798) (lf 972888033719779464) (lf 972888033719779464)) (lf 13429734148749317144620) (lf 3440987))) (node (node (node (lf 109962438189188) (lf 14362632278) (lf 109962438189188) (lf 109962438189188)) (node (lf 93694038668630720082395158) (lf 8855401018067335692328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 130852890460196) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461525)) (node (node (lf 819742003734659206) (lf 1135039060579942512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466222563498) (lf 9150593976835685220424) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338135) (lf 134152767569976) (lf 6510338135) (lf 6510338135)) (lf 136905641107641)) (node (node (lf 100617059360903) (lf 138549069316126) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 8560172030501967134728) (lf 14295834821) (lf 14295834821)) (lf 16577798375) (lf 3326247)) (node (node (lf 61026049777679) (lf 131954818023496) (lf 61026049777679) (lf 61026049777679)) (node (lf 129757137682628) (lf 9002749779680795328532) (lf 129757137682628) (lf 129757137682628)) (lf 9298240007368016167084) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p25599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137c2494eb1805e01d2757c55d0b893ab617b82189d5700bc03b4ea987b23a72295c297020914a6295852904ea05ca753c29705c53a9617282e3068a3a8e12c824f05fd172e2e585de9ceb16041b783cf1ce901be023806e9d430fe41f984e2890f121c271480b8d4a151a3d7c7af1015062e0a0818a9d3f16041e58e9d8abe171274dc29503153a662e686229d2f18cc2be86229d2b18cc6ef4e8d86da3a32749c75d0ed11f060e882fe8e9b1d343e04e91827215e413e81729d1b00fc7464e8f827215ec0b94e018b063802746c3d5071115de1b3857708ca0e4a745c003002615a422683889d131b2436585851c253a1e26f83fe9d0b16143678e838a8218a223fc47f08f6138a740c3650aaa10ec1bd449b8d8e18742a344998932137424d4ddb80ce376a73fc42b092d39f632385690a8d39ee2b4844d1c71357e1b68d5e8557015c03d42a985520be41554e798aba1bec2e24e778e6218a273ac483074139ce003800301fd39c6001810087370dbc1cd4e6f81e61df4736c7fd0eb139ae0db8e6987b601f2733c061073d09c60ab80dd04db09c417a826c9ccb356c08c4dc580ce3712731c4810735398626b8107868e1cc2081c107001e040a72fc2bd0d21397609f803902b9396e15982bd13ad1a464e882c3138d1a2e34885350d15396617987329caf13cc20447858ffe1e1272ac1c5040d394e2b681649ca3021404c4e4f8c8e1a22148c29105160bfa0c6c345069206326b5c34305451b366b5820684ab095406f46c98d9214ec3664e4d8282392e2c6818c9c930cf46e947ad90620bc43de87ac9c8f20ac3cdc80f0f3534ce34c869513cd205621686528f931f24401c815100533f604280aa8dcb050c0e5801c8dc300442a346df8dca1b8436f8cee8dcb33f43728d329c8b08b417f4ceb8dae1b546754e43807e0382720c1410b12151a71fc0c908f610da49fce3f1286197449f4e3f8cbe19844af474d902a1d323fbc6270fed37fe0078dfe9c7b072410c4e3b888620743e7c80f0f9d38e61b683d7006a0e2271bc5470c9a138a71ac3d50b7d38ce2be85c0829f04dc6df814e90330ca41aa474390321d0c718c7e90a41203640e86e90e8b1d14406470f89ce1c3a1bcc36506f11f1e40987c6829704dc0a54e2f80ae01da716c91d122a03bc4854e2b86ca15341dd83789c53188c0e482fe9c4f19242714e258d061c6a060c0c101c1388e28e834d0e65388627b837f0801387e28c86c10e61387619a80a30235386e2db863e9c330d0435287309bef0ca46fb467f8cfe19b42a34e178d2a1c8a3dcc7eb0fda1ee270ac3410a2a1cc42c2831b09ea1c742e680e29c271454708c3410e65383e2388e0d8fae1daa705c521087e0432073c4fb0e39038e38d871d0c8e158c2a3407f81c6001c073407d80fe000c03e473d802a003c28d80aa8e77000439e873a874701941d14e098d4a1cc426e86529c0f1ca4702c8250fcd0e8e1b784910b160e8a701c34b0e6938060a08293035a062a229c3470e5d112e225845309c537fe00a80aa9bfb08d417f4dfb89ee10126fcc22d054937de18483589beb1dd43d14df3860a355a6f8c42b09c51f163f287c49bdf047c07f801501511dd640a87749bdb0ac44c34deb8b02379a6f4c0c305fd378608f8de0873b0dbc1ce4de786de0e7a6f2c5870b1e086a6edc36f1bb5378e0a9801c8edb180410f47478e8e1db26f0c0ab002a03fa6efc5cd0c4137760c685890b1a1cd26edc58f073d37662c6818a9baf05040c64dd5818203fa6e9c1c9043d374627b84589b9f0dbc1d14dcd86de163c1d14dcb8282163c0c648078856117a3aac7fd0ea91fee40387fa9b93191c343479589e610023a5c74b0f29371e27a831f0e3937162c7818a8fa7209c3e947cb8eba1fa23a3c7470f951e0e40d87829b87359c3f44dc18fa6209c40b47d98fda1f623ebc7450fad36fe3e287e50eed36f618c8d9c9b771e4c407875e8ff31f0440a87f89b73197c18787109b6f1e4c407881c9b6b16143104db38392086a6d8c57f0b7d36be0e485fb02aa07ba2e4c5310d8d171e2e385310b9136b629d85410c4136ae29885330c4136a61ae88209b4f023c2eb8d9c9b4b16143634d7d862235f26d1c825102d364e1868d929b43050c0a282fe9b3f143419686051b37366c1ab4d9d839207ca6cdcd530e51355e3028d569b330fbc2714d97864217f438f4d9580ba02aa6c9c4ef0cbe1c426c8c7b30ebb206c3ae4d8f9aea0d526c6c151063a07b26c5c7b30f23206c3c84d8986e20dcc2714d87894a10a42224d858a0e10a42384d83812e05640fa4d81849a35e26bfc0cf0caa116a6bec4ef0bb61c4a6bdc22d1af3072418e82fe9aef13bc0864d759ace1eca6b9c2bf13912a961948327154935c611382829adf13bc3884d5f8ad20e223bcc7730c4f204c3bc46258c4a14e431340b1813e357a057c0af001a02c26b6c8310fe30d543ddc74b0f751ce639c87f10a5d35ae394882d905a1e2e3ff878a8f0f209c3c34d698856116a6b3c81b103135961958d6386b2046c6b0c7b10ecf209c3b34d5f8a1e181419c87291abb046c6adc82f0edf1fb43b74825904e20926acc31d03dd355e196850d0e5235561ac8d53904a209c3d84d5186521d26183835901261ee4087835d8e921d8a1adc35d05ce0d6a6a7c4e9060e04326a6c3ed07fd) (q (ReplayFast.packedGroup 6 0x1c9a7c5c50d1f153efe4118f629f7b0c3c33287109ea3142c19c86951ea23d8a7bcc3211ef13eee0e4834b043d3ee628783391f153ede15e83549f6b05441334fb38c0e1ca27d8c22d04d53ebe26f84049f5b1f3c1f3844306ea10027d5c56507113ea63d388208fa3363c388474b8e961f427d3c17b05453e962888f589f470d547d0cd750e253e7e22d8f9d89c210127cdc4f50e353dbe1878f6f0e210476198850b01de1a6408e82831f331e6c3b54f7989ea3de27cbc589030d3e5630d834b0436017c10f4f93904a1ca27c8c193190d3e3e3b287d09f1b1eec4084f8b8c0a1ca27c4c6950e4d3e1e0f68f858ace058a7c1c15104d13e0621584949eff19541354f7d82d20a027bdc0cf04d91e7632e865f15751e2e3c5879c9ef317cc38e47ad8d42089c3d64f77867235743934f758b0a1b127b9c58b07353dc63088728962b1a5c3508b149edf36dc1254f6d9052359c6dc4f6b8856115a7b4c2fb03dd3d9e275865d0e213d962868f589ec719746b74ebd9d12161475e4f619b461c427afc74510553d763d3882e8f5b1eb43954f5b8d421c9a7acc3331eaf1a5c3934f55844e1d627a9c0d702213d466d187269e9f36ac2be85c29e9b160c0c347d98fb220ba7a5c56b02bd3d2601e815c9e8f03a434982a69e8b05d410c4f43859e0b442e34f418ac2057a79fc06507393cf648880a312153cee01981609e7315ec0b84ec98d1a1a1c1168ec89df7017c77d4e8d80ba3a32178c2070f160bc279bc34d0a3a1cc279ac5150e613cce0308d7a9df3017c77c4f318a763af2797c5611c653ca62b68f289e0f15b40208f069e5b018c149818a8ba7174c0e94f2b8a8214cc3464f2980820e2223ec47d08ee138a22ac03f08a9097612e81629e4b090c7924f2780ca37aa792c55702993c8e2ac83789e430fb42ea4f1f845a0a9a78ec58f03113b3e76780769e3717142be863a9e33013c13a81729e2f15ac0b14f15845a0d0c1534f1389ae125a788c03300f53c3e18e8d9c9beb15840b042c79bea0b1a786c18f00f93c2e02a8eaa9e1300cc0f84f07831606240b187ab02c13c162b681629e0715b40b0439f80b60e7a780c03302b93bfe01980748813015403b44038806136c2044efd8bea18e277dc2150b12375a77cc2150ea93b1e1a282a68fbf10d432780cc80a3014476347c38cd2151a351c6431d021a8c3ef87c29def0cec1b14ef58a421d443f44ef3845a099a778c58d03113bbe0e885468ff30a4c081459d8ff21672776cdab1c653bae2be855b0c661702774c55b0b813b9e27985269dcb0d1c17f4ee38a3e04b276bc05700e939f627a87169cbf161c6e74e358f521d6a715c4a91239385e27983fe9c2b036c0664027804e38aa705c2f3055937be2bf86f70b89378611980cc901f203c62d4ddd88b213842004ceb8ee2135239dc0810e75115622a8d5e98e7016c1ce4c6d8a3a049a046c3ef011930ae13a82771855204e4098c73077631b2637c4a913f5209e2c383a090371c2c323870890270ec41d38c6e901f31840cc8c508eab16240c440018eaa0002404c58f074120062748e0a8937161424d47ff806e3b5a3fec05d1bdd1fd602e8de08fe705046ee4529809e14a23f6c36d1cf909561a88e5e8187030c12a47eb8da633aa3f2ce151c251f8e2848e168f7b157c71a414d826e05321bec36506f905be09c816e87270d9c1c94171827205c23b8c7bd0ee11d963de87648f4f1fb43d347e18fda1faa3a0c7e50e811d4e3ff87528f27203c3c9475190361d4239fc81b0e7d191641386448f53209c3d44083904e020a3cbc8270f2d1f7e3fe88088e6f204c39b464590021912297c7f50a5d1f763f9852e89ab1f8c26a47db8fbe13523d4c7db09a91e9e3f084d48ea31f7426a42f18f520bc239fc7a705e1020e3a8808280031cfc00047378e6e00023a0c74100013b862c3839a9ccf0dbc733418d82820632729c13f1ca538fe1b98e3e9cb3145472c4e1d8a1e38720e9c14303a506260a08188830f05040c34165827e05920b1c13f02c5057e09f815e82c304fc0b04185828206121d0c36f074108e60a28238886f0dcc21b415d827e05726b7c3151add37660318dd89d8b162c7624e0180c6380270fc3471c3d372e0338dca9b2f13ec6cb4edf85fa0bec1524dc58856124a0fbc1ab1b8907c60f882f703ed3b761e68de69db700d41e6807a9db3016c6f34ed781be3b5600a80989af7161c6f347ab868635ea3b1c76305e21fb43d54ed380b206ac6e6428985120bfa768c0751d9f00140564dd982820a846ec4ecd82820a542c681869b9b05046e64e638b16398a3e6c81b0f993b2e6c883529d8f0d9c763437b86ca0dea760c6ff1d8105ce09c81729d930c7c17f4e4b80c605041508e4a9b8b05046e24ec788ce0e4a6e2c2931b89021e04384e29d3701846e74dcd8b1a3a6a246c0671b99121e24684869ceb019473a4ec586de019424883a09d1f13dc22d4e6f895a2832025c04b017e09f42358e6f1d1d3b0e018807a9d831134264444f8abe113a746c11f02011e96326845e889f113c7464759904e1e94178474f8eb21ff43a74ebf863a09ba75ec5410c453aee0188076873f0dbc2c083d3073d1ebe0a08dc48eff1a8c3d7877e88c300c403a445d88ba13642304eb9863207b21c4c36d07113ade29986229d6b15fc2e04eb389c2) (ReplayFast.packedGroup 6 0x56c33d826884f71d9c3c3827b0eb11d4e865904e8c1b2a6c7d28a308bbb144486945758f660d62206c50b1ac50bbe84b8a8a85031e5c3c38169056e44520fec2ef03fa0a02115c335023508061178d7882db13bc18a9117021902f605390fc8107028419781c50626024c84b875b0ec21e1c3ac87530f0a08041038229045602f40ef81db0aea05b4306840d0bba007c0418fc8a233027419a90a6a22f36a46b751159efa0bbc10041f5863a17bc0ad81f4a22743c43b451118d0e09aa846c0a12119443e343826ca21b36441ac510b9ac20d62884c329065628ca883c5cd03dd44160578bd68fe7392c3f9805f18d93ade2988eb6a2073bec3f98063024d440601b80e096372c6c8498a9a9ddf0bf417b8eeea1ff0bf417b8268a1fb029400e50fb8462194a87cc26904d600f40b050f7845e007287ac31d1af236841188546a1e713dc1bf909908ad2f2e0b48bca84f7080413d811481b30c4c27780d9212d43c63ae9096a1df195413750ab8d7e42aa876c03904dd43ae10d90df043d43a61f683ef03a5439e01d83e49ddf368477782fea1cb0cac1938a449beb00e46fa50e380723942870d0cb17ad437e02f818aa1bb36441ad50db82a206f286cc5b70c79435e057834b039236047ca8cfca1ab08c417f50d3813a046a868c0ef0229433e29a85310d954246848826ea19b018c3f950cb8142027c51950c9802a04123bcc7790299431e02a8c6ca18b1e1c10150c382d2323a860c3e507ba016c6e750bf816e2efa6c0c1c9063a36040f650bd85de080a85dc0e9050542e604481d2a16f027c287811aa16b3cdc8298e22a1670c740f790b1849a0bfa857c51d069a1cd2856c61f0a8d42ae35c8546a153073479050a78a16046a852c09f1ac9428e3008e22a1431eec1ac509f868a0bfa838c15120e2099a84ec0ef2137142c08c509989c20ffa84bc4ef202d42568368636a12735f42778da9202d424617e81f4a11f1aa43598546a11b081c3c387b09d8f08b47635089863a056c839c1c903dd41b630a86190a8d3ece19b8fb28167155c059503b835640ea821c5832085406628690189eef14447bb4f83863a3e0a637c4b318dd40d628890889eb70ccc7ad4fbd863e41ca79cc31520d93c8e0168f229cc7014c79c4ced8ad640d236fc4eb1f791b6e1b78e628db31b7c36986db0db233b20f5c56703d53c0e0208f029fef0c6c7fb480980ce2022729c0411ca5422e1a5861f02f236ca7edcfdb03b5422619c87269eff0c54277875d1ace04347bf8d6ea10f05d46b54f5b8a123d6a842c6a90d6640ca083c515020d420e1828352a10313b480b507f8a06148283ec67d08b541ee83c8547046235e283cc1790c3236ca83bc4ff09d2148283ac61b1c45383e707811881030bec17981ee80470adc1ad40018102008c0004f4586863d12839c6770e3141c617e82f502a207ba837c3091ecd41b6277810ea0d70bec17985f503e541a62fe80e690171aac4055067869a147471187310c2e202a636c34d18d907ae01c81eb02c941961f883f709c50a1e2b19040850b0a1c175828497a72cb45e9819b1795418e5e48bcb03262cb2830c4810d91417e2e685870c4102ce123814c80bb0174059414b8ab200b40a546e180261b820a5c3791b7e052a82ec0970bfd416e06b8912a0b30f2429350578072159c0f581609d6b1bdc75a505581c209ba829c5850c4540ee81d8ed6a0a31de40a5504f8a22046a826c4ef062a1c4a825ce1d209335841ab4f1d80ce3c72823c7b306a51ede3c287b681b31d9441187128003000406c50458ab6170a74bc5cd1d2d06a60d485c0a0871bf40d685c0a02700f480950418b9a390281fc6750e3540f60a78378a0770a4c73941898b06062281cc32b06ad389627c831f1c4940de2c780671e0d40d612f815ea067178c2f68546a063146c35a80fd092d16460bc8590a05f0c9c13f83570f361ed2816c5d109c540ae06e867d08b940a607b80fb0039078e2f884fb085612dc1bf81e308ae353433f50278a0613a43a850258932127421584cca02709948095023839e087a810c36d06e20ffa80fc5eb0bc2151a80ec66f0d02151a702c5030f9638142905019838a028480c501b8a7614c43465019866e18443664f5789d2405a3e5c3331ead0ba627490170f9614820f1c5a3072a0f720eec1e305d2077280bc3110126043a5b9c3a7077a2dca80ac175043905ee0bd82a898f30c147eb4c57969a31e40cd8c56a02715ac0b250118696088635685190e61087611082fb0439403e2f883fea01b10a43d4500b82ea0aa2804c61b2001401e34982a4a00b3b7c10d50038a2a40061a587329fff359c7b1435586aa3ff66a987269ff7197c3308af49ff332b47a58c5a823b089c08e4ff789ea1c720c3c58d030d3fd62738db89fe710cc0664ff186361c727f7c4d9092d3fb602f81849fd73b1440482a49fd30ce428887289fcf14647084f7f819e3dfa7f2c17702fe0b827f1c64d086d3d7e3748f5f0e4d3f86051811c8edb026c3b64fdf8ace057a3c6c76f0f1936de0b48200849336dc1244fdd904a3d627edc2ef04913f6630387249eaf140c7ab4fd7838a077a7eac6651edd3f4e0748fd1885212942384fcf8cee1c6a7e6c6010e513f2e0bf8d6a9f931d042974fc78d721afc7e2c5ef0bca151a7e1c32d1f1314247c44fc1865a))) (q (q (ReplayFast.packedGroup 6 0x431621584b709ee0dfc22b50c38a7217fa811c0f901ea00727f6c60d00c608627eec331216d37c640b850d1fb91836306821e951b394404c800d039e408c306c2190b12062a2eec31f1f9d174e27b8df084f702242e941399d6200bc0068098810704cc041827b063e14f416a82c9025a26ec30687f31c4604e430085dc951713ec07385e721ad17760e289df1326177419781692189183613d82d505ae26ec164860d1446287c4ef89930d2e05a48934a85a18e01da457c07d22dd04e65458a8d21862982041c27b025a14f409982d5059245544dd8fed150a277c09c8169115e020a7f6c27b1fda323a2e4c6470b921a1a8aaca8b151a29848aa90c28fb31f6423651778866138a8bac30506b144d62de8076a2670d1489a4f478a220ce43b388251e8d44ae133856b04d5446e1a282a49f4f0d147d3509f845a427a803c1bb038201646eb427b826609ec18f913e9fb313ec2f8871e963b209481a4a45865a0d6213dc133144226ec18b827b062a291404981c5212e1d843c281db028e09a41168b1c96af0cbc412879722361d62591c4b91ad12c7618a8a450126071484b875b0ec21e140ed814704d208943ac832f13bd2c3602a8074956300ec7284a9f8a36049a54ec5b70e1509ee13d8132953335d46b7427b84f6295e18b914085df08b4899427b85de09ec19f8a53862e0d8a526c4f707fd291629e89a885df0c5c8a082ee9467146c07e812685df0bbc5198655222e40645914a338a7a2a7454f83370caa35bc89588168ea703a43608f1e8c1b0cbc19b8ae08bbb1e04188809303be175c073427b8c1a1d4c0e286830cee0c5c29e8b571f7609ec116833b0bba295c5268a530eb6181c412878704061c940b390068bbb02740e283110126177458e8b0d21021d6c3b087870f0a081c31681de8bbb17743b4875d22862a6213dcb5704f6295452b8a4d14a629143ad88251fb109ee0e2831104f61d6c8408a9922862c3213dc76704f6177457047538c1a1a0c18b8aab228242043ad876714662ac419c875294631a6421484a501de11c2306c317228214f418b8a8b14620cd433b836306761832890c58d0d8d445e88b90968c1b2a7c8908d5b0c1945b62dc863e85df195429e82eea29f067c6434aaf8eca45b2177caaf222e0bba596cb2d179a06745e44b57866a0cdc52b4b5581262a7a5a2cb55168a067c5ab51038c26440a7c8c6991c1f10a42858e0e98c3453c6308f9116cd453e8a7819b034231428b9c5a30c7145c602a80590431435e79b8e230a3a161486b4f699ed20d8a7ecc32f1fb114f618e90690a7945ae5b78c8f22d3064c6325163863a09348b4514f968e06545a95149867a0d8a8a0c34106c544fe096833f06c543862c185c09f931a5c66e4f778d2a3dda732c3151aed14f689f853d13dd37362d087088a7b14f419f812c8c2b0ce42888e651fd114f68a7812d21c218548b182d5059205046e685890b06392477e853d03923f2410080bc9b9b07240c590eb0026373487a85cd21652b6656e869515b13f2629c8531063a45226e6c31d02b617ec0f748fb8672450230ac31d0c2a0b541b14615a1c236cc510916305ae0b2430a8a6d1b9a23ea536c421143918566d98a6d110e1852536c7211b5a36ac4ef8e3314da369450f8a1d0d2e165c6a04a6d94da20a418a8fc8a2cb08b415148fb91f61852870d13f22ca45ac4f78fed85aa0b247f690e122ab059c3f989bb14460cdc8aa516ba27e45ac4f750c780ae431a8a9c08f22a545ae8b282c905aa45aa865c31509de432a8b7c16916a545b64118714a2d7264c4dd90c313bd45a60f382fe816b02d45b75167902e20947ad5165a27e27bc8b1c31d06c5458671985c10afe1cd28afc75d1e713efe18a8d770eca3efa8aec43709c5456e3b7882f2069456628583391eb603bc7325143866a450a129c25305fd455e64a8b5d033a3162893c6110a1a449c416872aa2ab449c4168f70a2a70d7479c4ed180aa3b428a8c0570209453e89f89eea29b2c1c79690df18d9452e3cd8284a29305640f7905d03d945060e482191b66026c3009141209d451e02b8ed7000e04128a2c0590315185684486150c3243d2726c1c10376016472651438c0e17748a0cd5b1fd13e9e07c8fa6a27f0d44099513d8d5e3cda850d0a1104544ee21d8ce0a2730d246bc50898bde422289bc3490c362c1c87551278c22449a89ac6b5226703f41535131861244be196912d86b21ec4895c8251ee144a60c38dcb030a018c24c512781420822877c0cf21dd3e7e067911c95bf13dc7cf47f38a3a0d343f94a85950a2b7a892c3090e21448e3608734a24328c42ee8a8a949b28c48408a4ca23f17cc7de40b5977e02d45eb511d811e04227ecc6971fb1446e0fe8724a22b143439351038bc63c82833c5850d9d380e30f8e0298f3388c30990668f6f1edc63c427b813a09ea86bcd8901c542ee11290ba960f0d2c30f821b0b1a42ba54cca9921022c1a3f9c7f3220642ba7ddc5f101cd3e562fa81ee950b2a140b48aae9ee314347b84a6d95063d945364dcd8c36373486b8fba9b9b0d240e4861b1f2a42bc6e68db2a1fb0cac85b460d8c1a2a327a3d0351e8e0462869c5b90c6d1db67f4876d209d432e3898da91e713f266b3875d09de3ce4389808f0bae3c3a7d7c4d71f5d358e17c82669537073417f467b863a) (ReplayFast.packedGroup 6 0x151a0b2c56702c92f462338bd0853b0a7417f42f1838a0bc2910d1ef22a938de14b82de853b0a749104a8b800a2a2a370c005000602aa339cd891c6d02a63708019015117e62fc86730e31302e12182411815488e28c900085070cc415982270505488606391558c9e08e285ec22706620a0a723c3330d4245547238f7c9ea70c342768f52905b05a415d90bd1ef908164168204a43f066c647521d8632389a90dc33322a9486628d8e7e8edb0d0c3b64f499e963f7c72e8e531e9245ea563c65d158d485e0a48c64a42b1ad408052138636389a908c22715c1483e18d903ea41b07fc647520b8606092a904c27d023147de11991f6a40f0c0c6ab4b55a36a191c5aa52038d4e480a902c43109c53f1635386b11f89480e3589032a4031aec24e51ff838a0c2c39f51fd861e1c528fdc5310ace401a8fcc53b1d0547de1699086a39b003c67e5069819e092a713c33b23991a3e713868e95e30c84834415382a62bc27e4c32105fd35de7e48d768d1b0fb482945698ad21a32570c30d15c23e928face93223147ce00b8011015147c634c84a50dd147be00a800f0159471635691c4a3db0fb427151eb89ee138c1f9845e961719845854f55865e3d528ddc03701bd2bc604b81ec95bb0d048d84ad18ca210cc11c4209867a0c641044ab595a22ae48dd8ab495a32b448dd8adc95a32bc415a8ad0a3d308d415248fb82ea0d0c47d4d9b865a366a8f3c4350ca540be113902ea3cb2dbc05d8bbea3c71fc43945135a26a06e2817c2b1205d47861838d56a3bf08dc17f51dd8606470a8aac50922a9476e33a8d96964735dc6b780cf164547667d291d79b521b7a8eac35923a736447d247f1862a20a44188b110fe1474609f81410375473e19f82e106c547361688362a07f13e481f4ae181ae2b828e5c153012e07c28e4c319235d471e11982a6a38b12e473f423f902e1d6c1868d77047e35ba5abcb57102d470e19682bf06ad470613e9034a37f17c438b51bd8f6220947c451bb85620ae45654add857e2b728dcc80b224713ec89151b78b7618fa8dac6470d8d46ce19e91b185b60d8a891c5f70ce61c5a3e1c3472245039e27d80e70e36179c2fb87c2a35f0cec1678362a35b035c330824aa35719d438b4a8b800602b2519c345146508f66d08a8a83b708f40ed51a9868605d416791a90ede20bc81a8fe90d26180480251a9859e0ce4288904f0232026c07491a7a34e3d12591c6551645469e17e908696230c5458851a5864e420a13dc21104f5468e32a8704a34307246ce919f83de464e01c918b8ac2058a86bc2350cd620527a3c55d08bd1db63b388251e8e0bf43b6420983922c8441487690ed9081610482ed040942b66c98da31f1142762eb8402a08746042708e209fe71d944118d929ee30cdc7b84df19be2364a7eacd7718d63f261238d6e9f4b0c3427680d702193e6627780d71fa93dbe193835696430c54277875d1ace2c823b6c3390ed93db6198909c9e0b197c88b4da78cba445a5aac5310d112c8679c8da70e252c762778f6d1f492c4e0208f0496231d746b38d77048a35ba141c0ef0a160a0c7cc811895fb3ce4047840295c336ec1254ad989de3dba557c6790a8d2a362778315155e3ce2530c1f303de00e478b47378e6e2b6457047378e6e2c8434c8b128e6f1a5c3508b108a7b2c743d842518c3a42b209bc3270d2e14347fe835a810704cc041833d026e0c7c6d0812d151604dc18f8a8d0a7a462c86b82d505ae04dc50e868104a2287c5308597177e33445aa8e330c0a3362128d0d7026e1a04128853d23160b54164813900761cdc3d7904307c22bf239bd0d705aa14f409c825f0e6d094609b831f04a22a3627d871a84a314f404190d7067a0b541648a8d23160b5c09b8a1d0d02287c530859704a2410c66842519fe614f486b82d523160b2416b813701060cf45468a6104a21a0412f8fc91c6631827f9c53d2316435c16482d505ae04dc50e8083067a2a3450f8a610b2e0c7c12887c10d0219bc03a80590dc233442be8fc894c3461c5304fc98106435c16b812d0592098410e811f143e3f247f9812d01060cf409b831f1b4213ec8c94fc98d92288c7e489dea33b000c070519b84d600f413451998c5a32aa8cbc7450ed5465601881b8a32704946c480bca3231b24680518f8a220ce408c504f8672413a8c6d0750259462e09b9189863e3eea8c2c38701ba37428bdc4f7080e138422f4afd88422bf2258ca1f141212c44fe514d9b22420a876c39507c53dee32a8f7a963715842ae826c826f45ec09b82c90265093e2088cc2844b0cb428683571aa63d6209bc1370265075e1848d56826f45ec1af82d705aa020c09690ed05fa093c128824d03ae41d48a68219023e029c510853d19b630346328b1b191e30e401481370aae197402780bf044a1cde8b58992844b04e403a8bbf006a32e41b2837d0f7e024439b41d7944245ec876824d044a14f44d48c650626425c06c89df14461d6c0eb83330eb143b6510917b06c20b541af80830a7a26a48c290ed230f024c5df50ed951a00dc87651858a7a26a432a9116a30712dc215918186fe374207cc0f91f952bf620d8afca2ff050c0a0821a9abb3fa419c85111ab945f610f821b00be33f20bcc179043945ee86b8132a2f3180439151558d421caa893c33d14a5435e18b91490105)) (q (ReplayFast.packedGroup 6 0x31ac32c85d91e461efc39c86030c4233ea062ca6f156e2b3c1598cf119fe31ac56a824715ce304c63884f708ae101c06291ba96b727a411d85490d262bac5a789d90d6a1abc11689fb140a19ec196850913461c9c2ed88291ace41325a7c2b713192bae6708cf918d6176c016903c950344346a74a79894241da52dc32d0a123ff491c42c78b5616c44ff86f50de216ac2af8a5b1a1a0b1c53c8a15094e282c6318a1c94f3128c50a42c78b5616cc0a782c7132a1ad44f882b713c1296e2d985ab14b60ea44ca85ab029e0b1c4f882b713c21bc437b85b10ac22d3c35a822d04d229e466142c795021bc437b855f0dea16c42d5814f19e22bac1638af315ab44ec67f4a818dee16c42af86f515010b1e37a855f169e40ac37886f70ac216c42d585b322460b1c6788ce1061209b40678b6115aa3dbc6c88e6495ab2d6c56a86b515f12d861d483bf19d22dec02d807a96b72d6c51486af13c12d6e349832d0a120d525a7c5ab139e16c42d589ff0b56053c4f886f50dee16c42af8b4f057a2a06678857f150233825a7c5b30b562652540c3a9077e2dec76c8ce894f30bcc17a8ec510120a8a163c5ab144d053e2ad85ab0de249840a78a27058e1bc42ad814f24c22492163c6f50de216c42ad85b3058e053c53c806b15021bdc2d885610b56157c2d982c70de2156c0a78a7900d62d84930807d1b562dec5a78605145d2d3e5c18b4f075206445c78ddb16b52d86356807d1ee631f45b04a79a4c2280a0a7c6f50de21bdc2d885610abe16cc163814f00fa317c53c843b175232040ce8cfe829f053c2af855b0b561bc437a8a0b18e2293253cca79170d34d63ae8e6498fb0ea45ca4c77867242da638c4e109b6115a631c4f108ae2e6e26e8526950301f45cd4a5f833a318a0a7c2c70b66156c2b085b10dee053c52f807d1749053e37b86f10a9216c42b0855b0abe16cc1638a5b0bb601f452e8a81121e176c0358b8716a22dec5d4802d0876090c0a74a818bb6268a53fd1d913f129e6638819d19c1053e0a7837c94bf31f40ce8cf894b71bd466442c78abe156c37a9265058d24b6007919c86ef0c648a042c78dea1bc437b85b10ac216ac2ad855f0b66499c2a486d106ee0b1c496924d0da20d446a285db125a296c52ec3191ed1296e52d8a5d094e13dc7b58a5e925b29b449642c79a1a34d46df8d0d0cca33c463b8351005a0b1c0a643778dea1bc437b85b10ac216ac2af85b324ce0d442a486d114e62a0453f8d0d1e4a29e41bb8c771a6a33c433292689e4b29cc5408a7f1a1a10e46dfcc771a6a33c40168f251b7e0df253fc4ad094e29e49318a7e9a8b351467c8c7d1a2a090c0169269858e3c92933c5b30de2156c9308998a4cb13cc7438526a4c713dc7b5526186361c626b4c4f1096a35a2848c31d02a2424292fc08f213949767328e9302311b5e89286d706ad496e4069124a4b30c242ed8fa122e939762f88e5ca373397479b85e72371495e18d8fbaa4ab0d2c397525386a248a2928c5810735493e2f38f20a47b0ce47c451e789fe12a429043c1861a04321dbd23d07820edc6594a318a1628c24adc30712b517e619085f8a1a30cc486840b3805202ca7edc23723cd1eb61858fda8dab0ccc3d646a38daa1a8a7f5c0651fd53b2e1838eca9c0f140c7038520a49b12b44c64b7d96fa0eec5cb4e6f896639ba925c26908aa099a924c3130e21491e188810ea48b0c9417f524385e60a9a4adc31112b53b2e765810ea477157c91d4e318a0a38c2115c09d0455490603283a0801b003400180988e9f1d3c48c523f9bb2124a91eccb7075a32f2858cb6716c20eac5b14e1589c2136c22d4ca585f20bcc1344a8f827e32924adc315151d25668588918885f10bc70a4815846220524a2c95912b638144a2523b80760e22652c14303dd317e6528b65033a317a91cc309148948de79484028e9f129c48e40f18e9e03c287cd0f90a761a1a91ac55d0ac209a2919c55f071148c619690a0a45f0cec19e8dca8e3f0c7c80e871ea45b13ec1ff515d845e08c48ae4c55827e3152858c4b312453cee1168347054538561178e149dcb159c79d4e2b86560d6240ac67110290996781845904ca115a648ce2b1245319e136826b063a058262ac1410371314e17c82f304dd2d2e1798266969348b425484af140d095e12b90b0968b08b4772419b9312265c15c898a83332d2c0cc819b032a06845a241999696068c0cc8b4483372d240cd8c5296972d2c62a8191033a2d1262acc9103262dd25a5cc6718aa065c5a5522d942e1284506522b85fa0bdc1374c87a456320c64381a316a548ae9158b6703322d7a915c19b032e329a914c51f0265489e2b08deea1ef368487b82fe9aeb35d41ad52258a7614c434350a1861242848924d8fa0de0c246c74f7d865e3df2637cc6f142e129c500511184d6191c8959110a413248c15c8914a3570c14184892ea193003486450699f4a3a4c7b64115866a0452557c66b155d35b61968d6d1f1108f61a6823c9cbb13e48d54789853a049a101c1c5040509fe7818fdf1cba100a0fdc66115c104563b387970eb204540fd827e8c0f181c2888227066647fc0e288290ed21e226d1cda30e251e263c4872b2412080a6b2c65520d12c2e1848d64959b15ac3444ac7958e2c2c5664ac78cbe2b1a8f9c2cf05aa08e2054d1f30152) (ReplayFast.packedGroup 6 0x156686e901681c7161438e85cd01c510f6357810686f7156421e837aa15701841ce50958b9a161c2a3508f898e16dc381508589ca148283fc11b000339940008f38a0f716e431e4dc58a263712836c6cb168a1b12005c00b23711c7e005871ea083002c87b4aaf80162aba811c00b204540f600592029f8b002c7e240e78016039a128c00b04a102f600580bca067002c87a4eef80163bba63cc00b18f140ae00590aa9f8f002c7e35029801641ea405c00b101540860059084a03f002c820428780160a1a80ec00b20d9403e00590949ffb002c8474ffb801640a27e7c00b203d078e00581e29f6f002c8194e418016407224dc00b09351b9600586e499f3002c720467f801619fa3f2c00b0fc9038e00580e28a8f002c2a3401d80160072078c1b3244d01be18b8cf8808f011c05f80f100dd3ed628c86ad0e593b7602d8edc8e87139c28187429de300dc72841859de20a9c0c2406f803e01ba7c7c7bb1ed70ac47b74f69803603fa792c583035e4512351c589042a18a2016c02d0d453c8e0188e2e9e3f3fec3ce8ac288af10ac25a84569bc7002c0f981ef010a378a78cc2fd05ee099a0eec14903b93c464c58997057e261a77bc00b0ace4102738c0071ce1356e7b88d5b1c393a36161835a9c7b0c1c39247b989d241fc3dc887a8a9b145439640278a9a009a43dc30710f536fe1a387329a77165c69d48ff867623fa6d1c5031f6532a65eb920d19b130d619e8db294bf12bc70248ff85923c7a45fcca914be2da2443c1a3033e2d42407c80f110e06448a7488f8b6e1c223a1c7430e25221e6418195194d0dce16d913e80330c5c61a400b8032002a1b8d1d71ea50db66d18fe880170dc41b6800b093e223c443837309f648b420085fd011e140445f4373911e221c1b9841d11fd22fe27485210fd21d740878311083a22fa6c8c32906b12ace8598362911f2acc005c00b110e006420e888e80270c5c0094d898662361e0778e0e8c071bd479b40198032180a6b1c34d0441353e18b82d7228135262dd80769a8b13dc22f4a578592295a67dc767045533e66b1836299e313b43308d86998f0c842f98718803313ec00c4c7f9f4a31f67c7844498bf13e42f98ff098bb17cc83946ef9f1a1bba5c1c32d170530d61648ef696b70c5c5ad4b8f89f617723e8c65d0fa12e0e18191bd23851f4618487d096c336440864b5b845a0b24135489b86760a8a3a6c2d902a209b2301c37311350dbe0d5818a80270b5c1b1400b8016004c1b7401986e20db4807400b8e9a13d4005837106da006430184010bfa0262577c4f510eb1454293484d8a2a3b9a3a6c84d0e9a23fa426c74d084221321b7c36f10e901160228cba95db144c24a4aeb997e31740ec8bbc95cf0cf471e4add89ea2b56289852694eb1464271460389e640821b7c36f06da180a1b9c37314ea0e9c1b78cc2959f0e9c5ca4ac5877a0ecc6844abd845a0c747da4ab786322b723d1c3170f452ace29185251b11004e1b7801300160db41ef83dd0b7601d253bc0df08b929d61b68cb894e3033c732437390ea0dcc6b3904d06da1d7492f8f3886e71fa43a68373093e13bc44388958a0214821b9c74d06e521ee196835686e70dcc443474d89e61d321b9c36d0a020dcc3f4875d1ace3ce492f904c86e722541b9887a912b13bc290836d06de0f742578895083a16dc4474a4d8caa033c0b6474d86e20db481084010b3b175c1bec08f21950dce1b8836d06e613dc22b8a4d080219542eb808f15190de637e8688851b11041be4289805e439a022ccc708d630d2010c3c70a9a00841bc874d0089009e01383bb0b3901b61468288808b011405c83c700d90ede1db90b086f700b41bd41b189ea06c2537c6b109251f2602986430aee1f243334a6b8b1218a212ec03d04b9298e02d8f1091cf163436248e59bfe3a3246fc9d9057227a246ec4831e7d200e2c2862883630c6c38d41a7836201f203cc0590066069c03c47a385ae452208ac32b0606089c1a981150f611e862fa863a8e730c7c27a8fce8e4b0ae47b7452986821cc2162c31d1af22a6c311414f848609d416287a1029e189c294414f8f461e844018627029d19668ab819703222d42301ccc919860ea465c452d87da1012203c191191d0b1e37b8cb0829f199c2968f18818b03142af86f519720ee466440c5829e16c406282c722462bb2163c0c50b6616c4163912314e90b1e37b85b10ab6031432c82c722462b0a163cfbd14050316163814f0b66157c2ad85ab0ac216c42a486f70de215fc37a8b5b018a101c3018a6315d60adc5594603880e1bd42bf86f10dee16c42b085ab0ab6157c2d9814f058e2d6c062860314d60ac46708cf918d6176c0a54603858e1bd42bf86f10dee16c42b085ab0ab6157c2d9814f16b619640624407858e1bd42bf86f10dee16c42b085ab0ab6157c2d9814f16b6031434986b50d5e101c3018a770cb30af465846038d261bc437b85490b6215842ad855f0b660b1c37a857f0b56053c5ad80c50d6a1abc2038309065a237453888e511ce0af47db8ce119fe33e463587b10cb217644128f230e4a1efc301873891bb1bd42bf86f10dee16c42b085ab0ab6157c2d9814f058e2d6c062869314b5101e5628a5b1579031655b80c50d5e14cc2a4840715de36ac3028c7f04863522203caef11be23746708cff19f2)))) (q (q (q (ReplayFast.packedGroup 6 0x32340b4885c910715141218341067614fc3638841067e050444188a9915222ac6168c30915709f48588c82915332bc8588c36910700447b4484184860cec4324407828204fc632840719610c96121833f10a20c94121834111390c9612188a904860cec4418865064a210443048838282090c2888829064a1da408d809b064a220c39448a9867a2172441c6011951210611391ff10b120f6314863a8e3b112475045bd85aa4742121c143028a090c18d82fe8487231c2de8da104861c7445e8317107a2304072841d117520f646183170a6e1514368926f0d1220f238ec841062e230c29b85450e3a1a24938883c8e3b16e42db871c9083050409f9202907b0c5c459813f02da33fc64080cf18151c76004801100f5090e121871d177e04fc0ec8c648e3b002400b80988b7b090c6d0836118aa050409f85bd22d622a22decc550012005c42b871d013216f238ec141027e076438e45bd828204fc5da8b2703262eca211c4231202234c33088ec884716f4466865d11a1090e6d0824308451fc609f8c6488470c5c211836110c221040c78009027e20f476b81490fe2210c1598c6a90830c5c211836110c204fc0a0883d02921c765a38c5b032e31422ffcc5b16be064c64145bd8cbe1994475442390ae0c5c29b854506c216f421186888b7b108c4208cda884747442de85b901ca21c444184231115090e6d08cd50012005c04c8317028204fc2ff836118aa1c745d98bb51772064445588b104862a3238ecc55028204fc38e80bb16be2d1c0c88b528bff0d842ff8009002201d22ffc5430a6e17fc00480111a924742424c143028a0c6417f48419092212c32f8840951f17f41908a8e9673035c4304121863217d454741158282004400d81450202446c08240e590c2039459c8115055e002400d80df024221dc27883090a7e004409f835b0f661d746b38b231e7235dc43f808f23ae21c46f3838d18e90396072889696730454570c86b06be231e1b08da091370ac41ad4245918e0d6208ac861048a04a444d81150282004400d8145067648543f84115827e219408a82b30632316c0a48858848b039412288969137226c42b424590c20c3c122886b11162b846ab889c95c30c3c09f843d15aa21943d98f6a95ab359c3ae830f15a90916122886a918f49a43d8424590c204fc570889d0a2a10f48048245064e0ca44634ae1861e48e43d9875d1ace2b565888fd4848b0c3c28a843d048a1d743d9835305622192122cfa5048a3b9a44dc1410012004409f913523a11fc60a081451135116e32a824a874313c456a434f89e2130c293412181ca21848ec889681cb04842638009002201dc1a7853f097a0e8426185370712006c072886110e2035c22d83b3077a305222dcb3b074e2ce21a7c121048b130c43b412190c2002400d80df048a0d3c43b812101ae044c0088017106e3e943ad87670156116c04f83210baa2eb222dc143028a491485b434f89ea19d413bcb9b08b5091627a88510a2e149a090c009002e2bc404c41159b422fcc43582450036002493a80df0022048444e834d069603fc428885d04ee21dc1a7887f01de04521a7c519238909de0a080d720d230045fb887f04fa1ab4608412197e621ac11382450282048442e834910a209dc44b903f10ee2b8432a8f9b025d09de2888327061a1fc482491c1192904863908bf303f20d3c09082450036002493a80df04ee225c122801b001249d406f903f16ad2fce122801b001249d406f80111b420cfc19e834101fe217444e8277112e483c5abc87701ae301a13bc30d044e050409f8c13192a31ac621824704fa2d5c6b74245803649d4008824501fe09dc19f8da084ef2184158886a848b49d412288610036002406f8141027e0acc42b8bfd17ea2fcc13b824317f649e45fc4bfd8566215c0a0813f04ea09e45fe8c05048649e46014245a4ea050409f824504ea21841208c58848b49d40a0813f048a30941208860848b04fc93b82b3048a090442b8c29185649e637891d0a4ef218493ac0090036051409f826904ce19f407052738a7e05042a2814505460aa41a386c4a4e32304937c8b30cbe230a936c89110c2197c44b526b8a2a4022934c767216d485690a82a4a4cf0bcc151471d812622a22eac09310b1136e2f084db0e66135c26f871d05ee175226dc2f305f61c7426d85d488a740ac229510d8d7a4432931c2b12421186e30d8734a4bf160474d524f82ea37e2926c41d083e2482916c21f203e0862913c7af186948360418954a2ff087c8bf80bca40706ec40788a89ae303bc15a8699066235c27c8c4a51f21412682481189f9708b47e551d789e20dfc3ca84c109c211628e1c38d0956346a8dec4eb0ea146ee195910b045546e60e8924ea33b1aac30f92549ac337dc6b08e1ca2af038c3985151886603dc24b514f8d7a1adc2a347239f12354c43d440b8816103c3a888290e4545168a880071c5d3e861848fa106b13bde0e482191b3a3bdc0f645298a2a14a289dc30716c221ea591c75d1ace2c8a69ac0cf1a69443628c872c9aff1d746b38e651afe1c4263ecc7d021943de18f871aa0a3145427a873101c61cca63fc4ed01ae31fa0b9c01f032601248288172a1eb079c0f482fea1cf15fc3278546a1bb145431250b184f209d46464c2d986e09dc61646af8e36135c3988da11015) (ReplayFast.packedGroup 6 0x2400d80e5059a037a072c02900a7005c0c782dd00a3098411d86d1055e005c0c78141002204fc6328c8f0fe245ac1638cdb0aae1c0476183d907a6337466483a51972330c21d87c88053005c0c781410012004409f8c0d18ca1fc4203916b0052014436886fd0dee1c0466d8cdd1992091c21f85570c86199c40287c500f60e941ec8e811971014600b8141027e45ac20387f1191e31940c7853f0a6e004400d85c51d520e941ed83d319723324661837b00a615ec3df87c700a20e4c2bb8c3908c614ac66e4017802e03942de831910920d7c89f40e58266005e00b8a8f0b7902a62898dce802f16f400b81211209005e42b8141027e02a400b81b8815302a400bc01715c102a607288570a7e14dc0a0813f037616fc1ed83d901ca14fc29b8857028204fc0dd85bf074a02a429b85450d1216f40ea8009003629dc21140a981ca14fc29b8857028204fc0dd85bf074a16f40ea85430a8a005c4358129224e02a42ea8bc902962f3a072c8570b7a050c00d814501ca213c7c182671b1a19f488046cd866e1b322eac8451076028c41f44238a6e151434480090036037c09f85d508462ffc0a58c188487050c09f8eb904852a6662b8a991936064c5ce4a99834206545ac4a8d8f7648e2540c4ef1f41196632c85fe920f144c25e8ee6920b005c43548c989e22322480c6011f2523d632f90a091e7027c58547d185861f42476c31d168923ae7b0923c91b710ac25a8496807b3c0c01e845c91b31ebc91f41879f2e061c39648d78c7a173431f48d5814e029400e902323ed234e2dc829f837e00cc0dd4299853e0a6417f48d18ada097211ac6a9046a0a9a467c4df09ba38847cf9180919b15742ad871691931304293425f84be3c5a463c00700060412462c3131aea1c4a461c32d0a06478a45cc1f11626100a140c32f050122ce19888b2851b035c678402b80560a321bcc55d06f122de0a290e6916b12d46e248a98a364542451c3192291186e1a5861a88af13c422b489d85f63bba44bc5e9215122468449028905b0cbc41646d58a121b52445c303205d21fe2ad91fa826f0ae409b41fd865e07f242ec51910b9218628c831b06822182432c2350ca521868ab8e1090bb453c398476d8eda1ec242cc341044121461a582fe909f0b6407247f182821fc4647819519a12126424824290970ac4113920a908f0c8462e48458142027c4514843860e2a0241bc141002204fc758916a9067098416f46ff86860ab2133c145027e0c741334325856e0d5a00bc0090036005c19284b501c21bfc2ea84bd096a108c29b85450d0e308a37fc89709de005c19284b5097a20dc15785370a8a1a1c00d800901c21bfc24f88431122363c32e832b065a496c3498832908713bc45b8559108920de29b80090036151409f80e1221d20ce4288f3711391c8e32a88a88de33fbc2934325802e144c773413589da1d22076d1f5212d005e192889709de005c07686f1112204d415f8861063a2164391888b212620da391d26b10ba354441b4135912e0c9400b80ed0de213bc09a926d063a21642ac8836826b35d46b740ed803600440808307026a2244419887f10a20cac28588430e4640e46c7904904761ec43d980eb01da1d9c3ae907e9087224415782b924e62192391c4ef060e1c8c411926d0e211c8e18387bb2072214237fc145027e3afa367c4f10a4d0c9600b851501ca002400d813f0d9e0bcc398884d0986038419246cf81ca145477392750012006c0a2813f09861bfc82a43258df21bcc1364223885231fa0ffc2cb249d005e44b889d064a039400b82af027e13bc91892390caa1ecc69a826c822b09a45268266802f0c94072853f028215140a281150d261b3c166927505e60a8c00b890709de039493a831d118a156442740178036004408080e524ea0c7409f872311ea1424461813f01ca1c8c1969275063a0bcc0a080090286005c4218099176e420c08f87b1175e2094395860103fe088c46448438126212a391c32d060e13bc3914115864a039408a831d112e039444e832d108d045619280e5022a21fc45c8897065a0c1c27783570f6220947ad88b50e92210a45cc90711b6231442788ad864e453484b4847860e051409f84ef117643bc89d472391763dec89d411582820b3408a4325864a22442a2853f0d8a050439182af022b04541544723913a0cb4423872311e9211e44e832d060e051409f84ef115a22ec89d86550cbe033c467826f063a22e42ac8846915b0cb43914325860e051409f8325120e236c48288cd064e38f445d87b30caa197c3ae88d51cca033c137831d118a425c4274325865a0c9443d87b1104a231c7c48f6511ad0c9644882af05720b0c19288ac919b236c15c8904918f23cc7ad88d8918313ac32e84a524b522f66e191e691772a641ab48b381de3e42458c4fb237d22ae2579084874312d41d048a9819e35a2441c5f10c7d16f62de883690ef024c08448718dd23e341ad484187be06dc1ee46f1869a36822eacb3910ed16f60048017013217545df4325864a474443885bb106e1084445432598aa002400883a500ed090e121833f06760c9444182f3028a04fc16b826904ce22ac420814111521bc42de880f10ad22ae0088dd49107090c1a0889d0a8a090c1a0833b0a7e1b1c4208325067a220c16a885711561a5c44848ab8282)) (q (ReplayFast.packedGroup 6 0x13e402887168e0b2214274836b06d2140c26a46af9b9e0e8c0308c6c8cef1c142d588650051178621187050b56435c01445dd8bba3ef418f867709b2135c2f585e10d5e096417c86530e5a185c0a1436786ce23f2353c6b10d4e00a2565c1cf080d2b1e164912690af0dac1b48856955f10c487d4a8f844e0ad40fd44db8c26136a3e4d0af0856147463687c9092d2a36360861a94ef0cac6c74a358a36051409348e39b16212a3b6c76d22e91f2e47188788e8f214c28187270f961a4c4338747243112a62548880920b21e4257889291f3227c43c885911c7128444048c58bb6231246dc17d0051232e30b910c914f1464215834d028a42bc09392190f93127425b8f3285df0d3436082ee8e8f03f4429441591ee216447143678d5a146411088f906ce0da48048fb51e6e232c3e48601114e140405184150e8e046a442c221110923561b583690a023bd2450c505114122f627388bd1b71229601a8faa91430dac1b48ef490bb104c827485b87da00a242bce6509de38d2391cd670eba39943918d6e909f144c46d446f9c1a11ba41ccf1510c51f6e01d8d5e844320e4110841b10e51f662c58e668f930ca419588a48ee300d402d807688870dac1b4850d0ee10d966c982bf1ae9088611088530a2e110c1b2875189ea149a1b2c3651131110e1b2884f093e131c25d84c111261d44196844311011d46110836b1132227c43c8853069a14dc18f886309fb198463f444386d60d9c28486950fb23e221b2c4430982131c24f884f10f20d9444944439072213c22184ef0f920cb43a487db0b6e213c196822106d60da477384fd0a2e1d4445088291f9a3bf23edc84f03ae22323e4c4f310ad1b3e116913288871b3c1d084428d9f213c41c889310f241bc32e91d91046445c431885b0f7637dc71e87da8887110c42786cf112621741b288788d9f145c367437d86fe1f2432a90f318e2175c1be8e2091230ae46c7486b811e410a430c6550e26175c879484f90da04a422146d78cba38ea221c853044308842218aef0dae227a3edc85f0f56219a36bc6d710720884578833910b642dc3b4875d21011b5e11084f50886149c26f84dd10f22bc471291810ffe388221fc3092071088628788990dae10fc19583090fb6442c21f832b0232088444984ef109d1f6e44c86d7113e10fc27787da844310f4110886701de220221fc86110da20e4287831509d60dac1b491bd0f521da43ad88170456399480b8f3910be10fc42d808f0e2a175c6de486190f213c42218857067214441b58369107213bc67590b690bb22042528878909f0c241b583690f521ec440b90390dc644923b8cf5d1f151b5e36b877111010d961b2836b0cba13ac71d906e8fb70dac1b48a8d09a91dc628984431dcd0886110834b109e217a36bc4430dae22643b884eb10f20dfc3ed485790ea227a3edc3651a191dc6285844306d60d9c1b484d50fb61e9c3b887d7105e20847b6846d10ce1a4c42b888d0b6e423c384865505a244944364857887a3ee444f46d791262264277850b06d60d9c1b487510f4e1ecc3ea882108da1a4c34a889f0a5221b4184832b0dad110e24f84c709761304440889310f222cc433850b06d60d9c42b846d0faa13b422148578d261a54083889e8f9b0d1c29b444386d20dac8de889909ea1f341b284430caa198487b8862909f213c287836b06d213bc3a8484f8ed23872424c51b1f012116050809f146905ce13e8172907f079412b483b817a049a41bc1c905ea08cc0f78d9d0072007212ac2551e21202e0e4824321a62982402c32f1b6d1fc60a88e4c8fdb0c648d847e586d20dac3a847c989ee05b46b780cf1042454c6ee47c78b6e0f923dfc2b9056a271a38fc9d1056227ca37ecac715962c243328b1e8cff0cec843900b02ea0bf43499179043519ce2fa8dbc8ccf17cc31d42ab918e0aaa2eac46908ca30ea2e7d20d157d16f6589867d1e5115ee61d8c4108ca30f22bbc9c901ae27e22abc5630b9e00a2004c00911a9151e00488608a8b002442e44538012114a2a1c009212914fe004914e81c70024071453780124142295c0091bc5002e004800a8937002438f443b801219ca211c009155d101e004902287a7002481e439380123f12073c00901cd09460048250817b002405e437b801231e2163c0092055099e0048fc684bf002444842598012202a123c0092041090e004901c83c70024807414b80123ff20a2c0091ff5050e0048fce828300240f1413f80123eda090c0091c810396004849a80a700243f64051801219fa016c0090fc900a60048546803b002400e401ba1ea058200bc04f1d210046020825e801300241218017031e20da004c017031e14fc29b8141028604fc01480110242002417282e304b21fc48b582911d4617141ed83d3051e1262004c1210052002400d805101bd00460728029002e063c29f85370282050c008801b0a8a04fc6e7812100a60b94171810104c209641398c65191e1fc48b58cc319b630e4836857b0b8a3aa466e83a507b632e4235802d1991014e090853f0022373c00b87f10052005c0c7853f0a6e050409f86fd0dee1c040a285c318ca323c8b580531986336c66e8cc9074a15ec1ec827308ca00b465c41458052005c0c78141002204fc2db8ec322d50486203801681cb005c2038029002e063c0a18ea50052) (ReplayFast.packedGroup 6 0x257a222c65d088916c636f8a108b4f169c2d8802890770d2441d48f584722a6a478cb7319c123be816889691d31b9404644bf893a12fc24b48e18866146c454849d097f12fc466cddb1e6636ca329c4310ca5229e15d8f7c913f199432e8a3e840b18441028f7090f30b5489f484795e2215a38bcb4914250c06121863a80a304ac42b8133114e1c5c02885171ef23eec18f8301123a27b4423887911922334196889f06a523364748a9690f321e448e471789ea145c29385f10e2e1bec31f405189ea145c2938f790be21c5c7dd82f705e63964398910311c2185c1b5864700a200a402984c9119a0ffc20183e107de04e4039809891d32c6456481fb1609238679b837b0de617ac73e46ff83021bfa453c8a7142907ee15f908103f61d741759046911b143c44648d586fe13041ef48a788422472450c4c115dd227e3d9875d134e4204503489986fe395a423ca17057e272a405c69310e1031e06382188c970c842f98cc70bf219a4405456b9b2e211c2b583210be2367401c81c90e8e0d2478b8fc920f2192c1218893912e00a212cc25924a9076e3c18303065207140ed91fe911b0c1485248858d4a0942440c64d019210da29ec53d1c7921f61818f8e90db36b411c460f962e2c5456d45cb8c1e182c2e547dda29620aa3a0c30d021d172e3ee85ca8a5f1d04297485fa2be1da242bc8571431066603e819890af24742a3885710be286c196886d134e21ce8ba90f10f6521b60ea84ef065a21f491c8fa121421ec42a8882510d9217e48e887324d6217a439c91d137221cc6fb87b30eba220484b89a691030d346fb87b10f0e0ca427780a10842285479b8e230c02185c10381c31102285c47a89cb063a1c12440c7c710f3106c4fd48739ac225da436c50d1f161ca47e0860b0c1e172c32187dc90cf14346cd47fb82a235622efc5df0fbb1fec3ee48638982141222ec2c71e6d002e22e83888003002c00047dd80161f72297c00b0a5d1d06005874090c3072c20348578a8e24744f6885710be49ac0948a1b12ee31dc3b4875d1e72425c0478673134d217e2108a1490af27b42a389b9123a04a44bb809d2209214e76a8100894318fc2eb8247094120e60068eaa8fe30b3c8d782f5210d1fb62638a9c8fcb13ac33291fc8f971e8c19e83190bea072433987ed233e18fa3a3c3490bea0c740e490891e1e435404b87468f8f13cc26388748f5313041be47a787ba162c860475786fe13143e34747848608048bf45478a8e284a39dc2271ef91c4e1bf84cb1c291c1686a906c8d5f0cfc0094547883e2472282c8610e2113e659087e889ab08b47bf412f859204ba259c601186912b62fa8e1a895316e43f88708894f16ac2f7863e8943468c38a445d800e10da08ac31d02a208b408a423f865a35547d940c7818e08fa221c2e505511056196830522590da67b38dc3115508fe031810482bb08fc8ff412f862e08b47bf812e807b05747a5803c84430c247ac8d530e49050616a912681a7002c32f804d1b2605b441080bf01a60d740798f390e761d5a097c769105240d48c7869301d223fa005c22106d212a44428501083a002c110888506d212cc4468873028204bc44c400b910a0884005890486d7162c35743698016224a1b3c53f114d0b9e0478eca825f2214274836b06d23bd424f8414801720e40978d6300162214280888509d20dac1b487cb1de9002e1738899001604ba173c2e706cd105618a888509d20dac1b487a910ae1d6c40b80cf1e7235bc389808f10b90d9e44284e906d60da444084ff1dea1ea442b849f094e1d6c067887310d63ce2173cd63025f04bc4294221910a13a446a412f910a13a445088850a0a13a41b58369088604bc18a84d50f4e1f943b288210fd235bc40082e70e0a2382097c443044204bc44288ef095e128448188f7082a10741b3444386d20dac44284e90a0a1e9c410845d088619546b7812f113111764428505025e033c42b8898888704bc221849f08ba0da41b5888509d214143d38821025e12b42eb904d06fe3a3c474842b094e23da256c88509d214141b4836b09aa1d94087808f093e2b7a173c36906d62214274850509aa1eec7154221825e221428282e709d20dac1b48909062a215c26a87a70fca2284067876510421fa424f810f1ade1c4c04786551002175c56f88f0825f12b41a88113044204ba256c4ad0e8e13e441c854710d920e6173889e8e8f221427488a102260884097870585ce221447c8904895b221438287cb095a044c4498221241e04ba382c88509d22282256c88509d22284254c4a911090b9e570874705ce483c5848443862a2262173c36b06d2221481388290a060b9c39386930e8e2b842748ef5093e1c143b288791f4a12b4431887305ae223c221888c85cf1d1c57087050eca2214274836b06d2140c77a82e706720cdc199885310be219c1688b0910f21f2c7d280fd0d6a20e2584c88509d21c143b2810f011e0434067874715c2140c1b583691dea127c3d38821241e22646b7871310bb19542eb8ade8e8f2214274836b06d2140c77a849f0e0a1d9481387e9120a224c8f384b3110221cc215874705ce043406791808e8f2214274836b06d2140c77a8893204e1fa48f38881120a127c3b488290e5221743a34ae190da22141b58369204e1ecc522c307148923f62d6863e8e5b))) (q (q (ReplayFast.packedGroup 6 0x39470f91af1c4e00640368dfd176a30d40968bad0a3620dc47b8dab08561b0c25f40e595e248a406f851f067a072420f831901ca2c7c33985f5025a025c04a8ab303de146c0a28a351076054c3e1816d124d054e18c833d06c61ac437c88e081cb48a406f851f0952039462c8bb518ae04b2072c51f025a147c91480df06320cf41b184a905c223a43fa8daf0392054c5688af1083e146c1c980bd23be039425fc689093a431446644a986320cf41b181c910b20b5c8d98ad1025a2fcc19e851b09521be425f47c38856146c05e82ff046e37a456691ea82db13a43df8923147e381449f816d12911bde28c87c30d823062372c4b71cfd139607e86c10f910e4e3df83190a02139429087e90eba28fc5908942821724f4051892a81bf037c20f80af1e7a2f5a06fcc0b24520c6419f836317ee042c06f86f6821748a419f8bf7249a0e4c28f851b0dee042c2fa8a8b063200643fe836305ae2acc3728061204a30b431d410b883e48a49268319067e0d8c1c982d712b2147c62c80190a36302c2158e110e62250462a8c51070a1a1427b81f108be023c06784e902161d74381c7e911291bde914924d067e2fdc28d8c0b024e03ec2fa8b08872748a418c833f06c6302c28f8bf70dee0e4c5d980df9516037a1c9d2290dee302c92684b707260c6419f836318860b8237bc41f2452302c274924d18be1bdc4ac87031c3e249c28185210fce1fa44128d671ee224c2381c41f0a3e48a49268c0b0dee25642748319067e0d8c62f82e11396249c28189330a42381c3f48d670c2224c237bc319067e0d8c28d842b10b212e416d893b0e0624e437b8ada927712e4215853b0a6229bc2c38b1892731c0c6f386f7092524c649c893b1fea24c2605c41f245249342748c79003232043df8c0b124e24cc70386010f4124ce1998932990348a4009841f067e302c4938911083e356c4854c7980fe107c638ca3f181931ae36c8d2e98bb028c49c4c0b8a3e04b4914924d10b231ac20f87bf0a3e0d0428c8e1118aa17bc18c914110b2387c170815b03e23174398890d1992133424285ad18da3b446054c6ba452493428f812d139714647088c591886272a62ec5191c3e061a62dcf1d1d9a0a4c24c41a183423192499c337126523de34588f71245316618c887892870f044a141738af205ca41bc5f50ce6025419e81c906321d1c05382ff106e473a036c1c900d9315e08f851b15e2228c19e81c906320b84559916321aa17a42fd81ed11f2417407280bd115210cc217849d072a13325dac8a3067a392457385891e5a2a7c09640e581ca30d4911912091d30b5418c81c902a636bc19e8e4915ce23a42c481a523be30a40144b57839245c40e48b57176931563098c3a98a3161418c91cf185a056c35b82618c2600a206fd0c52306098406f4c438bea46da4e5c319067e2fdc28d91af0e621adc35e87f322aa272c47c8a9b239630ec54285af147131060398c2b87060f82605cc8718563182361c6bb0d86302a51bc0a1013e28da61ec5af00512ace18c8ab298770d042a24c2d9b4a16147414c2b86be20fa614c1cd220d309685f8bd691d32b9c7f288e8983308541544c1182fe2b9a528c66114a1302e1458b4689af135c7434c0585fa03343724c0388c23bfc1364c018a321f0a5ffc3e307be157c7194bfb886241923efc07f0fbd2fe62158bfb17f201da5fec58b23692fee01a803108b12fe602b805b1f0121962188864975f392c24a4ac9813e25aa432c6bb10c928e60aa81bc897f1fd425f46b18632072471387a3067a2b4428d91b3095228e425686b09473146c19e8ae711b2049a358c7f5175e1252254c31903921e8c19e8ad10a3621645f987f5097e125435890eb1b56417c25481ef000e058a1b9c31906e523d604f80a114710e4e21585b70632389c42c851b067e2fdc564839311e92fde00a800723de28d247ac6370c5223d429984a8892f2fdc24b47038bea18dc3148533039a07cc0f7809702c5108e8cf81f2872717941c984230e0506566478cd1032a31925fbcf2709252fd647c8b1697e728cc3e04bc980be01540df4bb783920c647c38dbc976b3bfc0f64bb3946604b25d7cf33244d2eb608f812c96e70154767486d8c7a235c31447c1867a0c647248ae710da36b46d587c119f121b619e81c90c1a3924007886c96af45c47584b539bfa23e2568cad105fd2d1e54d802889531a9c8aa8a9a849309248fe42d985b212a259dc0b112e12ce61ee803507c52c7e28c9008963317d444b86370b4200a258bc31d1b052c2e26c90989613293c4744b05839a00a2570c1cd22052b7e18e907095b710ac24980651cfd2b261ca8a6e9157134c455449b89f6126a54ec65d214129368628a4d23052a5e21584b920612a3628c8a8c949f0e1c04b840292bb2f5c05c8b6e920b24fc48248b9812e472c45c4905920a2572474c8e9012a007251fd05b123521460e488509427482448b49cb8d6e272c11c8a9b0a7d272e29885350a6608e471448f5939623d473b49cb8a76150473b471f93961c7c4eb489f913e293a503d0530e65272e38f89e3057e27124dccef9120525061a685e50bde1512367c2cd0d9d242626c8f12920b2584332894091ef24fc66d47bf91ee246a38fc7bf0e3d240e11682ac91f317ec2f4802891d323a400e48f7895e248a272c4e709ca) (ReplayFast.packedGroup 6 0x50400c86c3031608ec4a5821d0706037c92b814109d21efc28085210fd21d746b3870f0c66100c047802f12ba24ba387c23b12961b0c31f85d7027e332421880df090a120c87d83e10caa04e43878c251249251620b8944925f3ce4923892e86cf10ac27b8a7507da0d9a06dc4b72306258406d801c8f7f107c3df4a79843236b46d585871139297e5f584111a39277601a8400811b073c0464961885646124afc41f124d252e0008ee292932b2479e44e794f213fc2318b490a42139c507471789d2285c38b8a1b1c0a2772495c96112be297c4a4404d809a046245dcf21005121e631d863d106b168409f482d827e353239fcbcb12dd177e18b85de8e33372c38c47138c2600a42d5863e8d5f165c34c82bb0dd90136026892b0219177e16a9140800300041c8c41f12210a7e0dd829f02c90006000841f12250da685c825684531fa453c41fd8d3207f2105c4f70eba359c7328f391ade4134067808f0caa175c202816989c21c4a000c5df245222ec34484ff01be1abc18b834d0a3e388c79b8879105a18042c2869306d6054c1bb870505923b340e1841f1922248c4928835122a243418a9077065e05a41b487e70fd21cfc64c87870eba08a41c8800104151c4e27b871308bd22ee92683170d5e3cdc71180190c2622ec4a58f371c46184c29f83170a3a0d34600836292970c5c3578f371c46006430988bb0a7e17b447e894a980313dc2e9842b0d0a0e148748ea308bd252e28f84cd0d62332245dc585069a22ea416c34d1c463cdc8298585039a1c12402c6991295102e205846c83fb1e5c3c382bb105a07f44024b7f8d2a248a4a3c6950d42251a400c9e31ec6276a3f0cf5b13ad177e92985df083e245c360d2572499177e274841f124e0cdc3088f71105220bc3ae8d670fc2249418a8711062a140427488011c0e246c24f841706fa24622a8c5510bbd177615c8b7e86cf0e1c1c2836682a717740a940f581ea10ba177c34d1466300417786c101fa240c1658ef8981717b431f4bf3883a28a25dac7a10c5215f431f4b7f8d322302550c02f1ca125965508f5712c92df635490d6955f1a8452d41e18bea45b2088c1110482078235fc6bf0d7204fc49c46379fbe3d0431b4a31865622520aec829104a057249cc4031bf60e1442d48cb87722df2397c2f51c150ee61dc83c3078a2dfa377c6fd19fd06160c282a283a71614014416d9d1a0b0c377415382a60c7c711816d0c2e074a0e0c30b038a0702396c5f109b63eec39682f30c2e1cbc2bf8634914f24e46f3479985ea499a39fc73f0f32229a3c6d01b05e61d2e7d7840300a61cc2134c4ed045a3bcc13480cf0caa31f20e8c1d11b690a36146874b155d08f618f823c8dab100c20283870c3f0fbc00e41db8eba076c08445398f1a395212cc34b2246096407382f50a7209448dc80288a7319a470442598a72187c12c449b8bee126a2d9ca311c1a43421c9c2f905fa08c491641c18c221b520b6c8cb0725054e26d816d1cc21afc0a941558b6605540e04aaf861a46b2425c84b1b763d4a425c0d70cc2212a3acc53f155d04f621484a509f904ee09d813d0eb12b260508ac89767142434a8fd11b823d9a475c65f061e23aa5d7c6a113c511162148444967710a47d48f6696471a5c4ee4b198a0e4032399c7330e623cc42c290530d9611e48164537863e14da15ece9304550ade15e82b71bd90af64c482bd138923864708f6c8b3b16743fd428185021ec419483249613199463f4add862a35fa56dc2b713c52b461638106959b1b8420442218a1a08824a1c94307352b2e6c389a495371b845db4a6f98aa3f9a4e5c2bd0606474c1a949b9860647524accb3b122d14f634b853c8ffb0b943fe82e2928742ac49c4941922e248c4938b83122524fe3048605138524ee4f580d7138d24e62c38ddb04391bbe2cb86ee8d2328b4161899a84ab3c4412a8691058227ca499c12912f524c60948980925702fc000489589de49623c5c65f057e12fa2bac6ad0a990b3616685748a5f03a442741d39e6e074c36542038f16080a229c655212105b626d816d0a62114a0a9c6b9058e050c0a944538c2e114a1c7c38f072214ba26ac1cf00390b3616684d483a7388c30990751e6e0d34323864f198e0bfc0e990b9112923d6721826c908f0bdc1b14253863a0d14166822d1f62466c1348a9b0cf6094c0a5884691c31dbc417921a91a70c7484f48cd894e0dea45dc70504f6074c44ad0c918d921863278850839706947c2415b82a20c7484f81cb068e08b454d815b02b20b1c20390af137231b2423c8611d8d0026169817511a600247a28acb234d1856302861481a7364c40b8767231e034c827467f859e19fa0bcc61902f104c642c8130906f0cb48ba47fd86863912361c6190d851f260d6863c84070cbc0b482028f8745dc00e47638ec6405a3b8c41f12491c6e2bb807f18191c665d784928d87168c31e46b19cde280425789f8821723d4085401b8ace006a131cc5b2251094e131825284ab0d4412a464ba23e192a344c0df108d0f361e687708aab015475841ff868607fa015c5550055102e286840a8d030c5459144bf860e22ea254c4c315b90e4e26d831f02da048426c87190bd6050c29f90fa82db0c7c090871a82a70c7c340871881cb0c1440c40dfa452037c18c833d06c6072420f851f15e2)) (q (ReplayFast.packedGroup 6 0x140c27485210fce209449289e505d23d6c34489ae8563140c27485210fd21fbc3dd87e7104a080c2d882b116221ee425784e70d110ac64fa89e505621ee21e0c2290a0a48a427485f90be613e427f8857085612e427b8add0e0500062828229245213a418684b305a21c2c28185210fd2000427c87430bae359c6b786550eba13a43a083c1019e023c8bd8e5315a9000627485030a421fa43ae8741011e0b4400083430a3e249417489af082e072415985fb0a761acc0c0922d175a0aa2385c2290a0a48a425984e90bf213e427f8857085612e427b903115ba38c438544f980021a2418c84f920ed12ce18684e9000212cc2f985030e8614842eb87e90eba359c3a08db9011e248c6de86c185d226b22f9c5f30d12080c4938a2d1e0a26c2259c4e900020d0c2fc85030a421f9c3f488250eba1d044928a2b011e024c4d7868905661f8c0c084b28bf3080c51745b1922e226c48a45058d8248a227fc20309fe249c17489b0882f08cc0964229845213a400084170a0614843f487ef0eba1eec186874107823e940478843147e1d0c58890970bae21ec4d28dbd127508ce1a181c9063236f417f8097012a08cc05e8c110039105e11484170a0a1d9441182030b6228ba114c5f90a0608a434484e90a421fa43ae83c11f4a28fc17489a4845317e4281822912360ba457889a48bf3080c40d92288a0b1a2427482030f12249a20bc203045228421c8d1831aca4312190c0b112fd00061c8841f064221fc77180010bf20cdc27486111ee2105c1868e0710522464926849f1ace141492b89248bf30c8443f8ee30bf20002421cfa5141d17e618684e9047628fc48d810d23b21d6c49288251b46495c4904321883e21fc771800110d617e41908ee3000221fc43588bd12be24945c191db12450c86771800110fe21ac1908843082a2692421c33701ae210a190c87f0a063b8c0008303047e080c7b8882910621d743dd8fa523ba283c5068321141521ae19b823b0c223dc42748e071052105c24f875d13d20f043a080cf10d624ea4afc689117b243c20a891690ff080c4af481ba4ae2fca114c2291f4917ce10185f28e17080c4c04679863a054484588f920e508a63ae8228895f0ba44d044a786562592101c203245110767a492168407107c101841d12410ace0e4831916a636f2101c4af1dc60dec83a913d1c46180479b86930566129c0008391083e24544868203121d12be92b8ee320ea000438588570cf2000420f84af124a201648d8a4d082e2462385c679117a1dc233cc41f1245082e10587688cd7036c48941e389720b6c2dc81e287a70c0433590c483c71c2c384881b0cf20f4c0f14789a02e3e9454a4763900a258a2f0c5e3048e37342f044c58b6e13141bf87a7111d1cfe91087888c9707143b142b3a0ea44f41bd851d1c32388c79b858505b621fc325420384060aca39dc73f12cd0bc605082f085670acc39d4a618b5e302a336c2f52485039e15382a905ea05f407341438cda050a47ec13f0c951c4e7b68e1d1365192e389863a8643192c19048c388522c22455c36b1e6d199e30b863c8bf3184446145f3945e22f451643218642447c2f98667198e17e48b6863f23f229842d08b048fbb089c45540498d421f7200fc01f00911b5627b86d491d30d0c802444589d61112132c2db11d100f6132803c8eb317b447e46b18a6a1d62258c6b1096107ee18381fa94a713ac54e40d3963a034a523c0cf24b91eb616081490f59238e4718f6a942f087c0c0889c926f3a3453948ab8566391a27ec6110c0a24da257cfa50eba1fa425788ab09f90a3611382b50519279e01d8fae8fbb1f747ad480d901a49224b2c327148d252e22490648ef348d42e2466f99d211ac680449b942e2c8c50d4121863e3f642f8849b0cde090c8dc9173024114ce19c853282df0cac19889d6809301240c9877902dd14ce19889e6893714c4299849a8c433534310494599462d8c0d18cbc81b7147c06d812c925f3f7463b89e692570fd431a45e5a0ca18fa12fc1c90ff6179412f48879bca3a6a403c48d190d20061d98d188fc313647ce47bf8df609b20d0ccd103422dba306cb6f243e334206dc51f01b6183416b81328e2f087410c857d11391c3e658888719a1183611d894b0692147c52981328a03267c7ad89b089cf1f844fb424f849e2f5a26acd33175e28b206dc0db0476252c92690750a3e04cc00c918908c61b2411d894b0a3e135440a830118de132c66444d589ce1f9c3f488251ace257c3b88f5b10010c06361813f11fa0c02217c4d50c1905de02c807480d305dc038806881bf123453c821c81bb055c8ca8f18818f0bf406340db8476252c28f9229249a41d406d801910ae389438b40dba45208ec4a5924d062e147c28d80df09ee45240a080190a020294053811f01b610bc05e80dd070e201c3428671048618f46f58def2049140627b8349153e03ec30681cf146a03741c388070d0a19c4121821d1c0218f206fd229249a08ec4a5907509d200643df80df083e251206fd24d0476252c9149075062e495c00c870f01be1efc3618a75199213a428085210fd2359c3ae83d5083e24bc04784030bae4134495896494eb0d2431e863f0422435409f470fa452493411d894b003205043df83490a3e2a7c07d860d039e28d438784cd114e297a387c23b1296) (ReplayFast.packedGroup 6 0x24644fc89e9066602d427682e6850b083c0b380e9055e1a4c15582850f3620ac502833322290d862bb8e6515850aae14989d883570a4c031820f0092059c07481ab0d260aac52185f315ad0aae15782850f3e1dbc4b983310a1e046214ec083055507de03d80491c020a4c03190ed0b1e163440081ab0a36124c26c851b0a4e1e220d5c0ff0192124c289878880f7012414981ab00f6236428d903a80f7018c0d581f700923b4c75984d900f607dc7008b39128d01ee03d802f13b9083e024829300c6146414e86d906de083a14ec51900c61fcc38c80c901fd083e024829d0a3238041a5836107c60f942488735041e1874358838119f10d8670080490e860a7411d83610b9d1d0e1d2870b9bb62002358c6b104b643521b0c5191dcd0a76024870b0a320a4c1a090cd06c24004398820f05391c2e024829305be358c28c806301fe03248088718855722143fd888b0e1501262468e010526059c07482af0556221c1f1886b0e861fe41558e01110e0f8c435829302ce03a415789d9140a04a4024805090d7380444383e3055621343c4474390d622140248742910f0a4c0d591468557380414983a5100206ac155444b80ea01f402d83dc80a7357c02983ed08951e461de8b628d8310a440b881d1f5a2c620bcc34902f21b02393c31923423bac2ad888687231fa43b1897907221f9a372c51b096e1b948628bfd10910e4619987630722151c8568b1487230ad45478227061a1a5c199876310fe143439388290f22359c1c88d930f1210945844b15961218ac25740d391d6034a538c655019e288a3a6c4ef060e0d6485087b30caa1d74538874c8fcb3e946d487e49623018472f4b098fb62c163dc8b01a4ae04ca3f5c30d060e1faa57fcbcd023e30c20b4c0cf02d11cfe39f82fe83b70c0c0ed46f781fa1bdc51941db8126076a57bc343059e2bdc17a836295ef2eb4167908695d312bc3b14a799946119c6184887a1c230d206fc88701bd29d653a8be1074e2f9253ac3bb07622f7a400ca75100229e45c44ae3964a2c545714ad59a8e29563168cd689d313a456a8a868f9329541dd83b11889165e3e4821a8583165c16086e683a308640e8821c95bb1fbc3b882c10f6d2b5638684e914f6199453346538ca63f6c0804ad3841e3b7a22bcf1f184500fe22b803f1ad12b165628acf959e2e1a318c6310c5a18bc69c4abf9d563c2255ec5a518792ae655c83b1074e344255ccd070776348a55acd2107763412556c68b00fe28fc4828c0e8333063c0cc4aab80d61dc254ec30716c2364254ac2cb15792a0e28984bd0ea129f651489bd1ab625ea2e8c5d1080929e653a83b1172d29d640083c3075e2e2a400c3c7078a2002536c3d118e5110e481844294d309bc11682e291db0b8c47682e494cb0adc72d89c68bab17546734a5987aa171a52acc4b074e311a3e8c4eb0fa118c66a186311a790db6277836c94a314c487c4325864e0c92503c51505f607240e68a071e6929061cd8f730b0e153251ec733058e3cd21aac32d06a9288e0ad922b11a5288627a90f6809b142c02649339f4a498c547875b0ece288450a90691265288625789f1144a21645148333025242dc4bd4a1f880e471c00e4a1d99aa18c46684a09940a10f450049fd9c263af429449ef898e1d42206c32b081914e63278e88849313bc124452181061d8a19ac5312185027619a809d0a724462273c52109cd277e64c8c2f08d6327a310cddf0c412736513892113c225ec42f8fdc80bf017c05549bb913e1f9c80c88bc93530c647ca4993900a1edc3b182bf12f3020c3f749658abe159431f49638a7e184c7114369a1b60da40de48eb89de23aa4afc3091f4525561ec80350711251e0d581768003000488446fd80021bf22e7c0010b9d247e0008ab491c7000487248cb800225e245ec0011351227e00089ba910b0004569487f8002282243bc001155521ae0008af69037000452a4805800227ba3fdc00115d11fbe00089cc8fd7000455c47e98002277a3f3c00114451f6e0008a1c8f73000451047b78002287a3c4c00113f91dc600089928edb000454147638002247a3a7c00115591d0e0008b008e83000457f473780022552385c001157d1c0e18888768a5f0ce4288872310521da481a81190d2614ba377d0c1072e0f7236ec06500ae0f8236cc6bd1c051b0612186b3913a087a340c6810d130d2c79a4681910a400a0d4c561035119ae2fa91ca8cc341d454543ab994e32841d58ca28bf317d43fd45f3a2b6463a2d8c5f11162135c3ed8fae8a43148451e865d1481148632f8a508a3f147c63586d919e61b7469f451f8caa1fac36c8d310dc633d2282cf8b10621eec841450389d620321dcc8cb07720f1c1de8d0a8a03000434586ee81772d7c05d8bb889ff02e45e644f996be0ef465040e58f6e0392274c4e914fa197c53244e98cba198453444238c66108a273c89f14b112ce18188e2895f0004536444589d6496220fc4eb1675105e196876c8783459c38840838002020a174c9470ec50ac600087368453129422240db8a1646ea000c0db083e19ac20f80010a0a1dc48ec8229100a215a114c49f08c61d3c1be891a840748444c440018452141400083c10a0613a429087e70fd220943ae8d6705620ba427c8db90406215c27b86810d82248a101c2031eb614047ab891485d3))))) (q (q (q (ReplayFast.packedGroup 6 0x3463c4812912e608ec06d8e1f01a21d6c50289ff00fe1e242bb8a01022a1a2c22b4115904a3fa47fb81b12036158c2df862f1841036e1d0878881a31d94411878901a2036c09a81670a2612d4215811503b70b4435a84970e11059e06d870d0f121d6c3b38857025225cc48c9119136e49ac63b8a04826b036c3c4823b0ebe1f3c2bb813509de27e44fd86650fca10a411185d7088e127c1ba9264826b1e2448380db0eca208c08acd931401036e92b8a0281a3034406d82851405036e06889d9044e0c3411d875f0f261e2450082b5151e036c2bb845b15e9036e50080d113b21e243ad879724ae04a41d08a4b1ae22bea068c9d90f121d6c3cb870d01a2280454789f902520e844b98d7110ad034638689d90f121d6c0948767120e215c7b6897281230454502813514060244500837b0652036c18383590f661e2452981670e460d4409580db059a0dec194830706b2024450087b31ace35bc529875d1e72023c73280cf209a175c3c481670caa18ac068885c82cf10844a940d1869a13cc28a84c922f60e1420283ed147902463c480db059a0dec1948135087a18ac42684c309e6276418383590f621d9c1a884bd00a23db43d98d670eba145448c886f1406059c4b989f91e7239946b7904d1346388c06a80d10cae110452090b51d6e3cc404886630bb20e3c684800b11dd04d63c480db059a04d4315835103b628041bd8329060e0d643da8745093e04ac1a68f371c4614dc34985851ae61bb42c98e991439076e39c84c30e3504d6577878881b7076c501837b0652036c23181db06c228043c4813514a613d46fb413586c228041bd83290f1613bc06d8307026a1e241a8884d096a387c09589d911be3cdc71187251b1e3b2c35e86b70c02184c4a98abb011e024c0148a9103ea070c12240db81b60dee16689b681b724641a8812b0f1204d41a8805101b621340ed830706c2388c26486011b221ecc3ae8245038a268c2fa8a4f150a280c79c808f23c90916194908c81b70ca40ed8307026a0d845008957048a2c0c2778df701b61d248508fa1153a1ec43d98a49152619542eb80cf0eba288c79c89d9011e028484881fd14e5076e09a836114021e241a88af106f601442068329082a255c54981db0ed21ecc88c908314920afc1a68537139d10563c4813506c2213439684c8881b04d41b08a01059a2aa48c4872d154604f4553437b826a2bc41b08a01059a387c4ec837b126a2aa454491890e5a024c551884b154d0dee1b08a01026a387c4ec82b9059a2a9418383530f661d741bd895703b72bc4549875d03b642044e78e2515e50dee09a830706c23eec8c485f111621cb426d82f30aee406c88e874a86c304d44ff878906a22134095837b0c06302a026c3590f6204ec27783650f661d743b3804d08190b3608a82cd14090b9e28a84b50ba603dc07d89610c3d0b363c4926b13fe108448c424596061e2c56042218b3a3632100c349040244e485d883a826b281408ac919022a268c09a832d10e5045608a8135826a280a08ac11513b20884500824503c2091408a89d90442280417391e1065a1d344e74245822a27641228b4f10f509163c48351022a27643d888251eb60144110890714010456196878906a20454122831d045a0b3450083610f621ecc412875d1ace3e2479c8e65209a35bc028808f019e175c32a8723246e09ba1b0ce8d13190b36166824586120b9c48c8135065a1e24122835914761ecc29e85170eba28041a78360822b105408a81e11401165e2fa863e822b045429e8d7310f514f6196878906a21ec43d988251ace3e246b780510e461e7220ac2e723c2273c20a8a010a7a29cc08ac2cb022914f6184813523c20cb43c482c31d1a1f446b684f589ea1eca20ac2e723c2273c166c31d06120cb416642e786a204ac09a8a0314fe1e2428b832d0f160d3c5004135860e04d420a8a0105ce47844ab8a490a2214f48dd89d9155247844ab888d21fa2a4c3b388fb0f6224da20ad1e1050a27fa09ad1e10f1204d47bc89fe826b1e2409a8415074217ca20ad1e113fd04d68f0832d082a17c409a44158f12145c20a8597050a13247734597a3c20cb409a4415a3c20cb43c48a83082a0d242cb813592ae2a4c09a8af28b2f2804196835123123eec2bb807f1ae60bdc609887b22760b943d884cf1202165a20ac78915061c8420a91891162406c795883c882b4784554841515250e1e1c381448be70a1450089fb23122e0c4e445cf9392197c50145b194121e22122c307048913d657c8af30e462c0a22dc45b0361123e1c489e71dcd0dbe26c8b9a8557144c3784285850a17c4155863485cf495c09542ab8b4216ac14288b11f7619a417b88ba850b1c34315828516110a763f780d710fd0a162f8863f050a13d42db8e5d0b62149a142c8830c661bec73e420f841e306c1d38c16841f0ec41dd8c1483ef049c09541aba4c239f4099416793fe225450140bd9e52492a03dc31d069a388c79b8585140e1c12024ce0100f6059c1f18049091e3b9c1498e0100f6059c1f180490912123c1f2806303ee375c1c18ea1035603dc0a280bd011906ae149806301fe37fc05a876282cf01ec700870b1bb607dc14980630316083c0b380e903560a1414e8736850b0b6c1c88740835701240d5829300f6083c1578285116a047c09489d9140a) (q (ReplayFast.packedGroup 6 0x9da01bc04f02e200ac04880c90c56011c1c1803707be460c25d87631612020c38682e10d161bf456e829d181d011e04885ad0b4618ac1a480470fea03ec07b842e808f0244064851b08c60d2408981271076437c2198495097612dc3b18b0901061c34170807f0d161bf456e816316ee31a46078c3f018e011a0b8c02b0122032428d82c903b630ac1f983f908fe45dc41d40c98a360d240178ed70aaa049a027c02b236e024201fd0c9118e0262015c349074a00fc053817907c249ac279812905c60b7c12f822500560e7436484c9102a013c09f89391d56394401d81db1a9a2af2027c6190b4a1642015c22507c205e4094834905be0b8c12f8517007e029c1d280c9005606cc2d28171156202cc0278aeb0836243a059cbfb027d013e0bc83e102520b8c01585af074a089425a803f24d6145c16f9189014e03240b8844f036606b4735818f009e0ecc0fc8b5d1cc61dec3ba8b3d16a202cc5d441719cd605c41d98ace82e339ac3c88d08809f172434386490fea1272015c349074a00fc05383e1019205e409482df05c6097c0c781f90c7a186410a821104ae06f455080771d7600d41078403102604fc86a811f04b61f240158ab5074e0ec4687402b81661dcc3bb86270f8a00ac64b804f02e2398c2b88d02844b0f8428b8ee68337020c16f417999620f84094841b1425041625884cd0d1601fc37e829d183d03267998deb0c79031e649819316ed00fe01f83a5018e04a492b907510ae250c15886c9074a132c8e187b6818f00fc1d28349018e264c38f8a1302ae097c16640c7807e0e944a180510692066c3b1926b0a2e1b241748127018e231c1b0810500ee03240bc822505c60b7c1d5821905ee09ba1d5ce010bca2ae21b0c03f0692066c3b18517024e031c028926b05d21b241d2894300ae018c0bc821905c60b7c17b822504df0d841e2826e86c310445c9426f874a0ecc1e383bd1a46346c68381b31d82113c137422597ce0ecc59a419b807e0e944a183490336089416f825f01060b3628b81272192231c04c8e2f0169089601f83a512860d240998517024e45141b0419b874a01f4171836082f300fc1d283490ec649ac28b86c905d2049c5bc8f3f0766339a0abc19b02ae2b6c4f9415785860aec4eb403f844a0d2454f80fb074a229c1f0926b0252055c50981791e4601dc75580350066100c2f8803f1e32086479283aa82f30d2454f80fb074a229c1b041578692146c54f82cd01f60e944538157016a0f042d7817908623a84562415786922a7c07483e1025203ec1d288a7044a103438f82cd1e4601dc7558157006a3c6410c8f25076d10361d283611d562ee405b8afe844b089416f83e382520f8683a835987221eda112c2af059a0d2454f80fb074a229c12f82d50a4249ac8c48359122e248c4938915235608921e0c80103b611ec2f2435986922a7c07d83a506b20f0403b4359869214842798a9f016a0d6404c83ef039e086423f8048878300bc01a81b7076f29d405b8bbb074e2ef21acc0b500762b3c05c83bd179d0b3616682e305c204a429042cd86922a7c7f681c905ee0bf41d2807d01ee03ec21788a7059a49ac0948fbb076e1c7c1ac803e876f3eec1bd81db0ef20e84528437b9e06492a1b0cb5f0766328a01fc03f15590d6605a803b09f100fe45a8b55007d0b361d2807d0ec62aac0418add16bd0b261f1880101210b164b283888507019472f427785624642122c41119d107d6271808b024d076e1f083b70121059e5808ae8826b11d42698472825f1124585411d81fa28cc42487d9243104562fa926481a319741e04091812227a43c4812901a1036e1888093202e3f5c2678cfb0f01034606d897301a21e244e48919022a2814016852914061a4c84b89a3023a28042d88859156e276442b8283131904763c4897301b627240688fa513f20454502802d14063ce40478919212e268c08e89ff063214a434985cf1b26205c40e87670e8a0b044c691af02690476294802d0a2a49ac1bb834f12920e8435f82af1402215c08e89d8822b24640688fa513f21e2405889ff24ae280c1d08f39212e215c04789a311d617d45008faf069d036e06d80d1022a27e448c8af12102268a08ac0db12e6280c08a812f05ae034479c808f13f2246484089a3224e26dc8a189ff20d6004a097c97301b604546a78a04822b03445018e65019e0c5c3c4811513b208b4164812f222214a450241159402280c4fc89191fba3ffc3b440db8032034406d80cf1cca389450140db92e62764198878909e2036c08a8e2510ae3db43b7882f02ce19f4261827682cf28147c48a00822b036c4b987891ad21a0c501852f1409036e3c484f10a2a14a47098d4f01b635a42158685205a14fa06dc52909e20c5c744867104621934137826b08be0b5478185291c2616141a083170ce208c4137826b01e2165c16240d18f1204a44b9875b0ece036c3ad8767123203444e4811513f6387c09acfdd13b104567b6801913b103463ad876701a2045409a81130f1227ec7b689d9087a036a09ac789025225ca08ac78901a228047f98a03005a28143ad8825025225cc91e89fa81a31e2406889d9022a280454783a113f1045642c87890eb61d9c09480db92e6281463b891881a31e24289823b01a20b4425e86b50e0e1c242ae84f303b6138421592130d1d) (ReplayFast.packedGroup 6 0xe44498892f124d0e465788a2f243a2b1c516865f13a90bce4ce89a1240e26c215bcb65072232d2158c093122d08fe1448949015e0f0a101c2f31d59067e0c88285063604a401691b30c4a2524057819f127e2fba0cfc285171e483c90981b10caa067c4e74191850a2ba45c7828515e2448c0af8191055e080c11f847b05ba10f415b89cf13aa0ac44ce42b795e20a1415b921713550ade18182af242e367c4d8423f8406448c5c78af102be0a14907921302522a0c15b823f242e26944cf906912d10ade4e784211225067e0cf89e0847f485c4d3420383220abc5c78987047e483c0d89213131e1954101423f971e2bc44c18285132a0abc4c582dd087a0ac44cd4191832208fa0cfca0b126624820c8d123171e2bc40af828518ca32c40cf8191033a33446478b6f0b0601642e184c71dce0f6426f8eb10f2908fe5788b8f050a26544c389830616121c4c5823f12ce0adc89e8d57133508fe243898b171e261c578898306160a144ca82b7087a266c288823f082e261215bc2b71961121e5788983171e261c14289950636484c094802d06c626244b3899b067a181c4c2447b9316268490b89c688eb103c2088bda88e7179c73e446f891e4992234cb87071a2e52232c36b1721116e56886131b7d116619b90ac88632b8c218869515c9115e5b783ab1985112602d8eb0888f0dbc5764441802e09f43bf443380060e22218c69915c510be28783ad085203bc027846f21a110962bd842519c611ac677442588ce175220dc7210c0a29f220cc4d5093510564c78991132e266c4b38f511331103607789e5136603b44cf440b9ce20034429422f845e23d21fecf031c2e415c3ca43f9829222f21f2c1f5015901ae035877087c7495c3dc41158206278c19880ef022a1454294884d0d26127c49180411c1e2324506411593c603bc36484d5186d02f616b801305f219ec1bb87a3063214841e381150986149405e82d98b2e17d46a685a11079045616b801305f219ec29083c705f60ddc90e87a305b217d44d4811507c616f438343e3920e3a1431d43c7a1b2131c3f68e1b0b9a074c44743c5968a0b2c87f43c3809e2fa21e0c58724810efe6b08876834b1f5c0d241d38c8e074a1dec6d720dd014e28980531f0102461df809087771664048406b80d602421dcc41901210ede2128090876b0ef404843b3877602421d8c3c501210ebe2558090875b128c04843ab876a02421d4c3b301210e9e1d88090874b0ebc0484391875a02421c6c3a901210dae1d3809086c30f1c048435987860242174c59b01210b362ca8090828b051465342c7860a35b2068c4eb01a10ace1a28a1e85630cb4282429d867a0aca144c065148106a62c181a884ef122c440426f8abe2552119ca210a4107a629b8520834b1424205418d856e29944c5405389e2144c427842b1ad2162c22c8de70006014a098c051005a215a032c1310a3212f429381310aea12f428c86ad09b2242424980651af61f1c098cd63026104960288ff110ad0116022846708ca30da05dcc33008a11a466040ab83920c6419e82fe811308cc49040678842248a020c41b0121005600a87630082376a00acddb002a394c041804189e602a482c40158082376c2b6858f1dba40dc0d2826f017602d4033815101560054044808b024a1f8447c81e90ca20bfc917818d0255049605a806704ee0494054812c84ef4194271852b09e60c6409940ab8b1e3b7405a83c900ce007413b82890e7a02ac0569065115208540ba8dbd112e1a9c38f42899d3602d2137c0410b1e019c2b6826f010a007487182771d421cf46e74277886610d4588889284df163c76e895c8153163c03380a884bf13fc5af423389fa182449e4225946e3174494420fa036379a0d6c58f0b06076a0cdc8f10121062e1dc83e5012105e68b2815682e32dac0c98c8a828b18bc65540c98aca38e2027c38d0121012e2fa8232808f17d479b88cd0c7e16ec2d682c705c100fe174891c806f451c586812680570f8c027802b0a2e1474023402b809e0f8c01b83fb07ea0ff42fa85ed0bc600ac04886c308760d24006803f1b9e049c04d8ef11542438c0ed85bb03160b8c0ab804a809f00dc1fa83fd0056024428d804e818f481409f404fa40a0c0201bc02b012200dc064848d009e031c0308ae70019013e01b80c90692013c28b8145024e2c4492f8634828b0d2401f80650fea397c6e9404f806e032402780478ec6066c02340c9806e00ac0488b1f019216ec0bc8395072e04cc27984bb051205c41e683ff07de007404c814511521d1c37287df0d8d05c60158091097613cc0d683e507e6121a064c02b012200dc58f83970f5e3ac40648171035a1d8c041839105c2321c3b641ad8a3613cc25d88a905120f9441d83f30912138a0b8c02b012200dc58f83cf02e205e6094835882e3146c7738132819300ac0488037163e146c83084910dca3b9c31587631612020c38682e115ba1402063ce5f22e6373a027c51d06d6186a01bc04f006e031c015809106920324935851702521b241718157001a04e401f812701363bc472890e31856168c0c5804b95fe32bc2ff8ca3180e320c0258b5e8193013c01b876301062b74170907504ed031e0e491370d920d640e480c7012e15ac3a3802b0122145c41d88c906021a2c7ed40c786921fd47f640479326))) (q (q (ReplayFast.packedGroup 6 0x1e2c4e787db0e461da43d9843f1c7a143c15789e102320d1c3a9408d93e21c840058a2514a6282a043c721001628944908365139e021c505865d14a6445c1938329135627843d589bc810f1c840058a250fb60d944e789210a2a0c24279809b13c208b4177813101861ecc3ea8d9106b63a344de82af132a44e40ff81751ad626ac34980e9023e141c88b86550dc609c42388407084e021c04640c389de1d746b390971cca449453889aa81371c840058a250fb613bc4908309064e0ae47b78ecb0f66023c3ae8e65019e475c020409780da1454279812b0682384c29483190b0a025c04d8ee7098212ec34684e30186193447c40c38a2a13cc2718e171fc619341c080cb168d026e04b806d0256384c29485850e423a64078409780da04ac70985290b0a0c64390809701e2218447c40978256228c03687210016145477384bb03920c642948851052214e2036c4f3045e026c036837f0982149c1b78c632302137c71080970256030c055406d89e6026c0aa85270a2608bc09588a30156072c6d6806d05b61e8c90e8219047247343e0406d82560cf40e480df1146072c18c806d02822d5c5ff4155813608bc2798523098e130425d812b11460cf418c81c9015601b48ae8ab322c60fd40f6406d8256228c0e58dad00da055411c406d8256228c19e831915e246bc0368b570e4e183420a409b83ae026c11781c9023637fc566812b06320cf445182ff039618046d682151aba47cc4b38f4f0c19075e5eb822f02362bc40c3820903ae228c724826512ce3d3c1dd8cd083af075c0f7420995e2046c117820903dd075e0eb895884130824095422f8236106c31280af12922fba10cc33d06322a6c77b41cb867a072418c8e49186a45f43708d9d03da095c0e541ef864224920c3c97b013e2482078c11b030e041c09581ef24d60ddc8e480af12920a542cb807d01e2418c020890c83df046c28a81871c3e04ac18c8dbf068e3b845038363003246bc0f78f43162601f40ed41878256046c1a0831906c6046c10c8515001608bc16a807d030e0964057894920c6257448642598a5213cc28a82590a4d08be10c800b05c20abc08d85290d260c6470983410a2a13cc293828918521ccc2cb8abd0d6e04c4020822e8513046c29484f30a2a149c0058259868203c42cb87328433046c005834b0d12072409588a3063236f40f780ab107e45540aac2e11bfe0992005c11b00160124279815504321a2443a812b0df2228a11fc9e512fe283c04f842e845f242c48a90bd122508660aa86890d261a0406287c7051249ac12c8515087a13cc0328875069e127c37c86f3047e0864098822b02820c5c03e81db1e0608bc1bd422b849208ac4ba897f118625b2115c33101de08aa124c9db13ca230c4e2422ba136383c3b4891b134a43c45074219843227b44eb89711b1227aa10cc219045508fe4f0897b142a3624505422b93ca25fc2538a191b0e283a10cc21902de28c44d38acb133d08664b4896f064e22520f9c36116c5055603281310f8e08fa0a3c40d1c59029e29486ab0a2a386447e4049825a002e08d8147069a019400581c920ea07cc21e87c71c461a043448ee1233a14d42fd80c500923bec05380a50432055455f8a8484330c745fa904082ab051c51c87c7087a055458981da82ab17ec0f7831905ba203c4ca83b71219012600586890d02051c3e3843d03920d340328c6d118e2a14115821902aa1be4024422b801610f4636814703920d347f641f38236002c83a8ae88017051c005889f0ec607cc89e87e90fe604cc55b84ad0ee201ac45741f395d2002e0a388cd00ca388c3e3834d1e6a1aac0a386a511f213cc28e90b51d6e002c816414780ca051c45e87c71c460d3479a81f303be269a0f9cb111d8a31b20a3c14700ca04c471187c71dc2077e0278cc2801713cc1a7800b1a990736191873e828f1d8c29087ef06162ba489e8e2320ea1fa4300889f065e089c178411b828e077c0f9811b145e1f9c49381cd1302145c11589b1053a13bc84b8da904910a762638ee68493028c4fb8a2f06121f9c516906f10c62842115c1f30fce07344c08517014627dc7738c43098e1a420f9c9270fce07344c08517014627dc279830708f628a4773849f03be232426384bb142228b450d84ed0a0e04f421489d5231228bc1de8559083e0dd44d883e70bea0ffa0efc041124d07360e689b1014627dc5788a2f0a1e23cc49341cd814627dc44689268237028c4fb8285231228b415f89d48147028c5179257028d028e08d84171302143c4e180a3136213bc49382bd202d046e08d814788f628a208dc1470bae1f9c05189b1062204a492b8981145e249c28784ef0126405c04f875b0ec21d9c3c2811b05da077a0a3c0a313621f9c7fb8a2f09de105c4c0850f124e405c04f875b0ece046c08b853301d200644ea87f1133609fc90b40a38146051c1e140a3882e260428789c3028e2bc45178319124e08ac3b4875d1e72023c0f981cd176a028a0a3c417130217d40a380a38c4a28a44e180a3022624fc0578bd4828f175c20b898115e228bc82688170ece249c0e483150632143c04f811b2196045c1758533011e03a45638391053a06040f689d5186a051c2c28249055e0aa223dc421124d105e09487e687871f9c5788a2f063236f4590808f0ed23ce43b288231ade) (ReplayFast.packedGroup 6 0xb427980670026026c2fa85970f960b6425688b92465026e004801300ce046c19c802d0a1a02c419d82d11c4e0bd406c82a701d2026a06cc2470c7e386c2d586f508dd02c6009806702360ce401692570012215c2868129013638b40778c772226267a04dc1190ed21d7492e8a3f212e269406b899c8027019c08d8339005a495c00488570a1a04a418b8013017a1e8c16b801905f20c540a3871324ba1da427780cf0eba359c895806f04d63ce41e38f290caa023c84e871480cf046c19c802d24ae002442b850d025213cc1a784c309ba019c05e87a3003241f40a38a4680cf00b492b800910ae019c027811b0252026c48980b1121e036483d863d10f218dc486925116fa05240818e2d184d0366016800924ae215c05884c3069e04a430088e1122a0cec1688e2716fa178417a863f1f5e45b42d5840b001a090c0c240b18f42487430088e11229026e18a84c3069e31dc3b4875d0161019e1a784df09861d5c26285b706fe388401782db0895011e92b812909e628ac4928c770ed21d740238ee706de019c04d89d3061a02c646780408137495c05e907d135e033c3814067a4ae283c421908113a602f44d740478986131c421823f0032274a016c04d0012011c058812909e600b4033811b0016145421089231afa13bc410835d0772149c24f84c11e72246c04780da80cf176c18a860508420db4485402d809a0024094802d0236019c0cf81ee805b00b404bc4211249019e02680090162026c094811b0c0a019c34a87e310561d140f781b11fee17dc32a84210772012c04b88ff1a96244c6ef8dad203e150c160901b05522434260837f1081025e18d800909e6038c66c404b8d9238b46274047801204a404b8117121d002602587b9008e22f4004804d0bb603643b1400980121fa402587b9008e22f42a380df00923d6c414875d212e1d8a06fc0090fd2012c3dc85470f6e037c44f83e1119622cc7b6820b10fd037e00487e90a8e011c45e85210fde037c0e087e681bf1edc02388bd038a00243f4804b0f720c4c2a3823b044e197c15a8fe11196147479b8e23219e393c30b828d0d963d5443f864d0f1e13dc27181690495002629080470012046c06f889f117a1d8c21080a10fb62f5c05786611ca2461a06fc0090236463457440098fde011c45e804b0f72151c06f87b701ce20a46b386df10fe03ac3b880ed113e1d8c004811788420132076c33702b903ae3f788bd031e1072073c547008e012c3dc87ef01be1edc16888bd01ce1dc40a48c651e9221fc3328c651e823c047a58ff916da068c66740e79ee2227c2a385070cfe026c004c0090259037e45e865f01be3dc43f1889f0c021d8c0498d6f103a207c3c987850f5a1dc457b901481bf197c4148d671add012e92b8ae8808f011c57887b8808f1d8c0418763008e151c3f387ef095e037c3b1804b0fd20ccc85687b7095a0102025d21d00961edc22c889e81bf1d8c465809f22b23ddc3f4921d0f6d011e574831922822b842a38521025a22ac02381de813b25fc4e0809d135d026e06f804d013602c206fc09b0a8d02c6098891d023604a4058897681372ba406184f3009a026c07488e5012e102c612890b121e185408d800b0a2a00b44918527124a35f424f84c109de246c06dc65d0d81030e1dc804c813704a457440878c8e15a2026c08713e21f6c04d80c30236002c026834d144a2bc40f489ab139e24840fd8a0b11420102061c0db144e2bc406d8a271242030c4f0808713e20cb43ed89ab22ea04dc3d887b3144a20943ae8f5b210228542548a0a81b7248406189e1010e27c4196888901b626ac06f917481b7248404389f1226226f406189e11112072406f889b01b6273a06fc50d065a1ec43d988250eba359c7e087290d3a03562b980d481b7021c4f88309064a08844ca40c38186289404389f1065a0c1c06d8a151aaa3f0a06dc92101b6143404389f101361f6c07e80df0f6220947e08f710d2626f44278a0b1f4a42044e787ab1355037e0438a4513e1036e0618a250a1a026c04389f10eb61d7441287b31f823f0c7b8887b1d1a1a4c50a89bd055e265407e900a8187021c4f8832d0136030c3678a97139e26e450540c38a1a021c4f8832d111228540618a27124248e452d87b10f661a7c34d88250eba359c39480d58c16032e6b7904d212e1542061ca1501360d143ed851713de448c061847302961f6c50a804f171e273c0c882d301ce3cfc38384c3141601fc06b8c0881872e3c4e786550cea282c1d68222813704ac043c087013628543ed80cb12f6248404b8c7713561da43b580930eba1e0c3cd8f392102289c505819f03623fdc3418a250bae273c6b880db03ba27844de91a91329021e3ed81290fb6046c0168a2709de14a43498e131242002c512851501362854444897b012e021c28589ab0d7203b484b89bd0eb61d7c12887670fa61f3c0c38549214e045c17580eb00823b9c260849f141610a458c865d045211b432283e907d603541c7409b8136282c06187db09da2484065897b012e26ac80b875b0ece061c82740cb82521f6a061c7db0236387c09480878fb624840168097010e26aa04dc3a10fb5021e04989cc809b289c4f8804d010e25ea046c1c9063a435433c404d944e27c4390800b144a0c24195808d0872026c0268a1481370cac390800b144a)) (q (ReplayFast.packedGroup 6 0x59c02340b7977202dc5e6411984fe319405dc77107f21fba022c0450175045e2788077118e12d45fc4109835e086a062c57d0b8e170c7a780c50211045665c8cc3071a3322048c4690756024468441118af21102087c1d9164d043615b8cba821315343448eb681e316bc078804c820b0ed45d240f18b6a0ee2077cf5f099e2032076c63d1622076a075c4eb1189039e53482e481bf037c5bd83a906c233a474f8cf681c7038c1da83b316e9038e5b8836119bd037e5bd83b519c1036e1da8c4681b31c043df40d1974e34f41d492511a5102f68c4872d1f7622c42f884db0f1902c6058836b07522e1a058cb95076a3422053cee11ee61cd204ed01b1cf1026e04d8d0507522e1204dc3b508c9025e218860e811f2de41d48ce6811b0ac44d0407b804601ec1be83b880f7011c26083b8808f011c5744067a3b21fba023c72100161edc011851d0ec6011c29087ef061e019c32f842b0ba613941f783ed0fd20d9c11382b500f641d461d889f0a6a17b4277832f0c962b6445e80cf06ee35141bc863e80f7011c29087ef0e42002c3db806709ca1fa4011865f100a0ad428e85d307de0d9c79b869300f6127c374887d102101ee2158dd1019e12ca033c52110fe011c390800b0f6e008c3f7830f00ce264c402906f10461eec40c889f151a226c3f440678a3a014e708810500971d6462a404780461c8400587b700261d8c04187ef06ca2012011c9250046274c390800b14561ee404b804d0252213493589f513820c0c15f832906a61ecc3ae80471085008e49280530f72008c507804789820102011c023135e011c00989f5210228641888721001628ac283804a80a721343dc4047804626bc3dc8721001628ac17789e5124a04a44fa82b9234a1ecc3ae90810e06283c06784b508560b9c8c0805280471c840058a2b00460bbc4f287b9025227d415c851d1e6e011c349804d1c7a1ed43a28ee7093e12ec16686ec808f008c79b86bd0d6e23e4349892505de27943dc834d02522c7c4268ae113ea27043f98bf7096a12ec2428545060e2a7c0508a8b16e60a0407089990b5e0da456f4023808e27943d589c102b6008c2768a190e42002c51584a50852004c4fa8307063a2a7413480cf055e026a023c02309da2864390800b14561294214801313ea0c1c15c8699124a38f43d887b30fa61d7408680cf0a0e02742368047009d008e390800b14562864507808d0d32004c4fa832700f62664161851d069a249401187b10f6a1e5c3a2808f138207240338201075e011c58b408f814207f2046c721001628ac00989f500f6266416189e50f56234c4e081c3065224941ad87b101421e1c851820680f71ee418e8151011a01ec4f28a95078a1144426408d8f72127c426407b8e42002c5158a190d32004c4fa834d011a270449285070f720c1c6c887b30eba1ec43e9807b019e043408484d1011e11b40278047113101ee390800b1456286434c801313ea0ae40a887b910e2195491585f900f502761ad87b50e8a1ecc3ae87b1060e1c840058a2b069a1294276810f011e019c4e080a1013607f48f884531331026e390800b14562794511865510163cda033c721001628ac3dc926b011a1eac02689990d5e2792023c01313ea0c1c2838721001628ac0238a0f027a274c0259081135e17d408b404b8eb61d743e987b31b221c941ad8e8d13822794157899903fe08b484386931fa5011e3dc84c1109900b60958013801200b40948013026249ac4a480af008e242c02580670081012e935812912d614a428a87210bea0ddc07891b70eb23b3422d873a808f00b40048013025249ac4a48e130c02029c09892570096011c515404b801200b4009884d24d61c84094804b122238743b4875d013617d42cb80f107aa2bf204dc009005a004c025926b122238743b4875d1e72023c3b587d7109a127c2948693014e04c492b812900ce132402786bf028e04d2025c009005a004c42680a709e604c429485150096019c264809b08b6295c35f85ed070a1ffc31f812f1e8d026e0168013001204c4025812924d602bc4a49257020610345e3406789e6213424f85290d26384c30b861324d60d0428a925702521d64464845b005210ec11590e9062e4352025c12924d602bc42685150e4217d41bb859701e239ac3ac80b508b6023c42f8712808f49ac28a8721124a02742fa80f10eb2232422d8a0f0b662792009c02d24ae002408d850d0026011c19c88570d2a012c4928c770ed21dbc3ae882f0e5618043d089af06224204507804111921304467404b8236004c016925710ae1a5402386d1001204a491e882f0ede019c00c810318ee012a033c02d24ae215c009811b008e48f4417876f11d631dc4894047801204a44858013023600b492b8009025225fc18a8977008e25b400c896f01a201043d48974808f13bc18a86950cbe42b46c982ed102e207440f8821104a1d143c2835d0fc6180431d863d0f42175c2c989690dce024c0884013823600b492b80090252215c009897f12fa242c18a84ef008e25a484b875b0eca209441180670c7a180490d896f05a21282033c5b70081011e09487a103c248743e580bd0c02259c4b7896b0fba25b2009c02d24ae002442b811b0252011c00981151246006463b87690eba425c79c89ad011e17d42cb91c903e222e48c540138012) (ReplayFast.packedGroup 6 0x94c4c440c583ba29b40e2803b056103060ee8a6c811f231c060403b811e00ec16d81c503c20b1401a8112811f00ec0f0808f1c721594005804d0e4236ac318408f80760b6c0e28112807705a40e281e11e5207742c9826f05c2180c01d822b011e0d2409380c50016013430280d0818b031410481b8811f18942c980d1127e013201dc2d903ba0b8402881c503c248cc01d844f1e52036413786f50df6061c16d849f050a16e4005808f045608d2047c18d04921a8404742358b420d141748235106908ae17081c503c248cc01d844f04de047c05a822b18190ba620287e107da19da173c57d1d290b8616c812a85bb10dc75042db83ba07840e282cc85670acc62642d983ba004a0f6c33f020502ae05781ed06320cf40e4917d0afa02ac16c91a10846377c82282231dd50b660e4833d0f46449c77590b28157050419e81ed039245f40558dff114606cc16791f3135245541038dac83db0c6405781c90dc207b416c8bb70366228a16cc33d1b02449a16ac1e903ae067a155c91502362494557891681b70aac1b080da85a708b44048feb22c907ce5bf811a808f078c0ef807d008d044e0f98113074e07ca168c8d302550a764f6829d13e50ac6158836b076632f204dc68b0135083e413863c804b009400441f183e22bac4874105804a04145c683a7173904161b083a91a3d00960828025199634540a6c1850abe49446f581e900060e240f1819e804b0d845c0802506b22e62012c2d103c63ca45a6854f09062d0c2408d4708ee07740f484630b263a845948ddb004a2d6454c80170ef61dd40a6823b02222e8c745820e82231b4c08842d1a1562ccc770841317410b361ce839b0a6210ca160c2af030a16942dc813f0e3e219415487a5099108ae0b4844f04561bec794826d147d07ce0f98d248523106436482908573469c40182b8857b0c1c6cd42b9a34e29ac15442b78686074215ac2e512060b8a035c45700d50446321811081ff3f6c43280fe84133bec10a82090c490ace1b58c48856332dc1d38cb285572cfc1d98b40854f061420084df033d0a7634a811a852334dc1d28d2c851b211449042899912064c5b44281830a3662138c1e903f509ae2c592250a3d02169128eae8003021400040c5818a0002134cdc70001012e025800084cb111c000426387fa000212cc45b0001092e14e8000815302a40004247920e000211fce17000104c6098800084730dbc000422f85560002115c34f000108a64fe8000844f1d4400042238f8e0002110c7cd000108664648000841749ac0004209887a0002103c5290001080686e800083fb2bbc00041b1836200020fdcee70001041e083800083eb3de400041ef8f2a00020f4c5130001078e25a800083c3130c00041df898200020eec4bd0001075e25d8000839713c400041c5898e00020e1c5150001070628b8000825304a4000419f8a4e00020c3c52500010616279800082f721340004033832a18340198f85045a006a0b7c25505ca05120b4c5230001059e000858909e6407c2e8802882bb35744b8897d12ee0c1c0adc69500a5055642189d282a30e84000414b934e26944d6813d133905260de81bf04ae394a06bca0d01ae27420a3c00109e615f474b8d4d0c4504de00084f30afa1882036c06d000104d63458103120a38b461f413391aa0002097c62f19b104b62e380f10b7d046666c840f1985044e1d48b6681771aa48f4408b8b4a199a041cf0318c101ae5b283a91975011e5b78361075233449288cc2807b103c2088cab1df22f32004cba50752349a000c763095e18ac04588cb00021fa45848b01008e04cc004833f007a0c6404187ef044e02ec256837306c601ac03e8771055e3e6443f84b90f96098c8b7889e81771f9c6f887b6807b020c3f7808b119622f404984af00022c0402387e70c562c243f48df10f6e00f41b8887e807b04cc004842b09ee022c46584af1602011c4dd851b09720f4c0f1803d17f202ec0358b508117044c0964085811602143ca411794ce2a1c8ec8a7a821b2d9c1d88cc481ab171c0788db0812324b475d4065864e2242025c057022d0006097804b0122000457b8175040646ba000c04b15d202441678001002613dc1a2842b14662fdc5458a3301fa146c1a284e303ea0fb4032801d0d762af45e4409195d2012c3b180010122317c00987b9149a0102048c5210231012e08d880502ce148419680910ec612bc31589930fd621ec3d887b302761d746b387b9097e1434433804b06a902460008a97002604ca033c13f02fa0a7a032c17b0565014e284832d1aaa3f02000cae90a420004033887e80030f8c29087ef100a00040b387b8800321fc00087e70cca13ac918404b8c860352024c09102190006024804b0002004a025cb05025e264c402887f0f6e29dc46540498e420122000c62b16120194025899300a604dc097800102920c240a3904b0269052643b8d8f0e9d051e097804b00a604dc000830900ca264c1ab87b31ace1c4427583bf12e904de025880480a7012c402804b151a0194097887f11c6264c6c787b68097014c28c8065025e0d0480483170bbe1cc41b18693055e1dc402584b110fe232c3db889f0cba0ba470e91970dd5012e28c804b1c2104d64ba865d1035014e386851900ca014c70f812f00ca247c465880510fe1edc0b78d8e825f)))) (q (q (q (ReplayFast.packedGroup 6 0xfb42d38ee8812b00540e9809507960f3c1534095812a074a044c951129a253c4fa865d0d2a140a00ac18f0892074c00a80110112075c2468c60812b008c31e8587060221b2044c01103f602a48b54039830a00a441685c0802b074c1e78011002a02a40fd4015873e45aa008c1d3030a063c01c83831e0602241f98095002207a41cb87c28023063c01c8f03011207941fd81d3046a08ac0088b1311a20e0c1c08015026a083c74d8161031e07840ac41618b2e2d6c16b8ae70452189209ac5870269056616882e28113063c01c8f0303a60e0408583950111042e0c2802911f214b2044c18f0072074c11a822b079207340448faf03f502260c78f0300222c4c8b181e71b2e022419d82d08113215c0c7835f05c604ac1118123016a0aaa01cc18f03a608d4115822f073200e477f818a8073063c2988395073200e412e858f0b16161c00583d1011233b413f863d015b08cc19a4089831e415c0f783ef09c23bf42fe808905ca0b8c0ac9163051e378400e4089840e30d442b80ad17a604a405a810b051a089404486951a7500e612e8403047e2c2c01c81b907de058c0b0800b003a093441f80cd051e07b4171422f831e074c11782350052159c201823907a2075c246860c84731bbc0dc422f830a08ba11ac1850b020f2c2b08029045f0fb46a6905703dd08ae0c7822f0456074c1e881d7100d08be02d8efe8457062c00a8c86841f00a444b816083a7063c1078a6303a6376c306420f83a6376c0ca4209808e13220e9c18f24a216040f481eb0ac2074a0f5c1ab0b89074e1cf8ddb22d504d631c86310099043609a810c839b016c76d41b99d62062a0d5c00b03f501261ef8048815733f4055800c82a7072c023819e826b0d641b08b64825f04bc6684087835609a404340ed82a2004a072c0230c5102f60948102811f023c1d483b517bd023e598836b165d019e17d8846805b004c03685e90bf630ea011c0230372078401682df011e070c2f68258805b03b42dd8023011e039410581c3005a075c70f82390e3100b607685bb011600b401181b9011e070c10c820b03c2019c80381eb017a04d2033c0ed0b76008c047810704ce1ae403340ed804607840dc8255196100de2098bd8805b1d640e182191e6e00b413b83a30416392c0f08023037238dc0478e230c66184c1a682590a7e231c83281db006e03962fa829e805b023c71186330c2e184c1a68f37004606e40e1820b024e00b4014853f0c9a41943d380ed030e431c1f2402d9c4618cc1a68f370416070c2f585650bde0c8c13d82ff039a0a2c14d8e1f053e3b4407640238386008c3ac82588047074c0e18219011e078401681531e6e1a4c71186330c2e05ec0eb88ab0372175c10586cb0c9a06142719065050204c41f383f503b6431c0568023184a284a011c023135a248c4f989bf012603920e9c5f5011d00b60bd81d7005906e600981d702f5023e105863f038616b412c85bb1e9a08640f081b91c463cdc1a6861303a622dc29f81ab02520b8c0ab808f024e47bc5458b0d01c2319c8c5865909d232b2047d147118e023c3fa825f18ce2ab20dcc1c30c7e16b412c85bb03c208240dc801302ad06e60e1863f0b5a096410481030b7607840dc820f05c630c2107c63f0b5a004c104ca6f025506e631f85a301d200b40eb822f0d6e06e209ac0af0e3e04d45648bdc8047008c107820913ae23044ed42098412246c2ee8916841f268446089a4841313bc84b88ad0eb62c644f541e1848e092c0eec013007507160e081fa813b06142024085801602748c48084837318fc31d85ad04c1063636485850d8a193c15141559a5a0ea45d540e38016089a064c00b006a38bc1e680c904ca004a064c00b00a707ec01dc1c10255002e0058701038a077401d805301920554071818c832315bc2cf87f7002d0636005870100a6344c01d81dd038a002c38080c901b2055602d820e8193002c3808053038a0ac2029c00b03c20714380803b00a60b6c08940c18382049a029c0c90c7d00ee0e281dd0076014c0f080c11f5629b4005870102aa0ed405d415582aa07740298a6d00161c045cf4155838a077401d805303c203047d58a6d00161c04071c3b3017503060e281dd00060e72029c053038a002c380811280a700ec0058701038a0784029403b80161c040e281dd03c200ec06080d9059a02ea06cc3b507662e7a05dcb8706c2344a01dc00b0e02287400581c50e02044c0ee81e102d20ac401d80350a6a01dc4908409001e0b746124053914a0ac201dc1131c720ac2005c2d9038a002c020891680170b640ee80510016071402992510dea00ec0f0849f065a038c3868309016201f405d81b5035e16e415982a913be01347c588310f76024406c835704ea0922071c1dd00a60b64071800b065a01340e2803b24a202c403e8f8b10621eec414875d036a1c840f0809101b220dc0aa8af105e5038e0e282850082249206dcd1706d634aa062d1ed005102ee029803b038a077402b8e2f228a01f47558e71068a06bc07885a903de02ec42d40538076071406281db11ba07140ee803b018a076c40481bf007603140e280db038a0b6401d80c501c60644095818d00a626620c6c1c503ba00ec06281db1012321a029c00b03ba01440f0890d1316263c196830909d61d248ec80532462260c4c382790caa) (ReplayFast.packedGroup 6 0x494436d8b5d0086118c0a88bab04fa005c3be8e6d01e602fc4968b3c8013017c5cf806b0016020c096838b004e02c40f481510166157c74e801124663ca491d8009010e19ac5a88b2b03b237244d689af134a19745d440838afa160404b8ba68023053400587bd004e07a40a880b30022127203ac18f000a14d42e2405f80be01d41da8cb880eb0ea40a68cc280bf0ed405d811300d630e402f90ab1dc22fb420980d080bf044c0f48151090211dc7508f291a8241945e28c7b1bb6017c082406b80d60434138925080bf32742a981d902e5013e0098050807b0ac44a5863e8073258c79b40338396215c092814300a206c442b4027809e0152012c0250752043c632401b86d6103c2088be2802348ec3f04005800a07140958005030a004c0f4819e800b009c008800503b6006c0548014803704ac00a800500360e04013818f0c7a165c31f901f0105006e00a8381004e00140088c2b0016063c01e82e305ca08b41a2803303423c0c12e883f0036095c08587e1180a060c30640338382063c0238e3f0502101a00ac005004e00440894005831e011c005802700be005401c8005025200cc9198e9d0dc2160c2be9063082601d202ec905013e139a002c18f002a00e40058027002200142be8e9d016100160c780150072002c0198e9d0afe160c0239233000a113c91d804503d2021402f80270022196417182e501ce01049158c530e5e086c71f80fd00ba4194831841103e100ce0c780150072009c00880b0802b063c00585c714b202e401e82e300be009c07080151dda01340198295035a3ba456a4033804e004409785d7006500560c7800b0b8e296405c803d05c6017c0138347012a156c0838015028e0134097cc65051218b403a4107852a041a070c18f0016171c05c803d05c61a4c083804d031e002c2e381d70172014421081f28173063c00585c70153075c009405f801602e40d480a900bd02e60c78047004e004401c8f29016102b609480191ce502a62eb85610016063c0548a590b8e17040d48e33009a100c0eb857f232637d452a81e5002606140928027031e00f400a88ed05c624fc0f9811b11a62dac05c815c815315840058f1b00730f5401c405f809a002c008818f0c56017c05680a9197e332c2b08e33081e334a056c00b004e063c64385c703ae004c01e40a9831e159c0058027002202a40af8f0319da076c0568ee88153063c005801101523bac08c40a991f2079c0c780270022076c65e8b1322c6103c2088ccd17a6161410b8625040e23b202fc0270b261832019c62b0092076c0198c6500ea017c04bc40f16c5017e0c9805e8067002c0c78eeb1c662da4644856122d10056013818f007a0b941718343045a35e400881db002a100c6fa916a802b063c01e82e505c60d0c013822d0022076c2ad8eeb1dd200cc75a82ad023e005203ac17118c900f6054803d004e004404b807501c206040bf8133025e0132099c18f026501d60138011031e01d42c4817f0266063c03a8ef903523194596819d048904ce0ed8f070e1d04be0c781a91dd222fc632819d233103861a18c870cb223a410d85610afe227204bc0e1025e02a40088097032e017a070c12f004e0044099818f026a43840c4800f0006038412a8097812e328a070c0e1163504d609780a9004e00444a2804d028a068c2078ccc825f009c0088133031e2ffc03a8eb70402075c3aa8e3302ce003c16e81da8153009c5b74075831e321c7978658807b063c0ab80750022328c01e8097881e32aa01ec0111946009c0c78bff012e0f540548561007a196204bc18f007a321a03ac18f02ae009c0088ca3081e32ac75b8f971c66321a013c18f004e3b44008824e80ab014492b8856808b002c104403983c2168c2d68038806708741a18a16804f00cc0138035031e004403e817700ea2c341eb8381043a015c121825100da014402a804480db061416a4055856e419a019c33d004e00d40c7801100fa05dc03a8b0d07ae0e04180821d00ae09440e884990025009e09b8011031e04d41ee81d7002600440c78027080615541274027831e04d4013803300aa3bfc0ca405f990a103c6454033831e04dc008813507ba009c005805f05c60d0c019405f804e0874101818f026a203c77290570ace17d477b8251069201b2013c1370022063c09a83dd008e002c02c8eb103de137c013805f05ca095404b812f05ee087c91682870bee32b405b8904825f063c09b8011026a0f7402c809700160b940eb8eb103de137c095812702b2451c6ec8ad30531025e1a4812a80bf01642308eff00be09b478c8563245a0e4c5a5405f85c60d0c14981f6804f063c02c8eb103de05dc00284611dfe04dc008813507ba075c023800b00be3be4106821302b2025c76987fd04b6336c65c8cd1177e3374097856f0da6009a04bc26d0ac6155c76486870b1a2c1c0ab9189028a025c6574159831e002c0b78301009904de0c78011056204d609a83d900f904d609b80a9026a0874792858306861aca09ac55503de137c09a807c826f01f42ad84d7026b0f6c0fd40a98486094409b40958386088c8b04015843a0d0c10d82fd039e365437f401183a605640c78015012a04d4008818f039a0f240fd80a918c105660e98015031e025409a801102b20a9c1e88c6082b3061416a848c826b16041e581ef0806)) (q (ReplayFast.packedGroup 6 0x243448a83310cba0aec34b80ee802b0024009806d008100160048005048e004a002c009003200140049257025200c410580a312ce261c4cb899910aa034a002c0090032003492b868b000a2194009400d81da0026004803b02a500260248009006200540f0801f05ca0b8c1a18045006e00cc00481e10062005400f82e505c60d0c01d8045001a268402481fb008626b2006c01f0256002403680510092013c4f580050a7600c400a81e105ca0b8c1a180452102024c276875b177e2c64006813907ce373c0ed82631562318414980c0809f0124004806d00a2141c00a81e1003e00dc157830706b61ecc3ae804f057a35b419686010c6a175c8408a81161d013e018820b0235012601d800900da01440fd849f006200540f0801f05ca0b8c1a18045006e0abc105890f01120c1c4938d6d124500de018800903c2007c09082e4803f00dc8c48031001200540958349006e01140e0821903c2007c48680339306265c4cc8da7131d007e658800903c2007c48b82c31245007e018800903c204ac01b8cb102ae08b407c806d000a14ec6e78049001201b40f08cb102ae00c400a812b069200dc02280a5023e007c01991e480930024036812b006207846588157006e08b407c80050a76373c1274045a1121b0c46b9032806f002409581c1043201fc0f08255002a00c4105811b00da01442cb814b182624ec16380d6806700c410583431e2a3f2c8b288e70c8e300a00fc0150012026409c8c2a802b002400a83cf00a50056095800900620464319824f042208541a481e1002a0b8c172825704e608ec029803103f239a45b78cd5191e007c63240158062093c08c821500120d2402981d7023e014400481e10062082c61c8015031a19ba00fc553003d0056157817904a90026018807d001204ac0e08349002a00dc024855f008a14ec2c180330e2d01162af81ea806700c4004801502560d2401b811f04e201442d0857f0b0600cc2218157084900de7938deb00c2030200ac009025607041138031069201f41648ddb0356005401b8e67023e14ec2c59219006600141358996806f04ac018834900fa00241648015038206ac6ed818b044e030451980f701f6122401b82e31c86379c794922504da09ac0cc8116802b3cfc85580c0801304ac0278045001601f401880590012047c07e82e302ae00540cd86191d39002603e800880b3013c03e8112809f011403e84830011011e16a86c31b9d00b60f0802c802b0b8c0ab801480670b8c1a282b4806300c409480310382011c0d5817b023600cc4f98059137d00ce023817b023600c40e08227006618ac0278059131621a44fa80050c8214347b880a10c2220a410286cd0eba359c0b581c701950166183912e809f011c0bd811b0062070411380330c5626144e089b5000a0b0c27783151d1a0cb44af8641097e1d243d8865b104a0cb428687290276172a023c04f008e002c24f803313d626d427680410046075c08d829d00a23dc421481a51055013e005804f132e013c1838033008e002c0188a0d137e001427683291b2214d42a08d5113961ec43d989ad13a220940fa831d04623dc45158f7f02361174171404f8066011c0218985131e0ca42768a531aa226640fa898280870b0c1ad87b1104a010401181d702363f0c028403783820a041c340338062070448b890d122206ac1838923058620643d888251ee2046c0118f3700fa004475380de806300c4095402d80fa00b2018c01300da01f40f481fb015e25240088b3709060ea45f4402d801601aa00ec07300e2007200dd193107e37d200bc0d90175005623a803719c9004600880150562002400a805b1af618f4061401580120e7c0088115001201f40db80f1036a00440058169002a04a4009806702a20244037801701aa495c56689a91b9220e406d8c251209005e0098129040e12742708b0b03de0b9c41c87a100590056127812b002a3cdc004807d036e06bc1548169001600442048f0b16e6048c0f7840309c20b9c24e81090832037438f8d00802b002403e812b001606140db81af002203542bf801508123c2c5b98123006207bc20184e10be218cc09f81090c8e037406d845f0082241200ac57f00160354004807d025606dc0d781b500220304636834506921b248da8c2d02a2329431d801b01220b04674401180120f3403e8011036e330c1d38cd08023002401a807700b201f400b801102a209bc0dd4011802a00241e6801718ca004473d826d0186009c0208c1d19d209044894011801200d420483cd00fa30e40c2819f03860704064804f052200448d38948802b030c004803508120f3422a807700b201f400b8f0d0086113c13785a504ca297c0198027002a34aa021c00900ee01640dd807c802f00240d38f2902a2002403c8035187201f41e68409036a030c013863d0c7e165c46b8ce9193201040b28275122a3cec15c401598720eb41d7846714f232640a78c7480232f445f5400980d630e4004801106c20ecc5c385930226002c00a84c91e52118c2408bab1bb6379c6308b5d1d1604445d4401582a20e6a008c00900d630e41b085930226162c2c785870a762e9c5ae8bab076618bc5c380111752152c369801503210046298853b0016113480d8687099213ec13483f108f9002602f8b9f00d6002c61c808300ea00245ca8ddb1bd6) (ReplayFast.packedGroup 5 0x330c004801707a201140218187005e011c2468003037a06fc41d81650596002400380150c7a2c4400b83d118722574716402f800e005431e858711ae0392016c01b000e0c0402285f10086005431e8219003e001427083ef07e2076c00e8fdb046e1a2c066814103fe20cc809812b03760d2410a8126804f001c011801f004d003600d800704320054011801f11624624795800c804f47e47ba4025800e00541fb83dc801301b4003c01b003e00140038009030a07ec530802502a2009c8d782cf0676006417a868b10ca00b43cc866d02fa11e4062402d830a121423f82a507da236a013c01b000e00940a881fb025200442418e73058a00b2012c013000d002692b80078036001c0e5819f0036001400482af003e0094509812b005e001c0248051128208b47d3834505a603d40138011007a047c5f484131a5218cc36a871d1d5602c2004c02f000e009409580090092009c0288031002200cc73a83c10c7900ce00f8ce9052e07cc69640318036001c0e5819e8013006c0178007039600940cf801f03c61b2401f8008805f006c00381cb004a04ac00f80051e6e00c4045801102a2067c1d1804b1426009c3658113016233a4216871d20ca06cc0f84007804a001c48d40258256004408f8c2512ba015c7554017803607ea006c01f0be222c48c48635203618a2003c00d004a001c00b803b008210e400f80050066061c01a84e107da00dc02784030c7600bc01c812b24ae30ec0558629011e050402e809a8073006c01c8629005603f4900402f800e013c2018017007600340198187006a0fbc00281b7036a20e40178f0b14ba020451a812a809f005c3198025023100d600d80c7047d00ce01280070229003601280070872003408a40258872005c01d8ed9009d001e00b84392466000c6f5801b0872001c00681fa800f006c0088439002e48cc91d8035006e001c095811f006609bc794803b016602d4487802503e1001e00d8003000e007c094925703f602b408084850d1603fa01ac3ed0bc6027200bc439002e014c01a8fab0c7d014e00b82b11db2161c31e404f80d60044241800c802f044c6ed80050872005c79481bc8057007c015404983c60472022d1b70009010e6218004808316bc002403b8b4a001201bcabd000900ce2fa91cb000900c600d80231c3e001412c85af03f60d1c05382b1070a0032016ce2f0161007e0d5801b83d2077200ac5bb0009003600584c8801300444638e2f175605541b08e751a8100160188009067a00142cb86730392228c00d89a8800b002492b8129030a0034018820b000a00b400980a303d2067c24f8015121e248c48589251236))) (q (q (ReplayFast.packedGroup 4 0x5416791c9053d000e00d800101d2001c10c8023003e0034001800910ae003c08d804312b6023400b891b12462ecc4924017800e008c08d801f0126056c4d6400f8002001c00a800f002e1b740048019003607ec0c28001000e086400a82831b9e24ac29d8e3f09c5006600d8001000e010c0fd8219002a008c0028c4101320a0471f853b10d9005e00383fb0089003e00d8001000604ac08f800703f62ec400783c908222f0a007c01b000e00545e281fb000a063c5e0802108222cac1e88bc28007001c00a8023008a000c0eb82d5004a0e5443640038036001400080bd23920b3c0038015008a006414f82a1235e04a410c801f001a1a2c31e858900c60bd4329813e8003006c003801511ae18f400b8187001200140218a6100aa000c1c58c41001e00743618001005201a430f843a8003001c00a8023000a085c13d86a300020f5c0a4401d8036001c10c800f0012008c00a863d23f210dc022802700060e2c02a802920ca00060038015000a076c000801c801f000c003800900aa005431e800f0b0a18648f78029987211ac2088bf0801f006c00480030716001c0028a61002a235c00b81870432008c00f802910da10d411b84e3019a00b43649087059601fa001c007002a18f40048cc30b0e000c0078dce8007006c0028007002a) (ReplayFast.packedGroup 3 0x1600289170236001c0368012800f006c0c2819f0026081c2428010800b245c000892102520014074861512150016009806d0021000e00080c3000600140008921124a2444487891b06521112002c01b0006038c48789231236001411081fd063e075c489813d02610016182811b0002355c490400380360862000c00700da001c0018001023e005431e8283049d000e0018005001205040954009800e0004004800d00da040a006c01b003e002409482df0e3e000400180070fea011410c85f1005602dc55640098006001c00a863d00020014004812b023e03f47a28283039e31042034009800a000c0ba8007008a)) (q (ReplayFast.packedGroup 2 0x40028003121e002c003849f1242246c7df865d00ca033c0b68915152a2432005c00b11ed000e005892300022484002800b001237cc18281d5093e0d4408d8925069a01ec48d80eb1ece0abc50982c3057e243440b800302ea244c3e986f71e7637e448e80e90d263612004c00506a204aa003c00b1245) (ReplayFast.packedGroup 1 0x20134210801b03f600240018007000a08f403f8c70800b001408d800123c22482003c001000d000e0008003000f077c0614003924a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25599 : (runProg 6 (evenMask 217) (s25599,get4 s25599 0) p25599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h64 h72 h76 h78 h80 h88 h102 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u40 := (R (R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104) u128 128)
  have good : Claims4 f s25599 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),(R (R Z5018 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u102 Z1972 102) u104 104),Z7216,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2787⟩,⟨⟨(R u1 Z195 1),(R (R Z4099 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1382,Z5408,Z1382,Z1382⟩,⟨Z2223,(R (R Z7565 u64 64) u128 128),Z2223,Z2223⟩,Z2990⟩,⟨⟨(R Z560 u76 76),Z4722,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,Z5782,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3098⟩,⟨⟨Z980,(R (R Z4936 u12 12) u76 76),Z980,Z980⟩,⟨(R u102 Z1750 102),Z6843,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2604 113),Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R (R Z5049 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z2040 39) 40),(R (R Z7282 u64 64) u128 128),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u39 Z310 39),Z4195,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1406,Z5508,Z1406,Z1406⟩,⟨Z2243,(R (R Z7633 u24 24) u88 88),Z2243,Z2243⟩,Z3018⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),Z5867,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7784,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3211⟩,⟨⟨Z1005,(R (R Z4955 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1815,Z6874,Z1815,Z1815⟩,Z2659,Z3581⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2156,Z7351,Z2156,Z2156⟩,Z2893⟩,⟨⟨(R u65 Z434 65),Z4358,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1428,Z5613,Z1428,Z1428⟩,⟨Z2279,(R (R Z7658 u24 24) u88 88),Z2279,Z2279⟩,Z3044⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4835 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z6773,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩,⟨⟨(R Z1041 u88 88),(R (R Z4977 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1834,(R (R Z7000 u64 64) u128 128),Z1834,Z1834⟩,Z2676,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4070 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,Z5322,Z1349,Z1349⟩,⟨Z2188,(R (R Z7506 u24 24) u88 88),Z2188,Z2188⟩,Z2962⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4527,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1463 u76 76),Z5701,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2322 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3067⟩,⟨⟨Z932,(R Z4901 u72 72),Z932,Z932⟩,⟨(R u80 Z1644 80),(R (R Z6819 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2552 113),Z3455⟩,⟨⟨Z1120,(R (R Z4998 u12 12) u76 76),Z1120,Z1120⟩,⟨(R Z1867 u104 104),Z7131,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2762,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),(R (R Z5037 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z7229 u24 24) u88 88),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u39 Z2797 39)⟩,⟨⟨(R u65 Z232 65),(R (R Z4105 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨Z2230,(R (R Z7573 u24 24) u88 88),Z2230,Z2230⟩,Z2994⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4731,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5844,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R (R Z7740 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z985,(R (R Z4940 u12 12) u76 76),Z985,Z985⟩,⟨Z1762,Z6849,Z1762,Z1762⟩,(R u113 Z2614 113),Z3538⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1266 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z7317,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z347 u72 72),Z4254,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1410,Z5547,Z1410,Z1410⟩,⟨Z2248,(R (R Z7638 u24 24) u88 88),Z2248,Z2248⟩,Z3029⟩,⟨⟨(R u80 Z813 80),(R Z4781 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z6726,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),(R (R Z7793 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1019,(R (R Z4961 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1820,(R (R Z6882 u64 64) u128 128),Z1820,Z1820⟩,Z2663,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,Z5273,Z1329,Z1329⟩,⟨Z2164,(R (R Z7361 u64 64) u128 128),Z2164,Z2164⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,Z5642,Z1440,Z1440⟩,⟨(R Z2292 u76 76),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3048⟩,⟨⟨Z894,(R Z4847 u72 72),Z894,Z894⟩,⟨(R u93 Z1593 93),Z6795,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z7850 u64 64) u128 128),Z2522,Z2522⟩,Z3337⟩,⟨⟨(R u93 Z1070 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,(R (R Z7083 u24 24) u88 88),Z1846,Z1846⟩,Z2680,Z3644⟩⟩,⟨⟨⟨Z139,(R (R Z4077 u12 12) u76 76),Z139,Z139⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨Z2199,Z7519,Z2199,Z2199⟩,Z2973⟩,⟨⟨Z512,Z4583,Z512,Z512⟩,⟨(R u29 Z1470 29),Z5712,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7704 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z941,(R (R Z4922 u12 12) u76 76),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6824 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3462⟩,⟨⟨Z1139,(R (R Z5002 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u102 Z2770 102),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5041 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u40 (R u39 Z1984 39) 40),Z7246,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u14 Z249 14),(R (R Z4110 u12 12) u76 76),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1393,Z5466,Z1393,Z1393⟩,⟨Z2235,Z7582,Z2235,Z2235⟩,Z2998⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5854,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2398 45),Z7757,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z991,(R (R Z4946 u12 12) u76 76),Z991,Z991⟩,⟨(R u39 Z1783 39),Z6853,(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2626,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u40 Z2852 40)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4306,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1414,Z5580,Z1414,Z1414⟩,⟨Z2256,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2256,Z2256⟩,Z3033⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4813 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),Z6739,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z7821,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z1029,(R (R Z4965 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u40 Z1824 40),(R (R Z6900 u64 64) u128 128),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2668,Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4054 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1337,Z5296,Z1337,Z1337⟩,⟨Z2178,(R (R Z7489 u24 24) u88 88),Z2178,Z2178⟩,(R u113 Z2939 113)⟩,⟨⟨(R u14 Z466 14),Z4458,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1446,Z5658,Z1446,Z1446⟩,⟨(R u45 Z2298 45),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3052⟩,⟨⟨Z920,(R Z4858 u72 72),Z920,Z920⟩,⟨Z1606,(R (R Z6805 u64 64) u128 128),Z1606,Z1606⟩,(R u49 Z2527 49),Z3361⟩,⟨⟨(R u93 Z1083 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z7109 u24 24) u88 88),Z1853,Z1853⟩,(R u113 Z2719 113),Z3715⟩⟩,⟨⟨⟨Z177,(R (R Z4082 u12 12) u76 76),Z177,Z177⟩,⟨Z1359,Z5376,Z1359,Z1359⟩,⟨Z2212,(R (R Z7530 u64 64) u128 128),Z2212,Z2212⟩,Z2982⟩,⟨⟨(R Z534 u12 12),Z4671,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5744,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2356 109),(R (R Z7717 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3080⟩,⟨⟨Z959,(R (R Z4926 u12 12) u76 76),Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2579 49),Z3467⟩,⟨⟨(R Z1144 u88 88),(R (R Z5008 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z7172 u64 64) u128 128),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u102 Z2774 102),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),(R (R Z5045 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z2036 39) 40),Z7254,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2820⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4115 u12 12) u76 76),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1400,Z5499,Z1400,Z1400⟩,⟨Z2239,(R (R Z7604 u64 64) u128 128),Z2239,Z2239⟩,Z3009⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4741 u12 12) u72 72) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5861,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z7776,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z998,(R (R Z4950 u12 12) u76 76),Z998,Z998⟩,⟨Z1801,Z6864,Z1801,Z1801⟩,Z2647,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,Z5234,Z1304,Z1304⟩,⟨Z2136,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z2136,Z2136⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u40 Z360 40),Z4346,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1420,Z5603,Z1420,Z1420⟩,⟨Z2271,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2271,Z2271⟩,Z3038⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4823 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z6754,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩,⟨⟨(R Z1036 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1829 40),(R (R Z6971 u24 24) u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2672,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4062 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1345,Z5310,Z1345,Z1345⟩,⟨Z2184,(R (R Z7500 u64 64) u128 128),Z2184,Z2184⟩,Z2953⟩,⟨⟨(R Z483 u12 12),Z4502,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1454,Z5693,Z1454,Z1454⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3060⟩,⟨⟨Z926,(R Z4865 u72 72),Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6813,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3427⟩,⟨⟨Z1114,(R (R Z4992 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1860,Z7119,Z1860,Z1860⟩,Z2736,Z3722⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4095 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1370,Z5399,Z1370,Z1370⟩,⟨Z2218,Z7552,Z2218,Z2218⟩,Z2986⟩,⟨⟨Z555,Z4703,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5775,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R (R Z7726 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3088⟩,⟨⟨Z969,(R (R Z4932 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1735 u38 38),Z6837,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2590 49),Z3498⟩,⟨⟨Z1148,(R (R Z5014 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u102 Z1968 102),Z7185,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2778,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),(R (R Z5019 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7224,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2792⟩,⟨⟨(R Z218 u13 13),(R (R Z4102 u12 12) u76 76),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1383,Z5409,Z1383,Z1383⟩,⟨Z2224,(R (R Z7567 u24 24) u88 88),Z2224,Z2224⟩,Z2991⟩,⟨⟨(R Z561 u76 76),Z4723,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z5784,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z7735,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z982,(R (R Z4937 u12 12) u76 76),Z982,Z982⟩,⟨(R u102 Z1751 102),Z6844,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2605 113),Z3528⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1200,(R (R Z5050 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u40 Z2047 40),(R (R Z7291 u64 64) u128 128),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u39 Z320 39),Z4198,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1407,Z5511,Z1407,Z1407⟩,⟨Z2244,(R (R Z7634 u24 24) u88 88),Z2244,Z2244⟩,Z3023⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1552 u78 78),Z5868,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2468 80),Z7785,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z1009,(R (R Z4956 u12 12) u76 76),Z1009,Z1009⟩,⟨(R Z1817 u103 103),Z6875,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2660,Z3582⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),Z88,Z88⟩,⟨Z1322,Z5248,Z1322,Z1322⟩,⟨Z2157,(R (R Z7352 u64 64) u128 128),Z2157,Z2157⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,Z5615,Z1431,Z1431⟩,⟨Z2280,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2280,Z2280⟩,Z3045⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6774,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3331⟩,⟨⟨Z1042,(R (R Z4978 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u40 Z1835 40),(R (R Z7008 u64 64) u128 128),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2677,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4071 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1350,Z5342,Z1350,Z1350⟩,⟨Z2189,(R (R Z7507 u24 24) u88 88),Z2189,Z2189⟩,Z2963⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4547,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1464 u76 76),Z5702,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7698,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3068⟩,⟨⟨Z933,(R Z4902 u72 72),Z933,Z933⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6820 u24 24) u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2553 113),Z3456⟩,⟨⟨(R Z1121 u24 24),(R (R Z4999 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1869 u104 104),Z7133,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u102 Z2763 102),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3857,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1174,(R (R Z5038 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u40 (R u39 Z1978 39) 40),(R (R Z7235 u24 24) u88 88),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,(R u39 Z2801 39)⟩,⟨⟨(R u65 Z233 65),(R (R Z4106 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z5426,Z1390,Z1390⟩,⟨Z2231,(R (R Z7574 u24 24) u88 88),Z2231,Z2231⟩,Z2995⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4734 u12 12) u72 72) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5845,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z7748,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z986,(R (R Z4941 u12 12) u76 76),Z986,Z986⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,(R u113 Z2615 113),Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),Z7318,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2840⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4262,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1411,Z5567,Z1411,Z1411⟩,⟨Z2250,(R (R Z7639 u24 24) u88 88),Z2250,Z2250⟩,Z3030⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4783 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R (R Z6730 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),(R (R Z7795 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3237 u61 61)⟩,⟨⟨Z1023,(R (R Z4962 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1821,(R (R Z6883 u64 64) u128 128),Z1821,Z1821⟩,Z2665,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4042 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,Z5275,Z1330,Z1330⟩,⟨Z2170,Z7364,Z2170,Z2170⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z452 65),Z4415,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1441,Z5644,Z1441,Z1441⟩,⟨(R Z2293 u76 76),(R (R Z7673 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3049⟩,⟨⟨Z906,(R Z4848 u72 72),Z906,Z906⟩,⟨(R u93 Z1594 93),Z6800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R u93 Z1076 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z7095 u24 24) u88 88),Z1847,Z1847⟩,(R u49 Z2682 49),Z3684⟩⟩,⟨⟨⟨Z160,(R (R Z4078 u12 12) u76 76),Z160,Z160⟩,⟨Z1356,Z5353,Z1356,Z1356⟩,⟨Z2209,(R (R Z7521 u64 64) u128 128),Z2209,Z2209⟩,Z2975⟩,⟨⟨Z525,Z4662,Z525,Z525⟩,⟨(R u29 Z1473 29),Z5713,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z7712,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3076⟩,⟨⟨Z943,(R (R Z4923 u12 12) u76 76),Z943,Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6825 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3463⟩,⟨⟨Z1140,(R (R Z5005 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7157 u64 64) u128 128),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2771,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R (R Z5042 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7247 u64 64) u128 128),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2815⟩,⟨⟨(R u14 Z261 14),(R (R Z4111 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1394,Z5469,Z1394,Z1394⟩,⟨Z2236,Z7585,Z2236,Z2236⟩,Z2999⟩,⟨⟨Z724,(R (R (R Z4738 u12 12) u72 72) u76 76),Z724,Z724⟩,⟨(R u29 Z1509 29),Z5856,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),(R (R Z7758 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z992,(R (R Z4947 u12 12) u76 76),Z992,Z992⟩,⟨Z1789,Z6854,Z1789,Z1789⟩,Z2628,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3899 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2867⟩,⟨⟨(R Z352 u103 103),Z4318,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1415,Z5588,Z1415,Z1415⟩,⟨Z2259,(R (R Z7643 u24 24) u88 88),Z2259,Z2259⟩,Z3034⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4814 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),Z6743,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z7830,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z1030,(R (R Z4967 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u40 Z1825 40),(R (R Z6947 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2669,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4055 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z5303,Z1341,Z1341⟩,⟨Z2179,Z7490,Z2179,Z2179⟩,(R Z2942 u125 125)⟩,⟨⟨(R u14 Z476 14),Z4462,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1448,Z5667,Z1448,Z1448⟩,⟨(R u45 Z2302 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3054⟩,⟨⟨Z921,(R Z4861 u72 72),Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6806 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3395⟩,⟨⟨Z1091,(R (R Z4989 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1854,(R (R Z7112 u24 24) u88 88),Z1854,Z1854⟩,(R u113 Z2720 113),Z3716⟩⟩,⟨⟨⟨Z183,(R (R Z4083 u12 12) u76 76),Z183,Z183⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨Z2213,Z7533,Z2213,Z2213⟩,Z2983⟩,⟨⟨(R Z536 u12 12),Z4682,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),Z5770,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7720,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3081⟩,⟨⟨Z960,(R (R Z4927 u12 12) u76 76),Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2586 49),Z3488⟩,⟨⟨(R Z1145 u88 88),(R (R Z5009 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z1957 102),Z7174,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2775,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),(R (R Z5046 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z7259,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2822⟩,⟨⟨Z300,(R (R Z4116 u12 12) u76 76),Z300,Z300⟩,⟨Z1401,Z5500,Z1401,Z1401⟩,⟨Z2240,Z7618,Z2240,Z2240⟩,Z3011⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z4744 u12 12) u72 72) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),Z5863,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z7780,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z999,(R (R Z4951 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1812 u103 103),(R (R Z6868 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2648,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨Z2150,Z7344,Z2150,Z2150⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R u40 Z366 40),Z4350,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1422,Z5610,Z1422,Z1422⟩,⟨Z2273,(R (R Z7653 u24 24) u88 88),Z2273,Z2273⟩,Z3041⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z6755,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7838,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩,⟨⟨(R Z1037 u88 88),(R (R Z4974 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1830 40),(R (R Z6972 u24 24) u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2673,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4063 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1346,Z5317,Z1346,Z1346⟩,⟨Z2185,(R (R Z7501 u24 24) u88 88),Z2185,Z2185⟩,Z2957⟩,⟨⟨Z495,Z4510,Z495,Z495⟩,⟨Z1457,Z5694,Z1457,Z1457⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3061⟩,⟨⟨Z927,(R Z4867 u72 72),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6814,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3451⟩,⟨⟨(R Z1116 u24 24),(R (R Z4995 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1864,Z7124,Z1864,Z1864⟩,Z2749,Z3733⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4096 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1374,Z5400,Z1374,Z1374⟩,⟨Z2219,(R (R Z7556 u64 64) u128 128),Z2219,Z2219⟩,Z2987⟩,⟨⟨Z556,Z4708,Z556,Z556⟩,⟨(R u93 Z1490 93),Z5777,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7729 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3092⟩,⟨⟨Z970,(R (R Z4933 u12 12) u76 76),Z970,Z970⟩,⟨Z1736,(R (R Z6838 u64 64) u128 128),Z1736,Z1736⟩,(R u49 Z2591 49),Z3500⟩,⟨⟨Z1160,(R (R Z5015 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u102 Z1969 102),Z7186,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u102 Z2779 102),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1171 u24 24),(R (R Z5020 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z7225,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u39 Z2795 39)⟩,⟨⟨(R u65 Z221 65),(R (R Z4103 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1384,Z5410,Z1384,Z1384⟩,⟨Z2225,(R (R Z7569 u24 24) u88 88),Z2225,Z2225⟩,Z2992⟩,⟨⟨(R Z562 u76 76),Z4726,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5842,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z7738,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z983,(R (R Z4938 u12 12) u76 76),Z983,Z983⟩,⟨(R u102 Z1755 102),Z6845,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2612 113),Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R Z5051 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u40 Z2049 40),Z7307,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z2837 u103 103)⟩,⟨⟨Z340,Z4199,Z340,Z340⟩,⟨Z1408,Z5522,Z1408,Z1408⟩,⟨Z2245,(R (R Z7636 u24 24) u88 88),Z2245,Z2245⟩,Z3026⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1553,Z5870,Z1553,Z1553⟩,⟨(R u80 Z2474 80),(R (R Z7786 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z1017,(R (R Z4959 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1818,(R (R Z6877 u64 64) u128 128),Z1818,Z1818⟩,Z2661,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4022 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,Z5253,Z1323,Z1323⟩,⟨Z2159,Z7353,Z2159,Z2159⟩,(R Z2916 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),Z5616,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2282,(R (R Z7667 u24 24) u88 88),Z2282,Z2282⟩,Z3046⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4839 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z6793,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3333⟩,⟨⟨(R u29 Z1044 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1836 40),(R (R Z7026 u64 64) u128 128),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2678,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4074 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1353,Z5345,Z1353,Z1353⟩,⟨Z2197,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z2197,Z2197⟩,Z2965⟩,⟨⟨(R Z509 u76 76),Z4565,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1465 u76 76),Z5704,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2330 45),Z7701,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3072⟩,⟨⟨Z934,(R Z4903 u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6822 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3458⟩,⟨⟨Z1127,(R (R Z5000 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1870 u104 104),Z7139,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2764,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R (R Z5039 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,(R u39 Z2803 39)⟩,⟨⟨(R Z244 u77 77),(R (R Z4107 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨Z2232,(R (R Z7576 u24 24) u88 88),Z2232,Z2232⟩,Z2996⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4735 u12 12) u72 72) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5846,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7753 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3158⟩,⟨⟨Z988,(R (R Z4942 u12 12) u76 76),Z988,Z988⟩,⟨(R u39 Z1770 39),Z6851,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2616 113),Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u40 Z2843 40)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4266,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,Z5578,Z1412,Z1412⟩,⟨Z2253,(R (R Z7640 u24 24) u88 88),Z2253,Z2253⟩,Z3031⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4794 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R (R Z6736 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z1024,(R (R Z4963 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1822,Z6884,Z1822,Z1822⟩,Z2666,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1335,Z5293,Z1335,Z1335⟩,⟨Z2176,(R (R Z7369 u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z455 u77 77),Z4442,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1443,Z5645,Z1443,Z1443⟩,⟨(R Z2294 u76 76),(R (R Z7674 u24 24) u88 88),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3050⟩,⟨⟨Z907,(R Z4852 u72 72),Z907,Z907⟩,⟨(R u93 Z1595 93),Z6801,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2525 49),Z3352⟩,⟨⟨(R u93 Z1077 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z7107 u24 24) u88 88),Z1848,Z1848⟩,(R u113 Z2708 113),Z3708⟩⟩,⟨⟨⟨Z164,(R (R Z4079 u12 12) u76 76),Z164,Z164⟩,⟨Z1357,Z5358,Z1357,Z1357⟩,⟨Z2210,Z7522,Z2210,Z2210⟩,Z2978⟩,⟨⟨Z530,Z4666,Z530,Z530⟩,⟨(R u29 Z1474 29),Z5715,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7715,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z953,(R (R Z4924 u12 12) u76 76),Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6826 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3464⟩,⟨⟨(R Z1142 u88 88),(R (R Z5006 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7162 u64 64) u128 128),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u102 Z2772 102),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z5043 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u39 Z2003 39),Z7248,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2817⟩,⟨⟨(R u102 Z283 102),(R (R Z4112 u12 12) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1395,Z5493,Z1395,Z1395⟩,⟨Z2237,(R (R Z7587 u64 64) u128 128),Z2237,Z2237⟩,Z3005⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z4739 u12 12) u72 72) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5857,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2411 109),(R (R Z7762 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z993,(R (R Z4948 u12 12) u76 76),Z993,Z993⟩,⟨Z1799,(R (R Z6855 u64 64) u128 128),Z1799,Z1799⟩,Z2645,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),Z5231,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z354,Z4322,Z354,Z354⟩,⟨Z1417,Z5593,Z1417,Z1417⟩,⟨Z2269,(R (R Z7645 u24 24) u88 88),Z2269,Z2269⟩,Z3035⟩,⟨⟨Z830,(R Z4816 u72 72),Z830,Z830⟩,⟨(R u29 Z1567 29),Z6746,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3263 u125 125)⟩,⟨⟨Z1031,(R (R Z4968 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1827,(R (R Z6959 u24 24) u88 88),Z1827,Z1827⟩,Z2670,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4057 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1343,Z5304,Z1343,Z1343⟩,⟨Z2182,Z7495,Z2182,Z2182⟩,Z2946⟩,⟨⟨(R u14 Z477 14),Z4466,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1450,Z5668,Z1450,Z1450⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3055⟩,⟨⟨Z922,(R Z4863 u72 72),Z922,Z922⟩,⟨(R (R Z1628 u24 24) u64 64),Z6807,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3417⟩,⟨⟨Z1095,(R (R Z4990 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1858,(R (R Z7114 u24 24) u88 88),Z1858,Z1858⟩,(R Z2731 u125 125),Z3718⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4084 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1368,Z5380,Z1368,Z1368⟩,⟨Z2214,(R (R Z7538 u64 64) u128 128),Z2214,Z2214⟩,Z2984⟩,⟨⟨Z550,Z4686,Z550,Z550⟩,⟨(R u93 Z1485 93),Z5772,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z7721,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3086⟩,⟨⟨Z967,(R (R Z4930 u12 12) u76 76),Z967,Z967⟩,⟨Z1712,Z6833,Z1712,Z1712⟩,(R u49 Z2588 49),Z3489⟩,⟨⟨Z1146,(R (R Z5010 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u102 Z1960 102),Z7175,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u102 Z2776 102),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z2038 39) 40),(R (R Z7264 u64 64) u128 128),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2828⟩,⟨⟨Z308,(R (R Z4118 u12 12) u76 76),Z308,Z308⟩,⟨Z1402,Z5501,Z1402,Z1402⟩,⟨Z2241,(R (R Z7622 u64 64) u128 128),Z2241,Z2241⟩,Z3012⟩,⟨⟨(R Z750 u13 13),(R (R (R Z4745 u12 12) u72 72) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1531 93),Z5865,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z1003,(R (R Z4953 u12 12) u76 76),Z1003,Z1003⟩,⟨(R Z1813 u103 103),Z6869,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2649,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3990 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1315,Z5240,Z1315,Z1315⟩,⟨Z2151,Z7346,Z2151,Z2151⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4354,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1424,Z5611,Z1424,Z1424⟩,⟨Z2274,(R (R Z7654 u24 24) u88 88),Z2274,Z2274⟩,Z3042⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩,⟨⟨(R Z1038 u88 88),(R (R Z4975 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1831 40),(R (R Z6973 u24 24) u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2674,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4066 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨Z2186,(R (R Z7503 u24 24) u88 88),Z2186,Z2186⟩,Z2958⟩,⟨⟨Z505,Z4513,Z505,Z505⟩,⟨(R Z1460 u76 76),Z5699,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3062⟩,⟨⟨Z930,(R Z4886 u72 72),Z930,Z930⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3452⟩,⟨⟨(R Z1118 u24 24),(R (R Z4996 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u104 104),(R (R Z7127 u64 64) u128 128),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2752,Z3735⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4097 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1380,Z5401,Z1380,Z1380⟩,⟨Z2220,(R (R Z7560 u64 64) u128 128),Z2220,Z2220⟩,Z2988⟩,⟨⟨Z557,Z4715,Z557,Z557⟩,⟨(R u93 Z1493 93),Z5779,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7730,Z2382,Z2382⟩,Z3093⟩,⟨⟨Z971,(R (R Z4934 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1737 u38 38),Z6841,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2602 113),Z3503⟩,⟨⟨Z1161,(R (R Z5016 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u102 Z1970 102),Z7202,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u102 Z2780 102),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),(R (R Z5036 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1975 102),(R (R Z7227 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2796⟩,⟨⟨(R u65 Z227 65),(R (R Z4104 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1385,Z5415,Z1385,Z1385⟩,⟨Z2229,(R (R Z7572 u24 24) u88 88),Z2229,Z2229⟩,Z2993⟩,⟨⟨(R Z563 u76 76),Z4730,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5843,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7739,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z984,(R (R Z4939 u12 12) u76 76),Z984,Z984⟩,⟨(R u102 Z1756 102),(R (R Z6847 u64 64) u128 128),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2613 113),Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z7311,Z2083,Z2083⟩,(R Z2838 u103 103)⟩,⟨⟨Z343,Z4247,Z343,Z343⟩,⟨Z1409,Z5544,Z1409,Z1409⟩,⟨Z2247,(R (R Z7637 u24 24) u88 88),Z2247,Z2247⟩,Z3028⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4750 u12 12) u72 72) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z6719 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7790 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1018,(R (R Z4960 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u40 Z1819 40),(R (R Z6880 u64 64) u128 128),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2662,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4026 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨Z2161,Z7356,Z2161,Z2161⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),Z4374,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1439 u12 12),Z5633,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2285,(R (R Z7671 u24 24) u88 88),Z2285,Z2285⟩,Z3047⟩,⟨⟨Z883,(R Z4846 u72 72),Z883,Z883⟩,⟨(R u93 Z1592 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3335⟩,⟨⟨(R u29 Z1057 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1837 40),(R (R Z7056 u24 24) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2679,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4075 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1354,Z5349,Z1354,Z1354⟩,⟨Z2198,Z7516,Z2198,Z2198⟩,Z2970⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4567,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z5710,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z7703,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z936,(R (R Z4921 u12 12) u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6823 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3460⟩,⟨⟨Z1128,(R (R Z5001 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1871,Z7143,Z1871,Z1871⟩,(R u102 Z2768 102),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,(R (R Z5040 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7245,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,(R u39 Z2804 39)⟩,⟨⟨Z247,(R (R Z4108 u12 12) u76 76),Z247,Z247⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2233,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2233,Z2233⟩,Z2997⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z4736 u12 12) u72 72) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),Z5850,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7756,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z989,(R (R Z4945 u12 12) u76 76),Z989,Z989⟩,⟨(R u39 Z1782 39),Z6852,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2617 113),Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7331 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u40 Z2846 40)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4295,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1413,Z5579,Z1413,Z1413⟩,⟨Z2254,(R (R Z7641 u24 24) u88 88),Z2254,Z2254⟩,Z3032⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4811 u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),Z6738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7820,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z1025,(R (R Z4964 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u40 Z1823 40),Z6890,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2667,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4046 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1336,Z5295,Z1336,Z1336⟩,⟨Z2177,(R (R Z7397 u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,Z4446,Z459,Z459⟩,⟨Z1444,Z5653,Z1444,Z1444⟩,⟨(R u45 Z2297 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3051⟩,⟨⟨Z908,(R Z4856 u72 72),Z908,Z908⟩,⟨Z1604,Z6802,Z1604,Z1604⟩,(R u49 Z2526 49),Z3355⟩,⟨⟨(R u93 Z1082 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z7108 u24 24) u88 88),Z1852,Z1852⟩,(R u113 Z2713 113),Z3710⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4081 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1358,Z5363,Z1358,Z1358⟩,⟨Z2211,Z7525,Z2211,Z2211⟩,Z2979⟩,⟨⟨Z531,Z4667,Z531,Z531⟩,⟨(R u29 Z1477 29),Z5716,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7716,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z957,(R (R Z4925 u12 12) u76 76),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2577 49),Z3465⟩,⟨⟨(R Z1143 u88 88),(R (R Z5007 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7169 u64 64) u128 128),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,Z2773,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R (R Z5044 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u40 (R u39 Z2035 39) 40),Z7251,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2818⟩,⟨⟨(R u102 Z292 102),(R (R Z4114 u12 12) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨Z2238,(R (R Z7596 u64 64) u128 128),Z2238,Z2238⟩,Z3006⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4740 u12 12) u72 72) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5859,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z997,(R (R Z4949 u12 12) u76 76),Z997,Z997⟩,⟨Z1800,Z6863,Z1800,Z1800⟩,Z2646,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1299 93),Z5232,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R (R Z7341 u24 24) u88 88),Z2133,Z2133⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u40 Z357 40),Z4342,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1418,Z5598,Z1418,Z1418⟩,⟨Z2270,(R (R Z7646 u24 24) u88 88),Z2270,Z2270⟩,Z3037⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4822 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z6747 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩,⟨⟨Z1035,(R (R Z4969 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1828,Z6960,Z1828,Z1828⟩,Z2671,Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4058 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,Z5306,Z1344,Z1344⟩,⟨Z2183,Z7496,Z2183,Z2183⟩,Z2952⟩,⟨⟨(R u14 Z478 14),Z4490,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1452,Z5671,Z1452,Z1452⟩,⟨(R u109 Z2313 109),(R (R Z7683 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3056⟩,⟨⟨Z923,(R Z4864 u72 72),Z923,Z923⟩,⟨(R (R Z1629 u16 16) u64 64),Z6812,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3424⟩,⟨⟨Z1102,(R (R Z4991 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1859,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1859,Z1859⟩,Z2734,Z3719⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4094 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1369,Z5381,Z1369,Z1369⟩,⟨Z2217,(R (R Z7551 u64 64) u128 128),Z2217,Z2217⟩,Z2985⟩,⟨⟨Z551,Z4687,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5774,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7722 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3087⟩,⟨⟨Z968,(R (R Z4931 u12 12) u76 76),Z968,Z968⟩,⟨Z1727,Z6836,Z1727,Z1727⟩,(R u49 Z2589 49),Z3495⟩,⟨⟨(R Z1147 u88 88),(R (R Z5011 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1967 102),Z7177,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u102 Z2777 102),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),(R (R Z5048 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7275,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2831⟩,⟨⟨(R u39 Z309 39),(R (R Z4119 u12 12) u76 76),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1403,Z5502,Z1403,Z1403⟩,⟨Z2242,(R (R Z7632 u64 64) u128 128),Z2242,Z2242⟩,Z3016⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z5866,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z7782,Z2435,Z2435⟩,(R Z3209 u125 125)⟩,⟨⟨Z1004,(R (R Z4954 u12 12) u76 76),Z1004,Z1004⟩,⟨(R Z1814 u103 103),(R (R Z6873 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2650,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,Z5244,Z1317,Z1317⟩,⟨Z2152,Z7350,Z2152,Z2152⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4356,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,Z5612,Z1426,Z1426⟩,⟨Z2276,(R (R Z7655 u24 24) u88 88),Z2276,Z2276⟩,Z3043⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z6769,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z7840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩,⟨⟨(R Z1040 u88 88),(R (R Z4976 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1833,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1833,Z1833⟩,Z2675,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4067 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,Z5321,Z1348,Z1348⟩,⟨Z2187,(R (R Z7505 u24 24) u88 88),Z2187,Z2187⟩,Z2959⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4515,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1462 u76 76),Z5700,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2319 109),Z7691,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3066⟩,⟨⟨Z931,(R Z4887 u72 72),Z931,Z931⟩,⟨(R u80 Z1638 80),(R (R Z6818 u24 24) u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2551 113),Z3454⟩,⟨⟨(R Z1119 u24 24),(R (R Z4997 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u104 104),Z7128,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2757 u38 38),Z3737⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4098 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1381,Z5404,Z1381,Z1381⟩,⟨Z2222,(R (R Z7563 u64 64) u128 128),Z2222,Z2222⟩,Z2989⟩,⟨⟨(R Z559 u76 76),Z4716,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5780,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2383 45),(R (R Z7731 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3094⟩,⟨⟨Z979,(R (R Z4935 u12 12) u76 76),Z979,Z979⟩,⟨(R u102 Z1749 102),Z6842,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2603 113),Z3506⟩,⟨⟨Z1167,(R (R Z5017 u12 12) u76 76),Z1167,Z1167⟩,⟨(R (R u102 Z1971 102) u104 104),Z7212,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2782,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25599 ok25599)
