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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436585662906428) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 16107044899) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295834821) (lf 9371954882630858309662) (lf 14295834821) (lf 14295834821)) (node (lf 16443613413) (lf 8707836062781040951318) (lf 16443613413) (lf 16443613413))) (node (node (lf 40133315338247) (lf 3260709) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852390) (lf 1080980471888609364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1941645) (lf 7822320306140008218676) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 129756868477016) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908614) (lf 3424599) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633159703) (lf 92369580261406) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 101164197019656) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 135255500439656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1288081172555022350) (lf 3473791) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 65428660084791))) (node (node (node (lf 1597579) (lf 140204243140798) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 878297595452440606) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1035945575462789314) (lf 9371846801737359360040) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 9002902910864219226148) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631238) (lf 3457327) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3691421747) (lf 86871082516496) (lf 3691421747) (lf 3691421747)) (node (lf 1974417) (lf 9371954895824997842998) (lf 1974417) (lf 1974417)) (node (lf 132507057873069) (lf 9002893914660080746552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8707745983091911983112) (lf 1777753) (lf 1777753)) (lf 2007157)) (node (node (lf 15033958558) (lf 954842291477438480) (lf 15033958558) (lf 15033958558)) (node (lf 1135012671898681516) (lf 131954818023496) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587351) (lf 8781623034677966864398) (lf 17114587351) (lf 17114587351)) (lf 140204310421719))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 954857689941966892) (lf 7181033515) (lf 7181033515)) (node (lf 12101460469257547055112) (lf 9298023798844391161900) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454243913) (lf 1359910) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95117487743115) (lf 3473723) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 7379409277394614468624) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211051) (lf 8781541999571487998020) (lf 7584211051) (lf 7584211051))) (node (node (lf 116558232961156) (lf 3408241) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023593) (lf 116559775957036) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762043081) (lf 127552476479496) (lf 136903762043081) (lf 136903762043081)) (lf 112434676557187076642734132)) (node (node (lf 88255274414891845003001860) (lf 11544059948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 136354475212896) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 9076545763175022510100) (lf 843843) (lf 843843)) (lf 66528440393785))) (node (node (node (lf 4764852231) (lf 3277079) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 1144013272338382900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906121) (lf 8265096203806836424750) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 135252279214136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750407) (lf 3162439) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996881045) (lf 7379508356586416799760) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 8707529810309797806088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 8781623065464292442182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116998273120780456) (lf 138550143057966) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810643) (lf 90169349013516) (lf 1810643) (lf 1810643)) (lf 134705544077493)) (node (node (lf 30239724216359) (lf 13087801408) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 7895990176750040891422) (lf 106115624304824) (lf 106115624304824)) (node (lf 1597603) (lf 134150351650836) (lf 1597603) (lf 1597603)) (lf 136905775456473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104597409980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 16644333688) (lf 1384489) (lf 1384489)) (node (lf 14295801989) (lf 8264916056523206393896) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91277957943849737030778894) (lf 1144030862041055299) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449698319) (lf 8265096207105371308084) (lf 7449698319) (lf 7449698319)) (node (lf 16040943787) (lf 1769560) (lf 16040943787) (lf 16040943787))) (node (node (lf 149534722342924) (lf 3277145) (lf 149534722342924) (lf 149534722342924)) (node (lf 93696104730988573316399126) (lf 100066161770526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 127552476479496) (lf 135804116164807) (lf 135804116164807)) (node (lf 1990771) (lf 135256305746036) (lf 1990771) (lf 1990771))) (node (node (lf 10671546511) (lf 116561319460899) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 108861181181966) (lf 794719) (lf 794719)) (lf 113039213253971786519461942))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1080971123556745246) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 9150593959243499175976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 8707908128071660404772) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3391797) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 98965710602256) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 9298059838636526469184) (lf 7718215763) (lf 7718215763)) (node (lf 139104396091621) (lf 9002902921859335503928) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161436819) (lf 3228003) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 116559507521576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (lf 68727329415253)) (node (node (lf 303139) (lf 1080943082922860560) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 117661971955796) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 134149948997646) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310323383))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 1116987276527599660) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 9371846803936382615596) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 8707836071577133973542) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731940485) (lf 3375425) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 8264898028930557345808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 9150666047623862812768) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856897071) (lf 8707836088069808390212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (node (lf 101717107974313) (lf 136350985551916) (lf 101717107974313) (lf 101717107974313)) (node (lf 1117015867454570708) (lf 134149546344456) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 139104664576213)) (node (node (lf 125905692598437) (lf 13087653934) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 129752305074196) (lf 1990885) (lf 1990885)) (lf 66528306077785))) (node (node (node (lf 9597689991) (lf 3473693) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 1116992774085738550) (lf 130304812884133) (lf 130304812884133)) (node (lf 614411) (lf 8265105211006091182126) (lf 614411) (lf 614411)) (node (lf 128108474212521) (lf 127556503011396) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 3375433) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 8855256889685120040976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 9003074066341757288518) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 3219847) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 109963242962996) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 107761535320076) (lf 1728715) (lf 1728715)) (lf 9150688575524852891828)) (node (node (lf 88858040197222780681601030) (lf 13423370312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7896017198347805163550) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 9076536757075279380502) (lf 7047258181) (lf 7047258181)) (lf 136905641238713)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 16912769148) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839069255) (lf 8264961092519480180776) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 127554355527716) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454791) (lf 3457321) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262753647902734) (lf 9371954894725486215220) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 62129722712109) (lf 130857722298476) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731956873) (lf 3440987) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091735) (lf 117658348077086) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 7231952413996934955016) (lf 122609976533143) (lf 122609976533143)) (lf 13651122103080490516530)) (node (node (lf 14966579343) (lf 734173610343907344) (lf 14966579343) (lf 14966579343)) (node (lf 8389107757) (lf 123158187999296) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 130851414065166) (lf 8523604055) (lf 8523604055)) (lf 136905775538391))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 828755251310133384) (lf 1144001175226966046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9372080988917983051816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 134151425392676) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 3408183) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308920467) (lf 116557896908816) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9298113886230101524552) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 127555697705016) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704425491) (lf 3178857) (lf 5704425491) (lf 5704425491)) (node (lf 31339772813353) (lf 136350717116456) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 9002902895471056437256) (lf 66526963769429) (lf 66526963769429)) (lf 66528306044981)) (node (node (lf 1351843) (lf 1135014318145765392) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 138552693194836) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818520) (lf 6789077440436839301140) (lf 193520556818520) (lf 193520556818520)) (lf 9372063017957968363702))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 954870335063883822) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9150593961442522431532) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 129753513033766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3506497) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9297933711458680799248) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007239381) (lf 9372081028500401651824) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523735147) (lf 8707908145663846449220) (lf 8523735147) (lf 8523735147))) (node (node (lf 47830836371463) (lf 3277173) (lf 47830836371463) (lf 47830836371463)) (node (lf 136901614297257) (lf 100067235512366) (lf 136901614297257) (lf 136901614297257)) (node (lf 778333) (lf 6051198665889813790732) (lf 778333) (lf 778333)) (lf 139104933028053)) (node (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 139654889193596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 101165002326036) (lf 1990887) (lf 1990887)) (lf 13872496543863466164312))) (node (node (node (lf 10134610055) (lf 3408159) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 900825483422752832) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1941707) (lf 9371954891426951331886) (lf 1941707) (lf 1941707)) (node (lf 9150666052579048063176) (lf 1605700) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96216999387271) (lf 3440975) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 8855391997673941401616) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 8707601867903835865096) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144045712696983726) (lf 8707908156658962727000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870385950048390) (lf 3441021) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 131953475846196) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 135249326424076) (lf 794717) (lf 794717)) (lf 66528440377431)) (node (node (lf 100617059377319) (lf 14362001443) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 9297978755151535980574) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 107762206408726) (lf 7315693605) (lf 7315693605)) (lf 1121531563521933496)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 17046986878) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 7896107275837910876200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 101166076067876) (lf 7986864231) (lf 7986864231))) (node (node (lf 756683911430455428) (lf 3391789) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 1135043458626453624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974473) (lf 8855337975369133785142) (lf 1974473) (lf 1974473)) (node (lf 13429734148749317144620) (lf 2015350) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187981) (lf 3408225) (lf 1187981) (lf 1187981)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 101164197019656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880275)) (node (node (lf 15101075615) (lf 878297594512916496) (lf 15101075615) (lf 15101075615)) (node (lf 16980123837) (lf 139650862661696) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 8781532962685419290638) (lf 8523603999) (lf 8523603999)) (lf 140204444672183))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 900812295390167080) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 118758396592166) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957189) (lf 3178809) (lf 1140957189) (lf 1140957189)) (node (lf 29140480991253) (lf 136349106503696) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9298276015816687157320) (lf 1744981) (lf 1744981)) (node (lf 15906676909) (lf 135252279214136) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 3244397) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 98967589650476) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509781) (lf 8781623031379431981064) (lf 123709622509781) (lf 123709622509781)) (lf 68727329169461)) (node (node (lf 1351717) (lf 10603749406) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 136353804124246) (lf 12953575607) (lf 12953575607)) (node (lf 1843417) (lf 90169885884436) (lf 1843417) (lf 1843417)) (lf 9372058511608756486326))) (node (node (node (lf 2617319431) (lf 3490065) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 954870335466537012) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 9372080991117006307372) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 118759604551736) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154255887) (lf 3195205) (lf 3154255887) (lf 3154255887)) (node (lf 134702859493557) (lf 8855220860888101011472) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 78074452492296) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735787) (lf 134153572876356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256777044238822162438) (lf 3342711) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184553) (lf 117659421818926) (lf 136902151184553) (lf 136902151184553)) (node (lf 778315) (lf 7305577262904345001996) (lf 778315) (lf 778315)) (lf 136905641074869)) (node (node (lf 8412490009117514285188) (lf 13087719478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 7379472335485979164702) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 9002983966861419020308) (lf 1925315) (lf 1925315)) (lf 13872496543862660726840))) (node (node (node (lf 13355901063) (lf 3522847) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 963880277192015907) (lf 25841409253391) (lf 25841409253391)) (node (lf 1941701) (lf 8264961099116549947444) (lf 1941701) (lf 1941701)) (node (lf 9150666052579047833768) (lf 134153707094086) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6420178585566483398790) (lf 3375445) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 9150666003643397701648) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 91268592222216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662171752) (lf 130856380121176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 156136825651212) (lf 3359103) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564843) (lf 105565330604086) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 8707836057283482812428) (lf 15101305045) (lf 15101305045)) (lf 66528440279095)) (node (node (lf 127005875314855) (lf 15033172003) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868501719538221060) (lf 9150548917749667250206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709733) (lf 135249997512726) (lf 15906709733) (lf 15906709733)) (lf 1121530463204868280))))) (node (node (node (node (node (lf 155653) (lf 1711436585126035516) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 16107462768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 7379472340983537303592) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 118757322850326) (lf 15906676933) (lf 15906676933))) (node (node (lf 40133315338245) (lf 3309861) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142328842320922066958) (lf 1117009266760155220) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14832672909) (lf 7896107282434980642868) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 130856380121176) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3490135) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 107761266884616) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194345) (lf 134156257230956) (lf 16175194345) (lf 16175194345))) (node (node (lf 1288081174635470870) (lf 3506559) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 90169483231246) (lf 2072797) (lf 2072797)) (lf 69826975162455))) (node (node (node (lf 1335443) (lf 140203706269886) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 819744752982736926) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 8855392010868080934952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 108862657576996) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631236) (lf 3506479) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7717969971) (lf 92368640737296) (lf 7717969971) (lf 7717969971)) (node (lf 131956429357200) (lf 9298276005921082507318) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980484331) (lf 107764488110136) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3539297) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 100066832859176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 8781532959386884407304) (lf 53332287348821) (lf 53332287348821)) (lf 68727597867123)) (node (node (lf 123158188507280) (lf 954870333050617872) (lf 123158188507280) (lf 123158188507280)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 118756785979406) (lf 14967038111) (lf 14967038111)) (lf 140204310421687))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 954870334929666092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532535098123517960) (lf 7822320301741961707564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454243881) (lf 101166210285606) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940491) (lf 3506491) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 8855148803294062952464) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 9371954912317672259668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856929839) (lf 9002902928456405270596) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 116560313360530) (lf 3457393) (lf 116560313360530) (lf 116560313360530)) (node (lf 11511308765289750364200) (lf 117659287601196) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 136904298930389) (lf 9003074032256896827400) (lf 136904298930389) (lf 136904298930389)) (lf 139104933028083)) (node (node (lf 88255274414894044026257412) (lf 13087637548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 66528440295513))) (node (node (node (lf 2617434119) (lf 3375389) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 954870335600754742) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262138234951729288) (lf 8855392014166615818286) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 1507384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080497671) (lf 3211591) (lf 2080497671) (lf 2080497671)) (node (lf 134702322458773) (lf 7822230214356251344912) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 81372987424776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485231) (lf 9002983994349209714758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 3506553) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120764072) (lf 139649654702126) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810635) (lf 91268860657676) (lf 1810635) (lf 1810635)) (lf 9298276040563618513108)) (node (node (lf 30239724199943) (lf 13422362659) (lf 30239724199943) (lf 30239724199943)) (node (lf 1597507) (lf 8264925058224903012382) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 6125057705276382412822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136905775456441)))) (node (node (node (node (lf 1106053) (lf 139104597278908) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 16643981379) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369543813) (lf 9371720700947792756776) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 101166076067876) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152082650513412) (lf 3260711) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 1117010366271782998) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449862159) (lf 9298122882434240004148) (lf 7449862159) (lf 7449862159)) (node (lf 1071986469458493610) (lf 129757942218856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 149534722342920) (lf 3342681) (lf 149534722342920) (lf 149534722342920)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 129751499767816) (lf 118211661586583) (lf 118211661586583)) (lf 7986913395)) (node (node (lf 12819095703) (lf 10939924496) (lf 12819095703) (lf 12819095703)) (node (lf 499765) (lf 109964048269376) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 118756785979406) (lf 8523620447) (lf 8523620447)) (lf 113038991888536552793096246))) (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1134993975838007326) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 127554355527716) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3424565) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 100065222246416) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 9371846814931498893376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177957) (lf 108863999754296) (lf 16175177957) (lf 16175177957))) (node (node (lf 945853788350218387) (lf 3309923) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 8560181037701221892104) (lf 66526963769431) (lf 66526963769431)) (lf 68727329415221)) (node (node (lf 319523) (lf 1116982327450206224) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 123159530176596) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 6051207677487115059220) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310192311))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1135001675037114412) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 9371900847131911159852) (lf 14564270279) (lf 14564270279)) (node (lf 62129453998121) (lf 118758396592166) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11611021453) (lf 3408193) (lf 11611021453) (lf 11611021453)) (node (lf 101716973740197) (lf 8855193839290336739344) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 9372026976508780085344) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523751535) (lf 8781623064364780814404) (lf 8523751535) (lf 8523751535))) (node (node (lf 30238650327059) (lf 3391859) (lf 30238650327059) (lf 30238650327059)) (node (lf 136901614297269) (lf 138550008840236) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117012018962530504) (lf 135249057988616) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 139104664576181)) (node (node (lf 99517145063557) (lf 12080021539) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 139654083887216) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (lf 66528306077753))) (node (node (node (lf 10134560903) (lf 3490077) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 1135007169977540662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 8855446057362144362542) (lf 1925323) (lf 1925323)) (node (lf 136905372803273) (lf 129755526299716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87420906365067) (lf 3457353) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 9297978747454954586128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 6789140484234552836104) (lf 65426915254343) (lf 65426915254343)) (node (lf 1080995317913796782) (lf 129755660517446) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 819742003734659206) (lf 3375485) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 116560312827956) (lf 516139) (lf 516139)) (node (lf 122060556353738) (lf 108861046964236) (lf 122060556353738) (lf 122060556353738)) (lf 9298262528114529304756)) (node (node (lf 88859811084653856798556166) (lf 14228414548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 7896026205547059920926) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 90170020102166) (lf 7047258149) (lf 7047258149)) (lf 136905641107641)))) (node (node (node (node (lf 1597573) (lf 1720444884563640414) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 16912449603) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912925767) (lf 8855256902879259574312) (lf 6912925767) (lf 6912925767)) (node (lf 7986815079) (lf 129753378816036) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454789) (lf 3162411) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 1144037463741677664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504262754990112782) (lf 9372062981116543303732) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68727060930661) (lf 1933420) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187983) (lf 3539291) (lf 1187983) (lf 1187983)) (node (lf 135802505339063) (lf 123155906297886) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 7305739390291907379208) (lf 135804116066455) (lf 135804116066455)) (lf 16577896691)) (node (node (lf 999903581552427150) (lf 878288798419763216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1024061) (lf 131954281152576) (lf 1024061) (lf 1024061)) (node (lf 6376054815) (lf 135249460641806) (lf 6376054815) (lf 6376054815)) (lf 136905775538359))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468516) (lf 1144021518340046878) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 7822203208151649861676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 117657408552976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 8855401035659521736776) (lf 16309215443) (lf 16309215443)) (node (lf 16175177901) (lf 129754720993336) (lf 16175177901) (lf 16175177901))) (node (node (lf 3556941829) (lf 3211625) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136309) (lf 138549740404776) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 108860778528776) (lf 66526426865737) (lf 66526426865737)) (lf 66528305913909)) (node (node (lf 1368227) (lf 1144003925214478352) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 139652204838996) (lf 4228243487) (lf 4228243487)) (node (lf 193520556802136) (lf 9002686729286012026900) (lf 193520556802136) (lf 193520556802136)) (lf 9372063017957968232630))) (node (node (node (lf 1105927) (lf 3375377) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1135002774548742190) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 9298167914032467279916) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 134151559610406) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973575) (lf 3522881) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 6641611572038928285712) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 5460866824533992112136) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735143) (lf 127556503011396) (lf 8523735143) (lf 8523735143))) (node (node (lf 47832447049751) (lf 3309941) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 105564793733166) (lf 106115288703145) (lf 106115288703145)) (node (lf 761939) (lf 6124985642184786214924) (lf 761939) (lf 761939)) (lf 139104933028021)) (node (node (lf 125906229436549) (lf 12214255651) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 6715371534432717832222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 9002893894868871446548) (lf 1892547) (lf 1892547)) (lf 13872496543863466164280))) (node (node (node (lf 11208351879) (lf 3440927) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 954870336271843392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663117) (lf 9150666020136072118318) (lf 1663117) (lf 1663117)) (node (lf 9150666052579048063144) (lf 118760544075846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938927759) (lf 3457359) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 9298113855443775946768) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 8781388844198808289288) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 9003056061838852423768) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851398) (lf 3473789) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 136351522422836) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1146892) (lf 8389369941) (lf 8389369941)) (lf 66528440377399)) (node (node (lf 96218610196615) (lf 14362632278) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 9298059819944828796958) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549)) (lf 1121531563521802424)))) (node (node (node (node (lf 1597575) (lf 14093884494345342271550) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 8707745998485074772004) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 3457325) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664227982) (lf 1144050655733727352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1646737) (lf 9371909859828724056118) (lf 1646737) (lf 1646737)) (node (lf 13429788191944845590572) (lf 7305793459875714990136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 7305793433487435923464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880243)) (node (node (lf 15101075601) (lf 810737552788455440) (lf 15101075601) (lf 15101075601)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 107761669537806) (lf 15101321431) (lf 15101321431)) (lf 136905775440087))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 954870334661230632) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7896026213243641315372) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3020038157) (lf 3211577) (lf 3020038157) (lf 3020038157)) (node (lf 64324987412501) (lf 138548129792016) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 9372062992111659581512) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980484269) (lf 7969885260326791331908) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 100067101294636) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 9002983960264349253640) (lf 119311441764553) (lf 119311441764553)) (lf 112434676557187077582389300)) (node (node (lf 29140078370853) (lf 13087522846) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 138552827412566) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 9002749779680795328532) (lf 942181) (lf 942181)) (lf 2039929))) (node (node (node (lf 4764803079) (lf 3522833) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 963869287243235380) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638143177) (lf 6715425586424339398702) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 127555697705016) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 25840603750411) (lf 3260741) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 9150368766067990708240) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 8781289765007005958152) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192090799) (lf 135253084520516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965446) (lf 3375481) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864792845495992488) (lf 123156980039726) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 7969660049559096819724) (lf 680011) (lf 680011)) (lf 139104664461525)) (node (node (lf 8412526037914533249156) (lf 12885426211) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223011896) (lf 7895981169550786134046) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 118757188632596) (lf 1925283) (lf 1925283)) (lf 13872496542763149099064))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 963880277192015939) (lf 61026049810471) (lf 61026049810471)) (node (lf 1613965) (lf 9297978767246163886132) (lf 1613965) (lf 1613965)) (node (lf 9150666052578913616040) (lf 135253218738246) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 711647915559436422) (lf 3539285) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 30239992635415) (lf 9372026932528314974224) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 8707610875103090622472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 202317723713644) (lf 134154915053656) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1279072875734794252) (lf 3383707) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1466539) (lf 109963377180726) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 118756651761676) (lf 1843421) (lf 1843421)) (lf 66528440148023)) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940559313576148996) (lf 9371909846634584522782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 1228822) (lf 16443580645) (lf 16443580645)) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 14020088509751603462204) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 16107044931) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490495621) (lf 7822194198753371848744) (lf 13490495621) (lf 13490495621)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901))) (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 1117009263874179139) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970471896088716) (lf 9298059832039456702516) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 134154915053656) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 108860778528776) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 135255768875116) (lf 16175177961) (lf 16175177961))) (node (node (lf 1288081174635470862) (lf 3539327) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 532541) (lf 136351656640566) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (lf 69826975031351))) (node (node (node (lf 1597587) (lf 1148553160883421374) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 954849988058832926) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 8855401018067335692328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118569510) (lf 8707836070477622345764) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1006739467) (lf 3522863) (lf 1006739467) (lf 1006739467)) (node (lf 7717937171) (lf 94567664025616) (lf 7717937171) (lf 7717937171)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 8560181064089500958776) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 105564391079976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 9002893888271801679880) (lf 48934106603593) (lf 48934106603593)) (lf 66528306159701)) (node (node (lf 15033958544) (lf 963859940119330832) (lf 15033958544) (lf 15033958544)) (node (lf 4362592311) (lf 138551887888456) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 127552879132686) (lf 17114587295) (lf 17114587295)) (lf 135805995245751))) (node (node (node (lf 13221568645) (lf 3211529) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 963864889196724268) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 8855337969871575646252) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 107763280150566) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3522875) (lf 11610988683) (lf 11610988683)) (node (lf 93089501971846011145191444) (lf 9371657637358869921808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 9372026969911710318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574823) (lf 108864805060676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308769138242388008) (lf 123156845821996) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 136903762026697) (lf 129751499767816) (lf 136903762026697) (lf 136903762026697)) (lf 136905641320661)) (node (node (lf 99517413531813) (lf 11677319203) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 108861583835156) (lf 1892581) (lf 1892581)) (lf 66528440295481))) (node (node (node (lf 4764917767) (lf 3391773) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 963870386754863158) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9298113871936450363438) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 108864805060676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154239495) (lf 3227975) (lf 3154239495) (lf 3154239495)) (node (lf 6936804533563976614036) (lf 9297969740255699828752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 8707538817509052563464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773452463) (lf 118760544075846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 3539321) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 6789149493632830849036) (lf 1827027) (lf 1827027)) (lf 9298276040563618513076)) (node (node (lf 56628540203047) (lf 13423108168) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 8855220868584682405918) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 90170020102166) (lf 1876069) (lf 1876069)) (lf 136905775325369)))) (node (node (node (node (lf 1138821) (lf 139104060407996) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 16644595832) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 7379508369780556333096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 108862657576996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205152083120300038) (lf 3309863) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384971431) (lf 1135024764781297750) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262754990112838) (lf 9150593965840568942644) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1941613) (lf 134155988795496) (lf 1941613) (lf 1941613))) (node (node (lf 149534722326536) (lf 3359067) (lf 149534722326536) (lf 149534722326536)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 134149546344456) (lf 135804116164759) (lf 135804116164759)) (lf 7852679219)) (node (node (lf 14966579351) (lf 9664225296) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 116561118134336) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 127552879132686) (lf 6510338079) (lf 6510338079)) (lf 113039213253971785714155574))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 1135014319085289502) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 9150666016837537234984) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 129753378816036) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3522869) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 105562780467216) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 9002983986652628320312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 8707754990291166740488) (lf 66526426882121) (lf 66526426882121)) (lf 68727597867093)) (node (node (lf 352291) (lf 1134996725959720976) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 131955623329876) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 6124994653782087483412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 135805189939383))) (node (node (node (lf 13221666949) (lf 3162383) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 1144008874291871788) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 9371909854331165917228) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 8707908129171172032550) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11610988677) (lf 3440961) (lf 11610988677) (lf 11610988677)) (node (lf 101716973740181) (lf 9371702673355143708688) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 9298276029010826690656) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826572574767) (lf 9002983993249698086980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836371475) (lf 3506547) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 1117015867454570696) (lf 5460875833932270125068) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 134706483601589)) (node (node (lf 125906229469349) (lf 12080930868) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588483047582) (lf 138555109113976) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 1212436) (lf 1876131) (lf 1876131)) (lf 66528305946681))) (node (node (node (lf 11208302727) (lf 3522845) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 1144014371850010678) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 9150593962542034059310) (lf 1663115) (lf 1663115)) (node (lf 136905372803241) (lf 134153572876356) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387275) (lf 3359055) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 7822320286348798918672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 7305649318299359805448) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788374702) (lf 130855172161606) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963857191810515078) (lf 3391869) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 118756651761676) (lf 6510321749) (lf 6510321749)) (lf 9298276040562678857908)) (node (node (lf 88859811120682653817520134) (lf 14227767363) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8264961087021922041886) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 91269531746326) (lf 7852630117) (lf 7852630117)) (lf 136904835801273)))) (node (node (node (node (lf 1138823) (lf 1720444884563640382) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 16913031292) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839052807) (lf 7379562412976084877352) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1343524) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111941) (lf 3309867) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 1135039058432458864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504262754990080014) (lf 7379562420672666271798) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 62129722662957) (lf 1949806) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731940489) (lf 3318163) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 131951999451166) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 8560117987306438590472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443662547)) (node (node (lf 12953313425) (lf 774708755769425936) (lf 12953313425) (lf 12953313425)) (node (lf 12953559221) (lf 136352327729216) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 1163278) (lf 1040479) (lf 1040479)) (lf 140204444672231))) (node (node (node (lf 2483134469) (lf 3326211) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 774711505823563816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 107763280150566) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957195) (lf 3473719) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 123154966773776) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 130854232637496) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704425477) (lf 3309929) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558569) (lf 139649252048936) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769417) (lf 8560262102494514708488) (lf 66526963769417) (lf 66526963769417)) (lf 68727329300565)) (node (node (lf 1400995) (lf 1143993478645571600) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 123159664394326) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 9076473705580984451092) (lf 1843423) (lf 1843423)) (lf 9150697582724241866934))) (node (node (node (lf 1006706695) (lf 3408145) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 1135014320159031342) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012101) (lf 9371954890327439704108) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 107764488110136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25840603766799) (lf 3547567) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447589) (lf 6715398548333900709904) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 76974940848136) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449927727) (lf 9003074065242245660740) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832446984199) (lf 3252619) (lf 47832446984199) (lf 47832446984199)) (node (lf 136902151184565) (lf 109962840309806) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 81373255860236) (lf 761931) (lf 761931)) (lf 136905641205973)) (node (node (lf 6641602578041397330052) (lf 12215148598) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 8855193846986918133790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 108861583835156) (lf 1892515) (lf 1892515)) (lf 13872496543863466033208))) (node (node (node (lf 13355835527) (lf 3473695) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 1135014321366990912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624713357) (lf 9372062977818008420398) (lf 13624713357) (lf 13624713357)) (node (lf 8855486620552901755048) (lf 127556637229126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911371) (lf 3539279) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 9371900831738748370960) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 9002749773083725561864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946281) (lf 127557845188696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 156134677839884) (lf 3506557) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548459) (lf 138550545711156) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 101164465455116) (lf 761941) (lf 761941)) (lf 69827109511255)) (node (node (lf 127005338443943) (lf 14362001475) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 7896161313535881281566) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 118757322850326) (lf 7852564517) (lf 7852564517)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1204363) (lf 140204243271902) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 17047249022) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 107763145932836) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 3359023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974497) (lf 9150593966940080570422) (lf 1974497) (lf 1974497)) (node (lf 139104396091627) (lf 8560172056890246201400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 94569274638376) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 7969876220142187741192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16309182643)) (node (node (lf 12886196368) (lf 819744752043212816) (lf 12886196368) (lf 12886196368)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 108861181181966) (lf 17114603743) (lf 17114603743)) (lf 136905775440055))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 810742501865848876) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 3359035) (lf 3020005381) (lf 3020005381)) (node (lf 31339638464533) (lf 139647641436176) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167084) (lf 8560181070686570725444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 3285391) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 105564659515436) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043093) (lf 118756383326216) (lf 136903762043093) (lf 136903762043093)) (lf 112434676557187077582258228)) (node (node (lf 24741763391493) (lf 11275624488) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575583) (lf 139652339056726) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 6789149498030877360148) (lf 827459) (lf 827459)) (lf 66528440393833))) (node (node (node (lf 1543626759) (lf 3277077) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 1116991674574110772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14564270217) (lf 8264961095818015064110) (lf 14564270217) (lf 14564270217)) (node (lf 128108608430249) (lf 129754720993336) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080497675) (lf 3293509) (lf 2080497675) (lf 2080497675)) (node (lf 134702591025317) (lf 9297942718657935556624) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 78074452492296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735783) (lf 8560262136579375169606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 3408249) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780468) (lf 131953073193006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154291384394) (lf 82472767504396) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 139104664461493)) (node (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 8264916051025648255006) (lf 12953575609) (lf 12953575609)) (node (lf 1990851) (lf 127553281785876) (lf 1990851) (lf 1990851)) (lf 136905775554793))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1080980469741125716) (lf 61026049777679) (lf 61026049777679)) (node (lf 1941725) (lf 7379562419573154644020) (lf 1941725) (lf 1941725)) (node (lf 1925227) (lf 1622086) (lf 1925227) (lf 1925227))) (node (node (lf 783705509597364358) (lf 3359063) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633258023) (lf 9298275985030361579536) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 8781397851398063046664) (lf 119311441748119) (lf 119311441748119)) (node (lf 202317723713640) (lf 135254426697816) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 104466222563498) (lf 116560447045686) (lf 104466222563498) (lf 104466222563498)) (node (lf 16980386013) (lf 127552744914956) (lf 16980386013) (lf 16980386013)) (lf 69826975260759)) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 8855446048566051340318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 101165136543766) (lf 15638241477) (lf 15638241477)) (lf 1711436585663037532))))) (node (node (node (node (node (lf 548871) (lf 139104597410012) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369674949) (lf 7895981175048344272936) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 8707610890496253411364) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 1135023665269669972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5033746447) (lf 9371846808334429126708) (lf 5033746447) (lf 5033746447)) (node (lf 16040943819) (lf 135254426697816) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3211609) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 98966650126366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 118756383326216) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 134156391448686) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613777367054) (lf 1335363) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 107761669537806) (lf 6510338135) (lf 6510338135)) (lf 65427854778423))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 963857187447791646) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 8855446054063609479208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 118758262374436) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3375413) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 95667175669776) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8855337980866691924032) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 8707755016679445807160) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 3195235) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 109962437656616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 107761266884616) (lf 66526426882133) (lf 66526426882133)) (lf 66528306159669)) (node (node (lf 1335331) (lf 1080953530431176720) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 139651399532616) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 140204310323415))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 1008900885470511148) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 9298059827641410191404) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 108862791794726) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 6420223621556246741008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 9372062998708729348180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211047) (lf 8560262135479863541828) (lf 7584211047) (lf 7584211047))) (node (node (lf 116560313360516) (lf 3539313) (lf 116560313360516) (lf 116560313360516)) (node (lf 106115288719541) (lf 131952938975276) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 130851011411976) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905641320629)) (node (node (lf 95119098552453) (lf 11678277678) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 136355548954736) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 118757188632596) (lf 1925349) (lf 1925349)) (lf 66528440164409))) (node (node (node (lf 4765048839) (lf 3440925) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 1080963977066709046) (lf 130303739125925) (lf 130303739125925)) (node (lf 876619) (lf 9371900848231422787630) (lf 876619) (lf 876619)) (node (lf 136904835899561) (lf 118760409858116) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3154370575) (lf 3293511) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 7822239221555506102288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 82472499068936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788374758) (lf 127556637229126) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 101164465455116) (lf 1827019) (lf 1827019)) (lf 9298276040563618382004)) (node (node (lf 56628003266567) (lf 13422362691) (lf 56628003266567) (lf 56628003266567)) (node (lf 581699) (lf 9150368773764572102686) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9002749780780306956310) (lf 7315726437) (lf 7315726437)) (lf 136905641238745)))) (node (node (node (node (lf 1204357) (lf 1139544861982818492) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 16912449571) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 118758262374436) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083120300036) (lf 3326247) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971407) (lf 1144031964036055126) (lf 131403384971407) (lf 131403384971407)) (node (lf 1504253957554880526) (lf 9298167918430513791028) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68727060930667) (lf 1900648) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956877) (lf 3391835) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 116558836432926) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1114120) (lf 135804653068487) (lf 135804653068487)) (lf 7986896979)) (node (node (lf 12819095695) (lf 13087408144) (lf 12819095695) (lf 12819095695)) (node (lf 499757) (lf 117660629778496) (lf 499757) (lf 499757)) (node (lf 778327) (lf 129751902421006) (lf 778327) (lf 778327)) (lf 140204444672243))) (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 1144003926154002462) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259987013) (lf 9372026945722454507560) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3359031) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 109960827043856) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 8855392028460266979400) (lf 16309199059) (lf 16309199059)) (node (lf 16980517101) (lf 118759604551736) (lf 16980517101) (lf 16980517101))) (node (node (lf 3556941843) (lf 3539303) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558581) (lf 131952670539816) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 8781541966586139164680) (lf 53332287332425) (lf 53332287332425)) (lf 68727597867061)) (node (node (lf 417827) (lf 1134986279256612880) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 136353669906516) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 82473304375316) (lf 193520556818524) (lf 193520556818524)) (lf 9372063017957968363734))) (node (node (node (lf 13221798021) (lf 3211535) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 819750800632234030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 8855446056262632734764) (lf 13490512009) (lf 13490512009)) (node (lf 108807751488355205487820840) (lf 127554489745446) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 774698310208405636) (lf 3473729) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 8264916043329066860560) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 9372081019704308629600) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584210991) (lf 118760409858116) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650327047) (lf 3195253) (lf 30238650327047) (lf 30238650327047)) (node (lf 136902151184567) (lf 98967723868206) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454554312) (lf 6789041407241773760524) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104933028069)) (node (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 9076626827968315326484) (lf 1925351) (lf 1925351)) (lf 66527500640313))) (node (node (node (lf 13355786375) (lf 3359007) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 900825483422728227) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663173) (lf 9298167915131978907694) (lf 1663173) (lf 1663173)) (node (lf 136904835670185) (lf 135253084520516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87420906365063) (lf 3408207) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 9298059812248247402512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 7969732104954111623176) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144046262788341934) (lf 134153707094086) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963870386419851410) (lf 3416479) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371881738282) (lf 123157382692916) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389402717) (lf 134149814779916) (lf 8389402717) (lf 8389402717)) (lf 2023543)) (node (node (lf 88859811120685952352403462) (lf 14228676692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 9150404802561591132190) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 101165136543766) (lf 7315693637) (lf 7315693637)) (lf 1121531563521933528)))) (node (node (node (node (lf 1204359) (lf 1720444884563509310) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 17046683683) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912794631) (lf 7822320299542938452008) (lf 6912794631) (lf 6912794631)) (node (lf 7047274535) (lf 7305739405685070168100) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3375405) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 1135043456478969976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843401) (lf 9150449851752004452406) (lf 1843401) (lf 1843401)) (node (lf 68727060930605) (lf 1998964) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 136350046027806) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 8707691939896383438856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443662515)) (node (node (lf 15100797073) (lf 783715955024183312) (lf 15100797073) (lf 15100797073)) (node (lf 12953559213) (lf 138551351017536) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 101164599672846) (lf 778271) (lf 778271)) (lf 140204444672215))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 819747502097350696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 7896017206044386557996) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 108862791794726) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020005387) (lf 3522871) (lf 3020005387) (lf 3020005387)) (node (lf 31339638579221) (lf 131951059927056) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929188018558074372242) (lf 9150593976835685220424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 134152767569976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704687637) (lf 3195245) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 95669054717996) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987498068) (lf 8707836055084459556872) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 68727329300533)) (node (node (lf 1466531) (lf 10940039198) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 131955757547606) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 6125057704176870785044) (lf 1843421) (lf 1843421)) (lf 9372063017957162926262))) (node (node (node (lf 1543577607) (lf 3457297) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 954862087988478004) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495625) (lf 9298276000423524368428) (lf 13490495625) (lf 13490495625)) (node (lf 132506789404841) (lf 108863999754296) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080514063) (lf 3178821) (lf 2080514063) (lf 2080514063)) (node (lf 103916265447573) (lf 7822203192758487072784) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 76974940848136) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523735087) (lf 129755526299716) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044239291965458) (lf 3277175) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 136901614280873) (lf 116559910174766) (lf 136901614280873) (lf 136901614280873)) (node (lf 778323) (lf 7231790286609372577804) (lf 778323) (lf 778323)) (lf 136905641205941)) (node (node (lf 8412526040113757855906) (lf 12214362166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028284) (lf 9371702681051725103134) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 8707836061681529323540) (lf 1990891) (lf 1990891)) (lf 113643491687329514818043960))) (node (node (node (lf 11208417415) (lf 3490079) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 954873077803057219) (lf 1433647) (lf 1433647)) (node (lf 1810629) (lf 7379517383576880857140) (lf 1810629) (lf 1810629)) (node (lf 9150634525732254580904) (lf 129755660517446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911367) (lf 3342675) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 8855446040869469945872) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 90169080578056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171752) (lf 129756868477016) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 156136825651220) (lf 3539325) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564851) (lf 139650057355316) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 108861046964236) (lf 1024093) (lf 1024093)) (lf 69827109511223)) (node (node (lf 100616656707719) (lf 14362894422) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734143692805) (lf 8265096195010743402526) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 129752439291926) (lf 6778560549) (lf 6778560549)) (lf 1121531562716496056)))) (node (node (node (node (lf 1335435) (lf 140204243271870) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378440712) (lf 783715955963707422) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023044231) (lf 9298059825442386935848) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 8707755005684329529380) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812293645844612) (lf 3408175) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 9298167919530025418806) (lf 1843345) (lf 1843345)) (node (lf 16175177963) (lf 8707746009480191049784) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 95668786282536) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1108019665060905138)) (node (node (lf 15033680016) (lf 900799095143424016) (lf 15033680016) (lf 15033680016)) (node (lf 16980091053) (lf 123158724870216) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 8707836058382994440206) (lf 15101321375) (lf 15101321375)) (lf 136905775308983))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 3154468875) (lf 819749701120606252) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 9297978762848117375020) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 135251071254566) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864357) (lf 6420178585559972954128) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 9150593983432754987092) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 8707755023276515573828) (lf 1957999) (lf 1957999))) (node (node (lf 98966046916740) (lf 3375473) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119913) (lf 109962706092076) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930391) (lf 8707908112678497615880) (lf 136904298930391) (lf 136904298930391)) (lf 112434528969722038816768052)) (node (node (lf 88255274378863047984037892) (lf 13087604776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 131956428636256) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 9002758786880050085908) (lf 942183) (lf 942183)) (lf 66528440393817))) (node (node (node (lf 2617368583) (lf 3211543) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 1135006073083625524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638012041) (lf 9371765740242601426990) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803301) (lf 134152767569976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154239499) (lf 3342661) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 9371729694952907980816) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 81372987424776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192058031) (lf 8707836089169320017990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 3424633) (lf 118208171532435) (lf 118208171532435)) (node (lf 1116994424628740264) (lf 136351119769646) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037)) (lf 139104664330421)) (node (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 7084333437505344225310) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 130851816718356) (lf 1990819) (lf 1990819)) (lf 136905775554745))) (node (node (node (lf 22541129293831) (lf 3227941) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142112669538808283150) (lf 1080980466318344259) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810573) (lf 8265006135112823734324) (lf 1810573) (lf 1810573)) (node (lf 7449976939) (lf 127557845188696) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206245908618) (lf 3408215) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258007) (lf 9372062961325334003728) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881991) (lf 91268592222216) (lf 122610110881991) (lf 122610110881991)) (node (lf 202317723697256) (lf 134155988795496) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1288063580368977934) (lf 3441023) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 82472901722126) (lf 1810645) (lf 1810645)) (lf 69826975260727)) (node (node (lf 6715398561535624495238) (lf 15033983072) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565910645915652) (lf 9150593953745941037086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 107762206408726) (lf 15638241445) (lf 15638241445)) (lf 1711436585663037500))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e6166813ea0ef06d41238026a0eb0bdc0f650738032178a838c3e700ce1062837c88112a324f44a8506d854e0df2835c1b30c66178a834c6ef1085419e09384fd096d2b8e8338ae50e5a2b8a833c72f0e662bca43ec87d12d22112498c6ef1261238647089671085144600b8510a0cb091414950638bc61c642b550618c4e19ca82fc97b117941760d48fc10385416e1d383d28ffb15dc3fe883792da20dc82cc9190b591ff62bb87fca0af0e141ea495f92e21f5441cc83912bd0fee1f283fa9aaf00d401e8d56a0ab259c4705053835206fa828c06b0135413e31386709097212c43f504d8dd609141be48b98e2a15aa442c343110a259c45c504b8ebe202a824c11f0281411e2d283cb104540de81b85aca08b16843d58820a087207c18b829aa0830ecc0738184a07f0efc3c78820a0370e9c80d503d8eb61d242f1503b8eea204a81cc5af206f0f5c81ac91f12422342819c3bf0b3a208431783990afa20343418142a0631674817c3bf104540b627c8fc510e540ae2d684bf02ed051e2c1880c8287202c40687130c02178a051c143001e051a050c0a300160282416c84510570024416882a885301e421450298f1e20842b2871ea04f16bc812c81920473c9448b442987de144c31a8428a0430f2441250178bfe089c33a500983660c54114820489af0f1440f4007800e015c6fd407f899a135c2b5400780b2016c0038e37000e016c02a807f1b113f1e316820480ff014c082807f010206248048f3f03e22c9c24b819e8a23007407d4007800e016402a8d85020a014c0c480fb1f8e00740b685110a1615ac0c48105202d407e157837ca03b0a9c191501b870e0f5a45dd00b1175406600e816c9b27047c0b8442387063c6a003c05500a6406400384231b0d001e02a90190c7201fc04083ef00a63fec2148513000e364a80cc63907de041402981891f8e10a4288850b0ad6405e2db819ea02b0fb40d8804f004d1116256856a884711141f784230a22142c23b901388de15aa808c24504d520ce41989529267402c499500f922a2372806c18902d6007407c500b92d221f2804c18901fd401e1978b20a00b1134801c62b1ff5400625e8b9a9fff04841be4007889611346c580071b193cfe0c48f3e921324f44844fc7815e03ea437cfc710dd3ff61f784229ff70fbc2124ff98c6218e414a4feb87de3faa7fbc1c7004d3fd61ba82989fc73f8c4374ff38d7e0a627f8c48f107621d2420c84110dd3cfe07d801d02d523ce79f88f29fdf1a0c37340078f86184c0034fed840e18cc31b88249fd718e42124fe98c6e08127f3c1b3040d3f9608f816a91db23b47f1c97b122d3f8638d87b49fbf091414c4fdd8afe137a7edc3ef08513f667e485ae9faf0fbc31c84289fab06cc31c82069fa71a3437d4fd1895a1392425c955109524e64bd88ec90bb24f442e48ad92aa24e241fc83f11593f3e1ce880c91b325a446c4fcd8c72081247ec97b11f93f2e4328918907720ec479489992de2262420c841122e16ba7e4cf3512313f1e4bd896a920724844814fc5907224027e1c39907c13f0646e891511053efe2c184849f7b0e5c7c24fbb915625844334fb986b219bc3fb4007800e00042f483fb0ca63ede46c896912653ed6397838d10013ece32481bb1c213ec634186bc92f325e437d4faf915625844b84fad8c5e1b9a7d5c24505293ea631486709f4f091435c81c904d93e962fd87650ba219c233dc5c50f6119e633c85c50cf53e8e2e885d70dcd3e862e285c70dcd3e7e135837d03720a7c1634f9d9e2225d27cdc0b30d1a3e127ccc62f0f613e5e37e897992f225ec49f4f95827a10242734f939eb21a5c4b98f918df6250e41d89429eb30e3c7ac4f8f9e4a25aa7c6c5950d96204a7bcc38b1ef13e2e0da81b706f93e262aa885b092620fc47a4f878b2a0eac3658f839f060f527c2c24504e13e0e78b88189e371b2c78d4f81910a259c46b4f7f873e1aec4074f7d8c921bf27bdc07101f53de62bb872f10013dde1d28f489eeb03447b9c83b10ae04227b8c8cb10cb25bc43248939e9e0f4a42cc8d1021220f641e8858905320a444982429edf07141cd826a9edb232c454c96f11513dae1f883f30ad53da6239856a9ecf149c25384c69ecb0e442bb8f0e9ec7129c27c4f61819a073c1394f5f85963d4a7aec12d0e4213827adc69704c13d662bb869710053d5e1538f529eab035c2cb8f329ea709141cd837c9ea315dc0bb4f4f9e6a232a7a6c3910d2e1bec49f8941108220dc476896d1006154478f4f4b867a2da27a4c2a1060d3d1e2bb88009e8b181c2064f2b90f61bbe4b388848ddb1bb42e786ee8203035c79540ff81fe00540804f4387a6234e41f88d2914b20fc4524925905224942e14f419e76206279fc94513013cf61428f3b930222864a288a0913b25ec44e4f39895a138279bc6fb1006250479ac96f12d93cce1d48f3187ae0614797c8c91e5b25ec4374f2b8b2e1b2c1db88191e530614793c98310ef248443b4f2592f625e2791c0b304e13c861b983229e3f15542494f1d873609b278dc3ab0b2a206478cc3d71e2f25e44bd88c89e2b0e9c789c38507ae02ec46881791e2320f44354f0f817605e41edc10910ca25bc42a43d98b1216ba1b2c3db06ca0f62786c571070a05da785c58d0752060a2d9c6cf0df916c62d985510b61) (ReplayFast.packedGroup 6 0x449e0218098a24b01a404d485d90ba2202891c2910c663f9a4abc29112ad44861e1832492230194488511f8e86178a88ec17d0341446e38590af0f16244c46d511987720f8288bc5ad117e246288ac24d0bc5444e277878aa2232f1c2958bb692df18bc4b7510f8eb21372886c5a70341442e1e2837ca1cb169c0cf50b59f461ee283cc06b0131413e2be8806a08718c47ed503b8a462caa819c52b156504ae09d812aa05717cc1fe500d845601b404e496192c2382a7f6d0b508313e56052882a89b7136c7a2494d80de25327bbc5a503253d6e23680b09bd30bd417b8de89e7f23641fc4f218a562e72473c8e7216d3c3e79083e092f71fe438987f692df3e8c3d749679f42413a4b0ce11042638124abc6330405002642e8008884f18e4213494d8c56109a4a5c571205513667b584d88a3b18bc28e4935886e24d24a4c3c5208525161c78f0e927b0164872492f80e24032496c0711e7d24ae0d98fec92530e447ad460787da181a090c12120f124868199030923f164481d49158afe3e520e1c1a9038507060d481c087f30f941fc43ff87ca0ffa46ac32f1eed07be0d581ee83d306ac0f4441987ce10620f5c1ab03d522de46a88b690f3235443c486d91aa21b242dc8d510b5231e490891e906b231c41a4831922a20c2475c94511d522464a2889090af251442b48ab92c222aa486c96f121922fe4b788be905f25bc417490f92f6243a460c97b118122be4bd88ae922724f44ab482792ce209a388c94d0e21243e4a48710921b252c3884625925e18922e1c92d0b8523de49585c2918724a42e1455d92261572460c90d0ab922fe487855c895723dc255436f91860dba44ac8c106dd20be45f836e848722541214009905e0022413c827001120c64188008906b20d400451098bae1af2883c6310841441603590d6a16f019c85b509d87de4272848c1b1212106fe2f881bea0cf0fcc8334d578072355a820c5972081405e3169016849f06d412742038366080a100c1b3040107760d881dc83b706c40ed41d78362075a0ecc1b103b107fe0d981fe884f0fbc21342b3836e0aca25bc3f3096d07560d881d49e8f0e4c7a34fe980ee3fa2875c63521d5402603b9008a08b0f148224fd580f63f527bfc5831efd440e1bd8379064542962568514909b03a442688d684eb0c64851426f84de0dd413a509f80c606ac864909f214944060228449013d43fe0378ffaa1fb01bc87dc6311ff53d5e1e08f5690d721ac1b789211185223e463888ea1f30c2c1be50f78132003407e50f58c5e1a0c2f14fe983660c7c7f450f383660c5c31b8200a18306cc86050998c6a4262878cf7107a124461f38910a1df18dc18b90a289b322e42b58127096d133e26c84cea1db06ac13e81ea87fb0f941fe41ed835607b2103c07703660c7c103491189da1062480c4f50aba24044b08910815702ac2b550c18c6e43027ebc07b1fad14262878508a1d70fbc03c8513084d428603190a0a1d315fc27050278b16409a4b4c52f175d24de4b48936a1cf17cc260873ea1cb0844442c2f7110a0232426c9671099438e020809ea1c306240b648bd92f622f41b750c38c56430a86fc39b05d93f362eb86ea9f8f010404d442587de18ac228842492ab06cc7e649278f16249c44744e783663f1a271c4e30ac2139a472c39704d52146472895510a203a2206c3ed081943762e386eaa1b718a433950d986f60a4a86bc03f022a026286ac3750525434e01f81150135023e22c808ea1a30c640b850cf86c60d841e190cd85ae0b341be408d83560232865c67f0d31432608e8158a163062407d48e7a162239a863c01d001e033a241c48308ea15aa861c5fd21851426284856aa18b1e3c2f14447888e19d2493c8c712b123764b489270b8508160d98204906720cc46e50758c56111c047c5fd0ced0236310907480030234000808ea187111c33850c1862e081285fc6830dd542f638086270dd542ee43288708f1b09341be47898f1a16fc3c450b98356188418081eca16f06ac31181eca01318b4804461f87ce187c275841889ab002c00b84d5028142d646c88e2a1671ecc3da862f206142c648a888c8a03175c37844fd8a0213f42b550af87ca17cc25d83fc8a3b1ec437185e28a37146c2b2851c9fd701ec7f550ad895a1462303c7130c0e178a7a2c3ed1e8924d630a805b126a022c423c915108d0ca6035809e864f0c9c1bb8328a15717ec3f48676911303a4444895510a142a6007800b02d5429e005816ca14b185c03181eca1471c4c3ef87b488430fbc21050a18356047417a81ed02b2427e4458861927a218284ec07508490bbe0e5813d05d70bbc1b982eaa1373c9c0c14fcd80f63f3284cc5030841115622a85fd0ce1425e2af8173878a20820b7c173002e05ba84ac79909ad1db60d8804903a9047e08f813e8ecf1db42e48766913725cc329c9451135185630a8652a12708f414250918c160772267c4cf0ad5423e3658f4c92db0a144b6896f113d423605480cea1171c4c3b2431386260c341be4f4187820c823dbcf41050906fe0d4803504b206fa3d9c7b30ba21eda82fc36f20be25aa844c1b3040f18dc103508787763f7a842c0fd048e02a41395083930a23161b788d511894206183897f11672584459507f8ef61dd45c4507d895e1c7a4a7c8e312d2253a83dc0a901f5)) (q (ReplayFast.packedGroup 6 0x41ca96ac3fb1f82414a969c0cd0d794b4609b8aa8a59f09dc0f552cd8bd20fea965cfd910054b263d5832aa1cf20cc87350db8fc6436a963c62f0dd54b16020814090bb17d4161885ca58704642424f2b9e56414a04ec117007e0272960c59903094afe2bb839310054af682092bb9e5e0f5231cc07b0c714ae646583d0a56f15dc401413990da25dc4014009801204e25f0d2b701b22f8295bc0d516b142f634190bca56b1d0c40552b3a06a0f62425c84b017d4ac64228086800300ac00052af80b61062956c68320d54aae08d809aa553073c13552a78ea2202a952d05d07f54a8e02b8086a543163493650c980ae432294fc3a907a9412e2c0839d20951aae16e81d68d3f1a7c35585e28c07180c30084dca53b168c3cf81670a314a6e1d2830325330f5494bc8b311994a56343856aa52704f43ac84e2a523057c0b28026a51f146c28f84ad0a9d4a36256853b09bd4a2e1258298a5131aa434e85e2a50f1d2c3ae85e2a50b162c8ca9283a04616b23dbc23d01b20ed436b87b6a5031abc242527f8ae249aa8cac3b1232949f62b8926b24f73f2c2d652798b1249de2b8926b24eb3f2c2d752738b620424938c85b124549be2b485670a3149b60c282639fc616b212fc26306ce097a935c38f017605e2934ce551cb210ec68051e583e20a5a0fbc1f7064d061e1db81869c530dd41b881f323c9381e6788e29042a381a933c60903b949961e492638f2e0a6e2d08820852f0a6c1bc8296a4c3129c460525f83e20c9a92ec6e124a1496e3b78322a4b307c492bd103052949562ff81dca4a71674928c3c91045493e79a91a2a4471b5c14247ff8e5e0e4434b87ff12e225cc455865324450f4e1e9924d9e2e205a658c72f0e6632c272fce5f2312382a925c57d10193cf636b8f3d1035492631b8200a48f15bc7da5245913a225a921c399101948c62cc83b70f0a48c2920c07303fd48fe8758427064548f6366923b876e166440c52398c923a3a91bc5a1205d462e142918b0925473609691cca46b1ddc1509083102d48ce0f981fb06bd257e4af8f46a463054c40d81879e4e061a917c0e723dd3fce0688ff2a45348a4142522d8c0a075a915c799104148a643b88a2a44f078413f52259f5e0b1a8cbcf25232d488e0dd825d24430db4163521f8d9a205244dc69707223d6405d889aa32b162c8ca521d847a098290dcf2523bd226e44d8262a36b1ce48da52198cda08e290bc4a70a4e13e290ac7531015484e2ca8978a42307ec7a0520f906223da906c6ad0d42178a905c3ab23bb16448ee52098756205a8efc59523bd481e1c687391001258e2d488c712c547161cf91c4a40b09141e48298a407165c1db91dea4030cec1e951ff8d9a20628fec1c5046123ee15382e8907f20fc47d51fb8b32465a8fcc3d323ef3d3c40151f58afa202a8f9c2a1236947c60ef8304a36b0e348da8800a3df0ebc2c981530ef6061c18391ed916621ca8e2c57d238947ae3198200a3d31b841e4829500e60a628f3c20d1c7547960788292a3c721b447d51e191a625928efc6cb103147763ba8816a3b7165c0738186a3b309ac8ebc60503b51bfe32486fea3ab0e4c2bb868d1005474e0e282e6a3a3250c37e51cf895a145a8e6c72105d1472e0f08304a39304b41754c818e5a1cbc64051c7914222d28e2c6b11019470e35980cb04e125e64bc8818a16b18bc85a51c18d2e3d6444d825c912b0a840f08895237f2284140519f8f0a0a848cf51bd8a5616c28ddc3b71e52205a8dcc635084146de36b8818a36b3ebc16451b392fa46c679a8fb4a35f20644798492a35b0dec13651ab895a13728d4c37904d9469e2b9872d100146962ca9196a3471cb47a34fcda16618bc7e651a19f1e20028cfd083103546761dd8298a337132c2b551998f0a205a8cbc3b1232b1ddc40b5193854222f20bdc13702f546460798298a31f3e843138674a31b18b4100518b914a23d2481c9031305462630481d6a2eb012c8ba5187809607528c2c1490ede0c928c1c1f1052546062ff81d6a2ff01e47fe517d90ae21d2470c059086a188c04588e1083145ee55380e7154145e602181d8929b11444a644478bfa111a1a1d153057e0d0a76ac5fb0bfa3b528bbc62303d5448e0399122a1c301c48705175824604fa000c001011545ce14288a1112945c61e585a5104145be2ce8820a2db01d487d516b8bfe19ca815c4c12055255e0398956a2d317447e6515d8c164572381c70308a9459e38b82b2a2cb01dc18a8204a2af455c44151638096182417181daa2c323fc27a515f8d12093a000c00700014576027840c90bb21740e04f6988fe3da28adc2db027d42c603890b089b7013426d50b1822642c28acc2db03b5454e15f9152a2af211c043515580f2400a8a4c62b2291022630e802b020e02228a9c5f5038145462fb83faa29f11ac34548bb854e0c921a1c8bb0685217642e8138811309f4044906903d545363f6914b88b619e28a4c44d213918e631c8202a28f11748a2c11b0141450e4138fb7909202fa328c3fb1f6e19428a0c06305ea07b2499c60903b5185601e842f038224cc30a513f8abe146289ec043013d44ee1cd8f84a27301b404f51378bfe07621a2c8bb068944d601f809aa267010c13751318c16076a897c37904e144b630581d8884b01bc212512b80860752894d00b0381) (ReplayFast.packedGroup 6 0x32f48b293731eed509e01f826aa84b073c13692d304d5506612282931f56034435f94192581508e0e891aca84347ac924881ea83f01ac83c800f02e1507603682048db74c4c36d86df2715422611c823300da4222a0dc6cd26d65066793923aa82f0f3c9fe54158f3245c2a09c4bf100150469988976a81f12ec751540d878e3d4a989c6ad26254ffe36b93fea8171e7ca04c1670649501e1c383ab07ae2324a02cf25236d500e00581fea80349247ea81ff00ee146a9ffc0d9050d4ff608281a4a70f04b49c34c9f810a2e7a495c5a5079624aa615cc2b193d4fee1c38800a7f31eac41253aba7562f029fbcbdd26d630d25fbcbdd26062fda9fac6b125dd4fce6b981071b29487e3bb921ea7e309ec40a53ef838a09ba810c6e520414fb63468260a7d71d5c0e682eaa5c3411c36c92e09ee74d4c06b8f72a7d3191c3ed53e78ede209213fc0d504fd4e8e7b58142a6af0a7c9ab4cbd87921b9414a8637268d313e6279303197924ae49593a3268d1b0e12086c3050947a63578146985730ac0f08c6ea36f16548db4c11985246946084f5f8dc247a47af9204a3d30f1c12286e123d24d1c8608faaa7cb10442968e72a7c719bc3fc53e18eae1fe2628cc5118794616984918503054f7e2b0856909094f760db938ea7b709141e486e125c64dfc31b8faa9fe748ec7f992c0a7b3200c7ce92e8a7af3cd4432857725d2200c059868d22754f561bb82e4a7a709241be53d1873607443ab82e684ff3cb444e827f11794d8e9b192c098a331448fd8bdca6d716649b542fd85fa0a029c1d38302154f3e9908c34a79b0a1c17a83d09e63164c7984f739ee621d29e5d32918694f26208848e84f70db413d8304a78f0ecc0c253c585523d4a9e1c57707264efc0bb539781ee4e5a9e0c0d91ec922de45b8976a77f3e747a353bd8ca621a29ddc40125194ee603b8202a76f1d8c17453b5878a0a9c3359391212a1e649c690450db21b748b88323064a41cc835802502d94ece3b182eaa7632f0419b8b80a75f1c843ea53ad9ee20f5a9d5c34116594ea61d383a917c54e9e341826ca69f4d3c1be53a581fe3652495c207125601cc7bb50dd8b8a43729d1d123125601dc0c953a1808e0502992c6b926494e7e664932118a144561bd837522294e765da815316254e6e2018462a7330dec1ba82e6a72f03d401350e785561c7a815d0e720554e5617382e92727012c0ec539185561d1c814538f8552009a8e8d1d1119d4e363ab87f0a7170e6c7a98f8b0556178a6c2c1e11b0948a682083b3245109fe13f82fb02fd04e61c8857702724ca29c4c86526514e1e39082eca6871ea49a1538583e603dc14b5383907a23429c0c04905d94dfe14a937305314df6235846d049d4dee125829ca22b3e2c88a837ca6f30ea41d28beca6ef4d8c6ca537580e643029b9c07304094dc67b88364a6df41cc2f1802101f93d7e07f83c9048a3d7c8f4907aa6db0aac1be536b81aa06129b4c15302fd4d9e2e485c50f694c7e98f82eca6cb0df47c582490bc54d8e06c80d717c54d8600e8170a6bf01a47bb535d913a0a029adc1e11c813d7e122839b1ebe09aa9acc36d05014d5e0a48306a6ab02b4127535381ae165c0c25351a2e24b1c823534f8c5e0924375534d839e09ba9a5c39b04da4d26165837ca68f16941e58824a68b1b942f153438f46178a9a0c249229d4c8e2a29322a67f0e94449533d8b26061299dc3a903094ce606b8f32a66f1b8c8a753358d7e411a999c6e10e0d4cc646983d6a65f0f0c1be532d82a64cae2c98182a65315dc9355327a61e1c1a992c4030c194c8e20084e2a6433d642bb8f9d24d54c7e1bd8272a63b0b44139531b8d2e3a4a98cc7930f3a178a98bc07d02194c56142889d119144861539120a6270e6c0e89311848a09b2987c6db0dbe178a8e0c39323814a8e2c19012a00310ec80046158bee1852044c05f011147fe1da91fe9ec7161c7b147b78b2a1eda016c02d25454a062c192808fff0cfc3ff51bb8b3246ea8e9c39b23a53c8629a8f2089570fac2554243835a090a414c1ad10514c262cc9308a3330ec48cc52ef873a4bba974c39325d10276037809ca2a300f48a8517780ce45da355c6090d553b562fc8ed4a40f15cc90344478c56111a815c03b205542661f79098a25b013c896524b8732492a213c07b084d42460279090a1eb0efc81790f510414c361db8f2d1e4a4c32811d20320460f62986c5992612060c3b781490a314c2e1e486e503ea3eaa910d22104b54c261db8816a39b0e4c2bb88651e6a05dc8e68f46a60f07c47a051998b2246620b9c59d02e54c161c183d0a60715d493553018b1616b297fc5870ae216b297ec6e1208d40b6816818285fb3c9440a82fd11794bee19a8364a5f306148be810a801302940198008a5ef16342d79027122e1afc796908725eb03440c252f38b5a4bc681188169ec7148c7b151838782460a977c75310114bb61bd8373038a09b28d6c39b235a0b9a975c387234d4ba62bb8178a5cf0de41b886b304e14b9635d8146a5c70f24370881ea18b1e5486252e18796169482388210dba43127bbc3cb1eed4b7e1d2823d07a20dbc179c2f304fd4b7630092ac9b1b063c1e480fe813b113c04e4cd999b2363410a8d84a5b71a0c31886e6a5b301c408152d58bee00f496a52d7807a17dc82950738036))) (q (q (ReplayFast.packedGroup 6 0x522c1ee835506a609fc0cf8f3b06f60b3416782cb04aa4bf4a148293031203dc5e186db1d2e373470a939f1c8237ec01c81a90bea1cb4031811d17ba517c5964bdd820a2f7404c8d73008a39c41f283ff11ae02d441342559786522c79d82cb053e1b6c5a28e1507224ca409c8b81178a218c12a83b111793cee5e1948b07be0d4c1ee810504fe1b6c5a2949d1e764e0605d8d729e773cec0239380a93b1b6c5a28721277d526e29d84ad293310047ee521182c64842a4bc6010d7952560e982eaa92706d40d98294a92316844124d679cba382c12c8d66a91f47b41814f29a4760edc2cc8f28a0f70a6414a807320f55236172946d03b1522e082947f0349522635f8812a90f1e1440d548587763152a41c28b1e81484e3659212a9034c845df547f872a516c13f547d895a14eca0bc57f0802137217fcf25282e0ebc7968f2525820bfc06888bd04760a62a3dc16302ba009aa3ccc3500ee0a4aa3bc3af26a551362bf93ca85ff0ec42cc930905fe060a945c96b232f16548cb515f808e01241754c35986a0a6279dd08d019e0054125928b186b0a4c319820498570e7490a44458afe1112056c0ad22bd2f76a26803f002a033a13fd3fd185609fc082839d0db60d4c1a3819f16b63cec4959047186a1afc5ee535d8b06051c35193a297bb08f45c08b2d17ba0eb40f0935c9e7709fc1a9835516b60d1c5f68bc517822e04596877703c23ceaa18d35f01354dde0509454987b21949354c35986a30f49ad8c089857041413f819f0db606941a9834728622d6c9bb93c118554dde13f93771c8150c661a8c3d181250c49ad5475896a15aaa39c38307ad51c6337809aa8170f0ca0551858b320edc7968f25230948ae1e2922aa8db0b9430482e8a893063426c540987860c8a997c2a7265d2f8e11e8be29987330c66553f190ee0dba9b5c2e70c0a4e5279ec5951e793f9e119823900da3f9a6c7cd8f04b2360213fc105034a09fc1ce9448a41f4ef413042fd876a227417e4c5187560f5a13fc10504fe06920f1c1e503c6483a13fcbc316b60e5413f839318a202ec11e932910d2194c12d81b905ce0a9c9b553cf875a3c9445793f111794f2e29e8f38a6d70e4c62880bb047a4ca443188690ca6096c0dc82e7053e22f41d68b80a6c7168c0c9525b8f320c92637cc6f279e31aa13fc27f27f9488e7a78f4699870ed406c922284ff09fc1ca945698030a9ca04427f980209fc1de8c55872a0f82628c6db168930061ca94571801313e2d18167032530069e58c010e424efc3db8cce98031b6c6298c55076a1c847a3940512d52fde0a487ab11752fb61d683b519412f8e367922897bb225c1c780bb04c21a340a3427f97ba2f8c11e875f0ea60e5436d946d23d209fc15383b917da30045fb8bfd10c61b34792889d050220540ef925a97db03545f68cc30aea25125f6d36b10e22194a0d8c4e84ff51b413f8bff18022fdc5fe8bed10c63c9490f427f847a0e3c13f88632606313ca0d8cc284ff3cb413f936b19412f8e5ee875f072a3184a2b930310c63cb45f18c71076e4d8a5eec39528ae1b6c1ca8c3517ba0ecc3a983e1077231429fbc6370f6120b6416808aa77f4efc9944c5198aa4fdc7938c5085e721c443a882f11420bca9e5c7210db64f2aa37c2191c754f2e63793bf279551b61d983b5180151ae05d8c54a8d316947b554438c4e510aa33c0d9021151763bd91e7894e40b62c9902c9c23517470891e71a115176a2e821504363812a32c7d3097e1f628d7c595235d4be61d792f8a8c701a40368292a74745c482385a50c5e4e8a9d5d3ab172151861f083bd033d46a68d483e0a43f0eb490f46db87364b9436d545f9a1e39041068e14a89f0e6c165944ea8bb33a41078cf8a8b70eec1f054598ba6176437354278736073ca135457877e0f82a25c013004a0502a24d447077a0f82a15c5a302ca064aa12c01503fd505e35f923aa7171dd48dd509b87263d4236dd41717221b6c1de94469f2312cc3c8874721cd3d7e1db8599213648ea36dc6db285530463468f908db7511ca2586db28920d4c1a381b3182218cc31690871ebe1acc3834f5f8ba609147af93c5272d3046122820526fe006c608938b28331a0c9a553d78762486a7afc5cf0b8a0e6ca124c118736074435c826c95270edca0c46db87361b6c1a983e08db7512c7d58bc3020a51241aa83470db630447af8a92982309149a5868d1f561afc5df83930aee3cda36dcfab182227fc36d4c1190223e8c7d08b8120c230447cc8bc1177e1ddc3248f00982330444be839327ad5146153832095272a4c36d544ba82e512ca288b9126ef0d4c1a3924126ee50c60ef892b16b62f141da9430a8a3505ca288b90a6bf01ac9af5451a8960d1c1a99450a7b30e4c2bb93d8a8ab078467c5453a77e4ba2a28cb2d16b64d6c5c0544f84ce0df29f9d3f31a1d513601f8098a897505c5c8944987360f82a23c105033d5116035816aa88718a441254418eee46eaa1fc86525d150f63968efaa8771b345df42038c6e01cc10154398ce64184314881ea7cf1afc9f354378c8e1bf2a1ac4b70ad550ce2c983b72332054c84d541b8766506a168c2d106f9421685f9084a7ff390c67f82171c113cee36b859527fe3cec40d5431a7fe3cec8db50f780d243daa17c2a70f320c8aa16c06b02e150aea0b8b90a853) (ReplayFast.packedGroup 6 0x53aaa8bc71d096a0aca0abc15717890a1e1dd8397050d055e0ab8b2caa2b0abc191551383e20f047d54f8387563e0a94dc2a1253554461e385d50bb61b9ca495471a8e208c294dc32f253553fe1c28f1a82af055c9fe521385620df28cbc5dd004a0aca0abc157288d3fce7968f251fe5055e12d815729fe0e5c8cb94e901663e1434686b3177e52f45c083b1242553a69748bc2a32f0e5c1dd88631e4a53ac2ca919717020ec440b87771781465e1dd81f1069a465ca748faaa90f0e04a645481870a0f5a0adc591290d055ea409446800b056c0028156a7833d447a3812d2781543ea66950d9f3a481aa85c3d71ee25332a84c39312fa26147a1cc6f1e85541e0d881b3046554163768e94a90352049fe5503877a0d7c1f054f1869e0f82953c581254d5206596950129e131ae635948118e1540612d94ff872e4b927ddc1371f7553f60e380cd04dd53ee12d943b872e52f2635d43b0d9631aaa78c25529e22dbaa7cc2ad064953de29e90aca80b0ed4a0254f392d6218c1c58f5105763d1a9e7d3cf12d553c612d8397297a0ef41f08359065a0e2c5e28bc117022d6c15094f112d63de45e154f18eee4f3aa64c3ab29570cf41ea53ed86024c229aec8c91e4a4772434c77710d1096e12d8b4490b321641b2425784ae22f2940d1f1218948d61f683f129564a028f8c5832991330e6618b9084b7041412d81a490d30ec419982a10b324c248dd923512fe034411d88b323e20a4a130c89927d9096e082819f10d20e648f4886904b60e641dd8f8b26ba53c405d838f0732051c346836b04c222644a083bb1f164d745e283b129e6309ca7ac6cb0df553cea5e8b80a9e32f141cc81470d1a484c5df54ef877653ae1ac83e0a9931ad43a78806a7f30f149fc511f8b06051c40586a30d6a447aa5ec3b9069a0f82a5cc7270e62170aa5bc1370e660b22a40c6cf1995096e12d9446a7930dcc1924c5d8ea2201a627c00b01f9096e12d93fc97db0f0c627425b90d20e6412d82fd877a0ae67c5935c84b72d14434839923d22cb415c8b5b17da09545b78bc5047a02ec1c78bbf04b61b344be88190aa249ac43182fd17012fb65f68c5d076231c215cc869069a0ef47e1425b871e219444c882f02ea0ae412d5257878207c41a693c910ee260c984923b0ede1afc92b53c9869a0edc2cc92c1030603440a49317a62e460a9e0c72127953c3e1dc87991e1d4c5e1bd930690d321a4a234f3b8e3652e2661c33d178131be1c994bc90d321a49fe4c69874a4c12494c37d015b0a3c0564869978621a45a28255296e2dba434cf3b165a532443483bd278121a65968f3b168a4ca4434865310ae02eca0a839129920ef4494866d07c20dcca058c6f18e231a42c8932910c63c9409c93bf0d1a1c84a75870698df08f498b825a92533cec5a2932910d2194c431889d01765054637823d1252330a8cbc1f12206465c92f53c187c20dcc1ba9307232f06248c14f3b965a4f045a294bb29023cea840c3b10f0a42048cc4f3ba32e532479d83bd07c20dd499488630cda2f145c083b127924efaa76c12f026620d29e4c59511fa24e479287210e721fc43fc8bab0ede14842a2853d10362e7c5da86bf08220a6427a80d10ab64f22a75c7f129d31afc3b78812a62f06e498b8238a9bb2f041998b80a99353249e0cb4527822d6aa64c359069a2d148cbd19729034bf4a40519784aa52dc6488c8d18f24ca48cb8862a96f53749944c9f9ef22f02086cb2d178652dc79d94c910d2215c5a280bb0932327c086431b86360a4aa73c2af29cb1d1483e54e39ae61db470a51859e5a3c948c2837b1fe50a1e1228f9b12fa21c47f94283850e0dac14154e19ef23e3c8ee54df8bf619cc2e88764a9bb2f04a6dc86d12ee3de2a6cc7210fe552de1cb9119296d46de1da91b6a96f52dc59654d7880e183294cd29911a953563aa874526894a2e9458f78a6e718b49b954d39ea23864a68c2c31e8d533e3aa87f8a96f52dc73154cd871615d409b8176a36b15dc09b91b4a9970e941ea4f9b872615dc4328f351f353fce1db8ff2a9934ca45a2532d875e4cb2a63c72f277d53162e287649f374ba47cd8802a3f708ec13851b38aee46cc8fd54c38762477aa60c86502ed52fe0279130858b219c45582c4a97b219479a8f5105823d1a8f6c1530b260c1c8f68182a97709545b754b9801e0acaa5bc25517020cc45b74fbb9f760b22a5ac00f002e0262a51c7550bc54bd6138826d009224ca3a0c3f307da137239ed2f5052d16ee3a085bb0e7951fe1d591dea8d70e0c12e53458dc64d1236dcf25241109fe1d287770b2a49341b24255a7fa09fc1dd8255073a04147c5819f26ba09541ce94b70db6528ca3f835306aa09545df875d29722f04a5a86491ae63a3ca3590610d963a52a5cc255073a12040a354b78b06202aa5ad381181152ce0058140a9634124a4654af85d2012c17354ad907221caa55c0210026033aa54c599076e060aa53c39d0ebe160440752c1876e4b02a52d2fd033d528e12a839d23d15286204813d1fb9527e2bf84850ad21392a4ed48d00860b92a45cbc1175614cc5cf53b19ee24c129cfd3b117214dee2b28192a5f3174c317937b004d472639091c89e7752045a24255820a522c12a83470349095612a93fc97bb0e1c78d42cf8b2e035c97c42cd8bae173c3da4255820a)) (q (ReplayFast.packedGroup 6 0x10c473a4d359d3a10c47524d298eae07443064d1d9d7634746948d34ab373424681842f1a0956662b4856309c14bc697885aeab2f162c904559586ee0dc417355938b160eac81c55918b62563e81a836485130784144558b8362562aac6c3ab204d31061c98c40a91b003c154813b291955d6aba8aae825712c4095519b8556466a76ec57112893b1e1c281789d773aec76384311db9562e0da826c9a5310bc6944ebb886e10f475d55899cb2341c10b8e0eab0f0e1c62855858a5e2ac2ac1c529156556062fd85ff05cd55fe2fe840caafb2e342918b8eaaf70eaca0855799762148c5dd52f38b164bcaabbc2a9055650d2103c2070a2955ae0d8956a908316344208180aaeb14d455c55738192009a095c2a90255098e2c68263030155c61d483d6aadf0b74272556d8ec20b9a8cdc74d20f90b8e89684df05c61372819d03315711346268919aa6cb0e6c9b2556b836608c2ab4c04105d9559e1e287a32a293f8e7f18182aac716341318182a693558c295853117510b5616a9348a2170a9c8855565964e14d459855639772148c5d7556186f60dd41764213842638cc71d821d19f1084eab08d0904263402ab0c2150422396aaafc5a703494e3e7c5938f06f955767a78364aab717442e28762aab32c5c2988b0ea8230e1ca0893faaaaf4bac1c388929adb35b412c8e0eaaab16341d495538b5e3f8c0c25551a57606128e5c3ad2395553e5c68531172955365a4852b168549b62c683a924d951b604294549e433c845dc852917454ede174871328da4edaaa4c8c70b614e0e9c18364a6c300549b054a38bba174c3da50bba99a42ec996417f876605fa3a2c74529450ae61e582b898bb160462e552d83c237b218ec31d0325546e11e8280a9d306ec6dc52b78b0240f440551938726219479a92e9256e02cc8c942798e663eea0bfcf2d115e22f40bf82790605227e366859905420ec4a91823d12fa21c444f54b59f1e200a44fc89f103654b414054298e42546a6f2c1bb1bc94fae6fb922d1bc94e761be830b05254e6e2fc86010fe14d3e9ce8b80a53317e47d84f33870e3cca8cbc6e50f6933063048764991332246608c8e99131cbc6444da99b46365c3e68da8a2e70d341a982b281f353a407c85e2a2070d440f891032305077630281dca10b196c3fb431d863a0df27d7c35727d53cee11e9172989f0f2ca0a926302e10c7618e954886330e9494c410d820a04340d2428f801a313a086c105021a067a0abc00d001603ea086cf3b021a0efc18c839707c2055c104825522e2411ca81830d051e4d3a79dc10d077e0c641cb83e102ae082412a8105069e498c0cf9171208e3e2c3ca87e50fc63ebc79d92c7048a50a41be8293232e551c07b90c5296a3f6c9cd84a29e77171c9e98f3b03b53ebe18c8397021a0efc1f08105033e45c43f187951f16498c1a7815704aa4214122826d06fa465c35c8faea10b04348238397077e082408294211c224d7ca5a942d210a3dda839c5a11045418e7b5906281f341cc01080f88e9f06dc011801902da0caa35bc6b70e9e20226e5c2bf057a372a18cc31927f9552e2d09250a3db0ebc19882a123d90c6618c9446aa930494aa3431986320e6417e810caa8f1c6c159489b875e47b218cc25516de2efc5e1815711362d12147c30d06320df41478f7682f70e2c2ba817aa6b3078419c9359239554ce15e8e14aa53471c14154e392d63d6244dc1bb113552ee3258085044104365e2810d2975516610a8e40821b2efc086952b17210436a7192e5021941861cb94f0821b2efca7183972a66095408281572a5209141dd810d033e3e2c1be95472a060ab41858e411f560a4c7d080f501ee516483080271d1e033410a826b0086343aaa3c39729e22f0c5c08f9b12fa530a0adc3b102b555162d190aca30b0f048c25543a31248b43b69091230f461ca4f54e3a9c652ea644c72d191155060dd8e14a9c754cc5a281570376095405d94e2aa7f46249168808aa7b1e7c0b6553b873253c2a9cc2a11f7554de1cc92a6aa6b09f472055338412055a661c3cf19862dbaa98c381059154be1b288c91e4a51faa96c3010305547e156951eaa570e0478d552996b62efc36695048d3f1e4434f55278f2212cc28a469f8f361a7aa92c3af076e3282a91c23d071220ba7e3c45d1f8d20161c68804aa431744280551f86a24c1aa8dc12d059153c61dc94f09f7315047dc48b991721daa972c39f25c954060e3951aa56b0e7c95a54fb873e0df2a68c35106453d46a688f50a9ef07241375299865e4a6212dc57f04b612128fdc0b323f5535e3aa94d69f770e2c7dd94cca9d3007c00c80f8a9bb1b2431fc63f0df94e8e1e58f8b274620328b3d1672877007400b80fc9277223c49d4f9f8f2e53da64fc7991049055e0ab93fc84b71004251415784b60e5c972825b1f3e055c59683bf072e5464a1d825516de0914a6e951f29d202cc64f8bc29f3f54047cf53a38d4a4e8a7cfcb2d02ae096ca7d8f9eaa3b15fc2b5847509c933063998cc0a3271a3413750f5875a464a7cfc25516de0e5ca8c95211f3e2f0a38bc7170ec93ebe2d291710e3643d27cfcb5b072e0efca6e8c9f04760e2c5c083ad05422314a8e4c9f87162f043978c9f1f5e3e7aa90c0b329d2547e436951d92ee327a023c047027d546e066826a993f327c5e15519877e) (q (ReplayFast.packedGroup 6 0x29ec19d92011d463adc7598e1911921cac3478f2522a2205446b86c5124929be3f086290fba1f8c33285ff0cbe17e42fe8667068a2bdc8a280470ede329a091cc87194e320a023cc7d008e1e642e385e5024632ac7d086cb1c5e0afc7834123995629c45378ea31d6e3acc70c872b0d1e454446b89250d8a1b9c75a4047982a31f464a83311d5e3adc70c8cb3058632946e895e10afe13742428123008d45165c582b50bca1dbc67e914516f61e7c3cc82a7173a2e9c9e883ab0b222cfc40b869712fa3cd495f5145866a2c9a67ecea31d66386434b803d254933ce9d68f0c995f148c97f4ca787561644926958695ef197c3328ba10fc619942ff865f0bfa199c57b91451eca2cba603cee521d6255470182f51c952bde333865f07ee10b4597865f068a2bdc5c9833517061f743f186650bfe33f43cf82a705ce301c73e4af799321f743f185fd0fc2199432f83451d5e329c57b8caf1967503c75b4c998fc619942fe87e119e52bde3f085fd19fa4a4c3ee87e30bfe199432f866723e22bdc7578ea3070e0bac09695d91932532c7b8909a9933575464c879f19655766216843b1d563464037809eabab57545e58799170557563b783ab0b220f4a67ec65f16e2199432f8ba10cbe0d145c987e10fc619942fe8cfd067633ce757862919e63a8a961c5fd0bfe389c70e95d30876253467b4cfd8cce197c5974cf3885a10ec68c90ff1d55301e1b8837321d6109c1904af78cbe2f221a2c5f90cbe1f74ae88af7179233cc3f087dd0fc619942ff85f90bfa0d1457b8c072ba22aea679c7e10fba1f8c33285ff0bf217f4333834515ee4b0c60380852bba1f843f186650bfe197c2fe8667068a1f742fc8af7180e4b0c04295d52ba202847d08d1919e61b2c5e84cf39a4633cc216820b1a5e3fac67e55d58f2e02848dc95d51a05575e09684e2a58757445d24c07aba22e94603811b2b11301eae8819b178614bc9618bb095ef197c33287e1180e2bdc25c95d90336575c74455d98fc21f743f186650bfe17f4333834515ee0284ac48f650976352471882171d6d2bde60383450bfa17e432f85ff0cca1f8c3ee87e12bb22bdc5d692c3abc215fc9614f659eca349aaf3c86521352bdeac48af717595796af28cf704163462af2d3ff1a4e109caeac42d1a652bde271812d2baa2e8455b8bb70a522bdc0cc8b150aee0e4c0bb88631e5a4cb45c187991796578e1db9352abb3301c33385fd0cbe17fc33287e30fba1f845d684e30082027c00b80412bb204faaf0c5690ac61372aefc59b239d2bde0868af6abbb028469e55d9872a56541f055d7975a2efc2978ba09e07085c7094c07868a199c2fc85ff0cca1f8c6038f03228a3512a59c13729d1394e01e820b2966394cad6c8830976403c1ff4c078fc21f8c3ee85e50cca17fc2fc85fd0cce0d1460383f6a967070c10582bf1ca54bc6ae98e4704163aaa8d5c3b12353162c9784c078d2e301c611849f167e2d14294852f168657545a0505d8afe1372603c6970142301c82e8aa50d2e02146938cf71a323524728c03d09760afc728505d8d2e2cfa7b2ce1d042e3a8a728d05d07fd38b67598e2d04163942781ce2d042e3aca602c79f12a90fde3f08e88868b0f3c33385fd0bf2197c2ff87e30fba1eecaeb834507ee3012612c0172965302606b8f64980b2cbc781869716390fde24f8ac903320fdc5974ac9872e515a1fbcb011546040459a43458fc21f743f186650bfe197c2fc85fd0cce575c1e785e50f760fdc1a28f030d2e2b24ad687bb079e3c0c34b8ac9180a301e1cb91a8980b300c60285290afe46ac6034ac9821a30245648c23819609ba1a2cecf1df6577476787391d5e389c1e7803d068a07021fbc7e10fba1f8c33285ff0cbe17f433395d7079e17943dd8c1d184e309476795df18460fdc7138efb1d5e1ce4aec55df983a309c6128ecf097257767138efb1d5e576e01e91531f833f041ff4c258a5e14a461195d518493c0e7818eb31c5a3b5c15f803d2bb30d148a9506fa0de16eaaebc6670fba17e4ae88b32abab15fc8d555d39c4610b470e55d18732202279cc5790a723ce298fc39b038a4c7aae7c5770b523f247a352f3870e4c04979891912463cd446993fb0f820f52ae6c3870d2e47dca3955cb8df657264a1891ca50331748b886a3250147a61cc91e8ab8f0f2440f55c5879e557aae1c62b08415706351914eab7f1ad43ad880eab7b0edc8ee54ab870252aa841c23d210647faaddc5870a5616b2adcc53f033d56de1c581769d3b3a7421e84371cc956d60ea81d700161714102542f91a60d929dac34b285d4da61a593b498830e1462046b7873e1ada99bc3af26d14b7e12693369147228c96f52f7876e4bda44ac3ad112948861c49220a33f0ec48cf511b8f7e446a965c56f259548fe03c923eab672e2c2978b8ca1e30e1487854238bf6508a812c58b204a16b2ad8cba70a522ef262fc3ab074e0e9462f55af965256b62978b2692d314d44b455ab871e05e2ad4c3a306f9569e2c5858d17ad31061c78c40a1e343c40bc50598b1a4162ad2c0770c75568e43292e901660e6c138837b23993c8e8e692e906f63c8a82bc3a920ad4f1e06a93c6ab4324642d7559f802a002c0674fe39fc616baacecbcf0a6a2e9aac1d583155d5616ac28aae9d4b3fa428a4d119a2210bc6894e9d9cd2) (ReplayFast.packedGroup 6 0xfb41f78122929710e469548df8b1a0ebc7f148c598fa034a1f1cca92135034e4ff80d307c518fe1cb951887c727bc2bf83e31916148448c85b08bc306b40d7882e81a7034c4ff852f0b62246479a8393234e543c2f0863f13a228343a0c1a50e1b0e544a5463f8b62246479a92bf0d1a219497480b313a244ec25089c31842281a2f0c9c901a627fc29785b11232219479a8917257e1a3497480b30726469c7928f2d0bc217642e985cb07e217741f69041236e12142af863f26de009400d8a0d137628741e58c4f032518fe2ec85d309421bac4dd9047143917be4a186f681a7034c4ff849713d1105e09f84e287c70fb41f98fdd19321d02069c57707b233f44f483e307da245c48c891d1246227449c88651e6a329442b894321364ba47a392bf025a02cc2f787210be61a3446b88df293e262424c849b1502268c990868f016a1624521863f01a61cac3868a59263e28ec20b80d90d9e0a0c08582150df9105e521839314a220a430d8f57118a29cc1d28a6281a717cc815892529da1b1c0698417092918fe540898907c61c8c49286c70c7d1d062bf87409ac31cb4ae74cfd87da39c2664c53113dd31f62db8c7c997704b484d4cb98b1216b265bc3ab07a932d64fb852313dd32ce506852b13ed32ae4f78531141932a67ce92be994b219479a909b09823d1a64cc721025a4f0a64ac59d1ed5322e1f683f310ca3cd484d8f47025a1c842724c878d1a320e05993d898fb16d47b54c7b89820ffa63bce8709e637d2187c30f21f11a163418685053130a60838086984f3a74acd4c2187221a5c2b78802980b01147a245ef8bde301260dc59d0945306660c8c291992192c65b4c199832309c3238c1a983319243268cb487fb00f41fe4c158afa2532607c79b0a29303665b8cbb1972162cae74c0788361452449c39311264afa4a7c0670e16187c4a7873e980b00dc1fd4be385822daa032c0651fd92bde025915894f719fc37a869894f301bc89e4a71822624b2537c51121c1239e5bd83371715061e2cc8186808f239c0234951892e45724a6c3991015252e1aa945a82ff0ea41c082a107a205fc464431b86f60c6a484c3ab0ade4bca46dc6cd204d22061d4858d207120ce0738be2902b0e4434b92ca8e7716342b795528d8b1634965461b872e3e6a2dfc39d0afa48522ddc8651e6a231c4a58f468a1f0cdca6543f7877e20820e1c39b1ea64f4c37541238246070c69943459fd633fa1a1c50f2371085e03592aa83873b1421d8ee4837b14248dc4123824634f42188ece824710b421a8d26822f082c720407b8fc6398a023c62320e100fe03d83f7007e011c2fe85ff0bca1f8c3ee95d31ce210b401e8eab1dde56b48a9407b8c5200c433290fe806317f43f0807b1d9e1f8403d8d3d0fc21f8c332804700f63abc01f86670bfe1f7401884310f76389c77d834305e2301a03dc03f008e2bdc33385fd0bf217fc33285e50fc61f743dd807b022e048c6a48cf71a3200f425d82bf20de454a091c7dd0fc6179433285ff0bfa199c57b8047007e17e403d8d27022f10d421d8e1d1db23a8c3dd802f057e07041a1887b11020bc437789510e7616fc76290eb12aa39148a08dfe80f701ec6a2843b1dad01ee3dd807b086a10ec7518ec51db23874875802f1bfe0d0c17882f512aa391203dc69719ee352469384bb25ae00f47e0403f808e199c2fe85ff0cca1f8c31487e1022e00fc7b29589087610b4af28cf70f3e082c9ff8d3300f6081201fc7e1007e3a2204ec61b124900fe2fe8e71007e2bdc0918697022e011c33385fd0bfe19942f287e30fba18a43f0842d037a1e7ca0e92f11ca63824875806f013a452487d86c51ac2360c6f580631c5e00dc17a827d0c3a0ffc7c081ee837b10b42f2894d258639447774123808e199c2fe85f90bfe1f8c3148ed71c5a10b403682051dd61e7c4a641179932011a01fc03f23e20d145cb403fa3e200fc5a580470cce17f42fc85ff0fc61f84137811724d2395472c809d085a395a08bc5f90fba17fc3f191ad007e47c402385fd0bca1f843dd833b066a31ec3cf8c8b1c2a3a5c7388e89042e12ec21681230a52343c08b8880824700f40e141179212254429b85bb09d22534777403f8bfe048c70a80470cce17f42fc85ff0cca17943f187dd0fc21eec01f8e811cd63974781842d0416342c73b8e3d180a253201fc1bd0376096401f9269042e340c68683ff106616ea01fc03f07fe205446d8e8512a216ea01fce551ad2082c08b803f201a38d240ac42d07fe236c4a885bb1cf202746b746c59c3a38c425d8e26824717f43ee87e11d123a5c25d8e70808f0d143328047024647c46544123808e199c332812323e2307a091c7e30cca17e40238815024647c46424123a5de2e92023caf7068a199c2fe85f90cbe17fc33285e50fc61f7431487e1228a011c09186c5181a33f419a8c768d8b048c3f086290fba1f8c33285ff0cbe17e42fe8667068a2bdc8a280470d8a303c1978ea31d66386434b92d48d8b2bdc3f086290fba1f8c33285ff0cbe17e42fe8667068a451440a804682472bdc3f086290fba1f8c33285ff0cbe17e42fe8667068a4514023876f0f3e1e6409186c51842205619d8e628d8b1dbc3ee87e30bca19942ff85f90bfa199c57b87e10c52197c1a29145008e1e7c3cc8123070e0eac5378c1914f2))))) (q (q (q (ReplayFast.packedGroup 6 0x26c6594903b1659264eabe8b909313004c30292ac8bb3003c85345cb86760d921f9d1b71e4e41021f6c34106c9034e1c2850e804b1dd490440138026478a00dc571260240d41f840138b4e006c0d2801b0b9617640cb801301a6009469a8a74804b17640cb89ff0b96004c2c480250a4215c42d6891910ca26241f683f31e1a04b427287511ad5009600989890b960fb41f98a0d09bd004e2ec89891ad63dac2e581970b46009400983ed07e6412c09f910f09bd262671785ca918b03cc1e38fde8bb3006c63e81a08b9712842e58a6313fe172c7b18cab003627bc2b685d913c223144dd858d24da16b4068892301ce234c4e487c5240a270a462d06f0b9731f400d85cb13c1174e1e391908b97006c0d08a0713fe15c46b58a1d0b160eac2c18f6b0b4632d490d89168b57167440e43f1870a32da1f7c3c51045006e4c48c7d13fe0fbc2e98a330b5e245c79285cb0b56006c4628a9f145a47fc97b8a548037006c1f885aa8ba7174c4c4cc7d0ae227fa2e9c5d90ba6161481745d398fa27fc2d789171e5a0efc7b185ab00360e5c2ec92151fda0f8418b9141131e41044e443ef832a006e00d89b10b55006e63e89ff0ba60fbc2d589891ec64b9454c856f0035174e2ec85d313130fbc2d585cb25ca45444c48c7d13fe15c454f88db14a900862b885ae803743842d58c7d13fe176400d802101f616248438993142a28a451086cf1b2128562d789171e5a40ac9a943ef942a0fbc2e58c7d13fe15c463e89ff0b1216bc48b8f251f1a287250ac5d9142a174e2d2902e87df17643b7921507de174c8708c9499670ee47814c95940e28744dd941b1391174e3b785d9268e28743bb85d293b30d1c80e45dd8b1647fa2e9c5d90ede4d1c50e877513b1172e8708a0687df1dbc3dd85ab0bb20eec8438245131e28541f785ab048a17641dd83972a2635ac2ee837c87df034463e89ff0b560e5c2e985cb07de006c00983f3040a06440c48f030a3e076c659826b016649ca50acc7d033d236e1da88da8bbb00942ee82b30d764bb24f4c3bf1f8527466ca95351d29263e1dd8faa931316ac1cb94f10bb2174c1dd824529de4dfa2d5cc7d13fe16ac4e19279131d16ae25085ab1ad654dc2e985cb07de0fb424d867113d2046c61345ab98fa27fc24d858918fa27fc2b88c950b56246443289e9142a39744c485831856274264ac52119293c0e1a388ba9cbb53344f74d0b9cba3c0c6854e5b86b2486250ac9c3140e205450a4c3d987a24624b0c9611cb6082ca375083876a420a91ac39929d548a67da852b106d3fb62ec8feca42b0efc40f5201876a1b5c06c91ae933320dc40149939326266406b8a209327039c06c89929cb738cc1078e5aa3c731f44ff515981e62fb275ac35928c127de1ca8eb493b30fbc1f989d913ee168c0b3851e9d630ec481345d98bb245646b5417baa1a05ea3e5d4b524751f161d494728f831f143e58f010f823ac23e5c7bd0f963ae23e2ceb71e121f1477f42fd87320bf2887c49b0a9943e61d383d693634b944d84cc9a6960f824dfd5cb0b6117662ec85d30dce35ac63e89bf13fd2a7e4628a9e9467162c2c68a32941b009400983ed07e6512c887813e937f15c435f8f6321f2283450391e31376163490089e1077e0e642d789171232247448d8f2d10ca250c41c92150abe160441089ef19921dbca6689d107c20cb41a987d90c9226fa90ac39924861a3437b8649137e52f47b589d90b424cb44fb5201a3c622044dd51e38b0651a288cc3a929013d8e7b1906fa8d2160c6b54f63a21a0efc7b18ca9872a32a27b1c3bf1ec644641f04f63877e009400d926302da3f8c009813f1ec60fdc2af906f137627dc4ec89ef21762742837c3ed07e641bc26f4f638ede26ec4fb89d9265a054c4398fc51ec627bca9b8d6a910315c41c28880a383148c93d94cc94ab231452a49b1918a26c23f0c7e122e134d6012801307da0fcc2c087511a69262621589889ecb0f247b251b1a06a0f528acc4a125ca48d28a8c8c5153143e687c9145879e169c25081a4a28306544dd506f804a004c1f683f306aa1fac3f2813f20dd44f61e59262a2330e646b550f993c243868f48d6aa0e30e541aa9456a0df13942af83f6a0cb46c448c502b87662722806c37528ad3fb61df902f103e1684a514fe3878a0d3c3cc93c929e13f0679693c69f3b4f541f04f678aea1ccc7b34d35a09604fc2724d15873e1ac440444c7a99a478c26349898a9e2622688cd111a6a3452494c2b312513e0611e80e724513dc62c086b124853d9637082989d7b08f48e04ebb9e9e4a7a743c3ab1d0d3ad61a391189d6707641754e51872a394274ec58318553a6e15383c524b534466888437087a3a6a743c38126ba532244dc2a106661dec44d43f187e20fb435d80cb1f7d3a162c084de9cef4bb48e94e539ee205da728c2a7068e0ba2717c5811ad538b615383471c1b0ee41904df586ae07141754deb9f9616c26c1c0d1030135be1da90249ad7231450a4d2b92323cd49034cb5996a16b268fc3c5276933f61cc8ca986aa0f82652c0e71b4d32564c489e89917166c28a4c7798ee39ca540ce771c1a09646b54a7387764192531c57b192926264c4811b002610ac00d809b13112966aa4897494a31f8c8b84a439d7610d421f843b1d7928ee2d0856a934710b42198d1e9313) (ReplayFast.packedGroup 6 0x6c40d9816b132a06ec541cce91c160844702416b87be06cc0d8819502d6266c7058d01041a38ca4cdc33f14111ff6397873915051b166e189bd072a0dfc2e685df07be1ff436287648ffb1b14508899b0ffa27ea4cdc19b13151ff63fe899b1d2d1ff604b819513ca282499389b70a6a16343fe46c5942203ec6ab819513f61b144db4dc3836606c44de83df046128e608285db0baa173400880191d261af4382847909323fec04d81b3036208d47088c27147126ae0da81b7072e0df24cdc9ab135a1cbc4cd4dc18d760e7cac54dbf826e27326d6c3970d66562a1e6c1b30032008c0db816d281205c207dc9cd01f636fc6d6832d079a27ac2bc83870baa00640d883651196219479a924d1ea227cc24b89e51ff6104471140fb81f628426dfcdad1b7b27741ee8db787be3e2a6d8c32f06c936b64e6849f1b5a06646d8816b82d636d60d98019004606dc1dc930f1aa505ae0d889d502d60cc41cb8e0b1b6706ec4e04dad81f636b45084db19aae26f26d6c9cd071a12744ee8a031b5a3c6c50c4dad871a06c48708d5913aa232c5144d599e6a21941c68d589b57035c0844d5b874a0e9c5274d5998de534a6abc1b3002200640d894712a0d354e0d981b71c1935361d483ab145d238600c801f25fa03f21e6c0fb139a543c50840fb8b7227340088023027e23846d589eb093e0f3409b817d0032007c4c594cd10c63cb407d8d5301ae0e7c97b8d4c9aa706d40db95a926a523864708d51936e334e0cb898a91c3008c008813f139a04141e685d500220064972849701363fec6d592f70b9a004420681b3036227044f289eb026e35446a98d5b19a635646ab81bb0a4a23826d5cc5d0ea211e427143cd8022007c97280ce85ef127c0ce417f8ea24f2a0b5cf8b1b66277417b802300224d7409f8019079a28641e583c902d626dc4e38dab13d636b44f9815302fd36b62d08f9e9b5706cc09b90bb1b7a36c44f983010f2e373a1e6cdb313ba0a8417b81b3079a271c1e389b71b56284495389eb1f761c848fa81a09b5716641d2838b2a124ab49f68e42879b20446d98277079a062c17b802300224d7409f8dab14220bdc011801126ba04fc9538dac9b670bdc011801126ba04fc00c8f8b077a0eec1df816b138e28646d58a112a6e36b64f581371b8536ae1c582a1036606c46e88e431c3237f41618301279e3d1a17bc02326ba006417b816b1b560ef47c54dab939a0cbc4ee42f7a6ba378c4e68023002204fc0d981b1066226f46db8dad1b560bdc15f8db526de36ca6dbc331137a06cc0d882f505f236dc6e082bf26de36fa6f1d35d036606c46f182f5139a0af47044de3a6ba06cc0d88de71bc60af44e64de783624d9419882c1057a26f46f38de926df1f74a835365939a4d760088023036e06c417382e50eb205029a2c5d50366177c0db8321064e0f143d75343947a1cbc5255327941227343978a10a633167492e530faa7a0c8a980c37106414bde05d89c08d171e543c78c9518b9158e34e85631046157c2b3880d06ea1a2a2b1c37106f220342b1868a89af3c9c26b52f38f4e4862978c32f2a714b863708824a5bb07c480e4d618a62358296bc2991cba0a4a30dc61b12314b0e4aa898ea4e3042c93885ae9a37268c68d52bb8532524c7c74f4982a60ccc3bd83af1e914ade293945ca55b4aec0c152a58b1e4a4e20884949b8f48144314daf9b8e36bc2768dc4a5230934ae052898f2a1b94ae34f2fa0363cbc8205287a4e2042a0a1c14310414a0625a815f0a3149ee3d387a10bc549ce8ee8f1707e1483e05d920f24fd47de1c391f707ad49a62c5856d106e481a4c4c24505263e144c4826aa4b716741fb4e53870a394c1f8524d90ca3cd49e0521b825a579a90cc5a1103948362be8c5d0ea211e44f74f5d90ca3cd484d8f5d100148167969040a3c716742be88210286208a263c575026e131a795c02f041a016479581ec84cf099c134837ca32318a438d85e2a2a30be417a8e3e9bdb37e417b8deca283202c2af88211f163c0a898d0db0fc64d9a88fd12d293d446e9b8926aa22b0e7c95a86b7101a1a942f141438c5e20343418142a1c31e640b943fd8bee12f41fe50c580ea3ff2614c055005630a2853d2a718ba0dcc1b89029103e1b7464a50a5870e55c283bc56d0b5941be0c28009a1360024974506b9d5e3bf417b8e4a8ca3129c2c384f68c23166c85245e98bd2184437a8650a0a31ed488587ae8027004c940503d80264d9281dc01327b940d6009938ea057004c95b474580261d127fbc01328f51a7e009869e9fdb004c88f4fdf80264d127cec01329a93e3e00993969ed7004c88a4f6380264b82793c01326853c0e00990c49cbb004c9564e2f80264b726b5c013241934d6009930e996b004c9934cb180264c62655c01325213256009928898fb004c943451d8026147254fc01320ed2a66009906a94eb004c81e4921802624820a1c0130285178e00985e2804f004c013409d87ce0272531c3951f3926662b7858b1331295602092aa94673e3c9844a2d91a628a619794ca9443008c0b54a1daa46232a50ac03d223528360228216940f010482849ff9962320464249ef895a14e426e40a9802609c413680a91fed27861df949093930dec1ba82e49387013c896913b226100c633c8629006219d212fc1bb04bd26ee00980c32ae5)) (q (ReplayFast.packedGroup 6 0x234c94f89b6934f0e6c470499daaba3d623fec7fd1aaa4f0a4cac1b70362437a00fc01f013123864e095cd140502661e782f6803f09f400f81970b3a48ac00c802311c205c47bb401f84fa0f2c2ef80fb0b9a17540db903d0b3a48ac50885770022006400f8197019e265436d89a701320e944ce8a37017629724d3c0110aee006436d80991e2626760d981b1146926564d3899d132a1a5c1d291f69367129c263474f86924b7213eca1114321d3c07d827d065a06c42bb957b2b0e26b639088cb24360baa40dc1b703620f361738c9905c90c8609694c084fb1d3c07d85d50366006401185df036e0f343b787b906964d741b8832102da09f454e857701f64d741cd8a4d032e446c4d9427d804600640b680fb26ba0e6c0d887af151a164452581b101f61ebc1d5935d07360dc40d98011036a007c4d68197019e359498281891192353c792881b0d7e09f414e8a52935b02ec0cb89ac8f5f0eac1c285770f5d0f363a780fb079a0e6c50880fb143226961d589a4879b1d3c07d83cd070a27cc51781971a9a28641ea88c91e4a36e2517ca2f14220eac1c2857707aa23247929199147e3c4c4ce4a2f953a29b452689b3074a4ec499449a5870a06dc0d8857713ca4e1c72947af93ca472472942539192232c45e886504a656aa1e6c1b306960f323a7ca2f1412177c2ea87af03661d3c19683cd879a0c9a3a7ca1907561d3c9398a8c8e9f28641d585df0baa1ebc1c281b3036e06c42bb8a6513ca394c390872f025a296c176837107361d3c522911b032e2692532c3ab24e5298646983f0945f0e140db81b114ca2a745478a6d15362a2c1d280d313ca232446587210e5e3cb44328a61265a426c517812d05da0e6c5269329032e26ca532c3ab0d8a0fc44648f2514d247748d28a648d8b2824196833706821b1451b4a8b94da0cdc54d4a69951646645344d5b879e44726abc32f189f0e1c99f8800950f0e1c19e8ebb1f692a0e7e495ba947b15bc9fd46db8db637a24f2d22307a91b6e36d87210d8a0cb40b585cd0bbe1eec4f287650692277450889d5070a488ca6549fb82a64ada4f5c3851bc527964f28dc302d6127c0d049e582d627746e18c5f032e1b6c362832d138227ec4e383830ae20e9c1ea8cf311a204b42c188c72b7627cc51e85350a6227949dd89ea947b1c8400d8db5143228863b791708db7288454186db1316065c4fd46db950e2a0c51e839d1f160e8c0db81b105da04b46d986c5069237a46ab832d0db60e0c1ea88cb10ca3c3251ecc4f0d8a05ac1ae8d57147a37a42d38a830d8a0cb40b581b3036e0f0c0d28c5f1bda356c2b88df902ce2fb419580d10ede27044e38a19047a0e9c79e4d5b947a37b46ad85711bf356ec4f94ded9246234c1ea83a7138d356e1e181b3036e059c9644a879506313c362816b150e0d741d083c31f152a1e541816b0b4e069462f8d570d8a0cb41a48d5b138215c48788a87112628426f4cc4f1411379e29890769bc716342b883d511a2231c2d74dd19e6a491a511c3a9074a288a541cd570d8a0cb44e08383136e4a7c4658865075205ac0d881a10af63744508889315064ba26e8c011004606c4405839d027e27346e7cdcd1d2e0b0c70a4dcb8ade16b26e4c12d1e71313e0b58c4f13b9317e0d981b5078e33a2627c6c506ae03ec0b58c4f034128f61c083831479313e4e08dc30d8a313c1ab80fb06a20cb40d981b11b92317c4fd4c4f8366006401181b1189e45c47bb87e3022208d262fc3832a22317c1ea88c91e4a271c50185dd14313726336811b0469370e510898a9b7f1f948b84db9a33227526dbc0bb02e91b6e51f8a4d074a0e143bb83d51ca623242a886da9b6b1f548f083649b670f2c7c54d5782d627726aacdbf13d52a5e6dc8d5504b23722510c1050022007c06792f71ae51b16362956b2a0e117c4f246c5aad6004400c842b255505ae0b583bd07722a5c5108371036e06c41aa82e705ca36d46ab81b31b661f743628961137936d600c8fe4944305ac1df8a190bbe05ac1df83b90baa1ec46ab8a97077628841a989bd1b6a1ddc5044db5836638fc0f089c69443177c0b583bf077217543d88d57077a06cc5108db39b6636d46f68dee9b6b0c048a88e329b6739848a88df8944300645104d5782d60ee44ea4117836606c470a81171cc52a5e0b583bd136e2a5c0b583bf1431354e1ac8d56952f05ac6a9816b077236cc4ea83a3152e27326d9c1b302d616644be83a310e2061406883a319aa20626afc6d701ce48c26a9c3bb138d335635f89d0952f0a84a9189c0948f08f482f46c586a6541a0b5c1b5036e05ac1cc837c82d736dc7c5816b149615dc1ca8a3d03621b1452480fb148e356452fc91907b11b1652583950b9a177c3dd93430eca0e5451e81b127863adc718812d1b9505ae0b586c514be35cc543c1b11507096470a4a5f8022007c08a80ce82d71b147c583df2ad606cc0d8816b146b517c51a416b872a55ac008801f137a297c52e80cf02d6273252fc1b3036209645414a5d836606c452bcd6319aa08346af4a398ffa2a5c52f8733150d1ff63fe8a570e5a2972362cf8b14721b12674c0f30525266e0d88e148d8b0e5436283df139a33a46a981951b660cc44cd8db513a936ce6d981b11c15354e10480110362265483c81bb1aa626741988e1899d30e5436283df139a) (q (ReplayFast.packedGroup 6 0x235c82a89110832187c6fd84e921a23a6201ac4bf0072354200fc01f006a26f436d839702d606cc0d889a707ba08c408a9460806b00d400f89bd0db6176c2ea81b50bbe06dc0d281a118be03e440d839f29f636cc1e1818b031e1ba447040f9803e069401a89bd0db6004401189ad073604fc6e681b11c2a17342ef876504fa273201ac9bd0db600440da802301f63dbc09f89cd006a06c473195331b9900d607c81b1137a06cc0088023036a1b6c07d8f6f027e273420b8235022204144de86db04a206c47478d731c2a36542f58034882f06c43f48dce84fb0b0c74b40fb81f226f406586da81f3007c4de8d530349007e00f89bd1b821b6a00fc9bd0db6007c6d68e60803f26f40d981b101f2007c11840f981f2007e00f8dbc81f303ec4de85d50b9a06cc0d882330ce2118422c80fb0baa17344de81b3036208cc338842b01f217342ef8765137a1b6c12880110046105c47240f981f617542e689bd036606c41198671085626ac36d82510bb6177c00f89dd0332521407c898b1b024b546c340fb937a1b6c0da8023036e03ec42591d304fa3dbc3ac93a0906f15bc29a8589106e3ed24c5c98b1322039c4cb48e58b9a177c3b28011004604fc0d88d55147236ec96a8dd282d706d40d888e502d534fe7038eb71c9a083469f4eb78436083c67d4ea58d2e3a6a1b3c6cf01ce0d9caaa4ca58d9e329274dc56f1e6d00d6052803499af335c12c8d449cc3007c4ee4e438e5e504271fc56f07b138ce2cb8e3181ae3cca706c523206d382e1cd910a9c134684ade4e05895a14e428c4dfd878e53ea6fcd12d0096138a6f6c9551d4937a61cc8fec9bc747ac924881c9b93073c81d4dc381ee03d40138ff72a3d36e63368d65846e010c1194af78c162bda6a8c11d10b91c0e31387029a9f00fca674d4d8e42514a23bc47708de13242b54cf385ba24ca66ac00f001605c20c8c1130322067a669c043227131ee1c8955d10052a761c2903695370f244104a95867a2752345c68b0ea2429a328c5230ca127ee1d789fa804b162c0124a8f826e3d9a01dc03b18f5268e21a89a294f7179c53d431b86ee0c6a546c1b723211c06380929882ff16040bf4a8b808241e2308c5390c2129f62d1928094db0e5ca2d4a6987924b824ecc3b913b127be2bc89ee94cf0d2c74d4a5d8b0656fa52dc3791ed5294e3539340949f113c87e4a4d87264f020f1c1ab03c50bce1d682f2914723444514a4b87824e72524c3ad26b1291631b92f894830e2c7a84a3f8b22467a18cc381063128de1c0929a84ff0cdc13f427b875a09ea51ac5f9284528be1cf93a294470d3c7874a198b42286250fc5a107320efc0a142af855e1c7a0a1c143205d286693d8820942346144644a098ade2cca501c3bf24c50d9e1d385510aaa124c8c588f506ce4cc24f9c0d7092527568d885ac938f481448b49c199aa409a4dbc3c906f926b60da81b1019609aa425c35701f500d601a884b20a5266e0d9899b1c82083c74749ab8baa1734a83956b012e19c24d3c9ab02d5269619782a12a6126762b88995870a564a4c5c0d901ae287a4c3c38519e523863d881b31c8237ec74c89d10602293a40dc39f0d62562a3fec1b3003206c486b945e8f5f036476e46c58e6e1cac2e1427d836e06c41cd82e4834f0e4c0a6c33507a9007e0088023003e053429c8141034e355429f8539147217342ef87631bc1069e508801f029a14e429f898b0b9a177c3b18023002205040db81b1130d053600f827d0ffa28440a688e1036606dc0d881a70f5e206c362837106461eac50c46c583621b1451f899d093a299a362c385074a532c4d689e4834f1b140d981b70362206c1b8945106461eac4d381a69317173400880230bbe06c40a093b291c328443fe801f0b9a004401185df1315053650887fd003e173400880230bbe262c508827d02991ff607d827d26ba0e6c50885771382127450188e126420ea46a8427d84fa007c50887fd01f60d2c19683850022008c4d28141132a1c8416c89e507463e2a4cac0fb036e06c4176837124c603ec1a58994934b03ec2bb859b070a00642bc84ad0eb24f2c9268519025a3f944658e53227a532c53647fd803e28443fe83ab075209f44d249a7874a0eac6a6816714d926964db917114311ff61968385036e06c41ea89e511961c84432909b025a3ce43fe898785da12744c347978e42372213ec01f070a09f407d834b0f2e265454e849d1e362a524cac49d065a15dc4ea8a19074a269c4d2427d893a284400f85cd0022008c2ef827d13171d9409f8f390ff909f61968385036e06c413e87ab130e36cc51183d513ca232c390886519760bb24c3c32d0736280c4ce89c084fb15dc1968a19075626941cd82d705b209f479c8a7d2b9a290213ec575070a06c44f283d521e2555c44988cb10ca426c09684bf132a389c12c8a48834f15dc1c283d7135a50420a6c39b1035007e00f8a110aee09f40a68db31412069c19e89cd073627044c38a032642334a4c3d319138e3c54669496d847a1b3c4b68f58834f284400f827d029a36cc2bb81a7264e0e6c4e081972236262a0d3d55d1e8d0536011801902da0e140d38a09130e27cc4db83a90b2628d4517929f2aae4ab415a88c9119605340a88f2d10ca41ba51aca09065a0cdc9a289d4945f15dc1c28a2f12ee4c9c4004a2f870a) (ReplayFast.packedGroup 6 0x26362c0880b100e0dcc35a86a3036a135c83e82d692070f143d1882491f30a8419982788ac71b642b1448fa68e12b42d28f77091e1462477c7ab14d121e63df88008d3f0ea4aab45c18b46045c0c945bd9eda26922c8ca1128e503f67bb89bb00ea02bc13e80fc8abb1a5c63d44c58dba4bca261c5a1095a0f2c08b934703265514247c51f0a7645b21f5c3a513a90fa61e587ab1801026604c89fc81df45c428385131dc903ae07780eb00450f9e2b78a831f690f963f5880a81330f9404c84b9091e125c65543e58b8202642ba85910b7a123c1f283eb07d21574460886d11f2533426284c3025a1c844fa89cf1ca20f9a2e0c5c1143516462e0848f0b2216642c98a908b2317042de8199091e289c2c88a308b831a7c2de43e787ce1e144eb40998132277c2e08a1b0d3f066434f89b887cf0fac1f38a388d3f018c509848f13ea496c3b7859d092e0fac1f383e90b26279c2bb855d129e21e447f932d09ea275c9158a748b8316f42e08a0b13da54dc0cc819b0d3e15dc51589af076e31f234fc9b907d60fa42cc88bf10e232244c645c18b7a23bc24b81990d3e26e41f389030b81240632387d091df123c4fa469f8a5a279a2e0c3eb07ce0fa42c887751201123e2dc848f0b7b02644ef45b78602427a247c19b092e166c1f285c10b7a0f9c2db848f1dca3b3c64a8feb08f611bc23c8e4b1af615ac2848ef7095a142c77e915d0d3e389c12c8f2a891f12740cd8199092e123c4778a451372280c4c68a050202286a477ca77196a2a1453f89a1144a280c0808a88891f12740cd81991372263450285970202123c4da8a1b11de0ebc03190450f2e29aa4e6d4430ce11e5e79a886521361e5c7a34099892e279c6668c5f0132334c65a87bb17ca12b42bc85210b3e0f944e6864714360f2c2b5846b095a15e42f1846f09ba17ec7694cd38b721274502849d18be1eec3238cd2813302644dc4cd387ca0f9c77a8ee521863b3a666c49d140902660be8098997f166c7024cb58a6627b262fc49f18bd32c6277930898bf127462f4c9587ca0f9c64a4c5f931a28146588c5f137132c665889d714162734a0a8a1a99630f9c1f483a5139a286c505913d070a27d4823858f0d7e123499888f49957279c4f6852513e9325669e8ecf146a3b92644d5e3137131f64da8a2a98bf0ea44da4be593ea29d62968a0a948b279c2998a0a936b035c4da4a39929e458251ac04500de026a50fc3c90ba928667bc833d2ab927361d589cc942b1ccc26349dd854e502a4e6d1df11e616541f383e90d9612324dac3e707d2165c7f8818493530e1c94f448f87ce0fa4246848f0d7e035c81889a90d9626d2488c77b075e054c81649039222240cade49bd90e241024ddc5a3239d26b61ca906c9357036406b8be4934f0c04795499b84ca0b524cbc27d032501261228373055a09b47c280490045264639f85552401262e1d6922692a70e5ca75494f87d20fac45f492187824962488c5530aa21dd427a48e587264b2a470c6a3004d235e19b833316cd212e5b9832f1729206e6448c8d197e1ce466647fd8cb6071478e8a35235a09243a380268f8f0ee4983925f03e20dec3b7948905291d161d58387121215bc1ea87c70f9a4684acb473f876a1b5c81346e98d663ef236dc3832b25050e1df83990b06050a108cd0f04223902194ccd506511a7e72583011c051a2e46888c70b1615bc2d7467781e60a5a2f7c5ef12e5188e5b481371735187e38587bf222508961128cd2802300446f446078022370a2fac0110d15050e00881428bd7004450f45e38022286226bc01109ad177e008927a8bb7004488a45d58022478a054c0110151173600889ba80270044009451d8022418a230c011205511460088744882f00447fb43fd80221a7a1b0c0111fd90c460088a4485af00447ef42c380223e7213ec0111f1d06de0088f62836b004479341b380223c0a0d8c0111ad5063e0088d3482db004465a416b802232c208bc011195504460088c9481f7004463e40f98022147204fc0110c0d023e0088a7480c7004449040278022178a011c011004d007e13381d88033018c85c4011802205ac00f82090ff9004600f82090baa17340d981b50362027c00c811700220d8c1b082d71336517c18990cd0cee118422883110a35004608b809f0022008c07c813e8033044404f801f041217542e681b3036a006401185df03623f6c08b80fb06c60d840b682df05ae0bc470a8e411336517c73e8e971bf641443118677011e3a6421584611ce213cc50a8e8881f7045c2ea80191fb6007c4cd809f003e08242ea85cd036606c43f487e30fda063c33a8e151c82517c07d8e7d1d2e3a64744842b0c46116417884eb142a39c20c7c09f003e08240d98019036219ac871945e822f045c00f4111803e045c04f801f041206d4867809f0022008c088834b027d044604f80fb803e08241ad80f985be0ad43dd832d003e08240d9801903623854720899b28be01ec74b85f50fda438c22c84511d323a242158e711cfa12ec4a7409f803e08240d98011003206c46e68e151336045ca2f803901f21eec3f487e30fda3a5c74c8e89058612fc2fa870b0e7e254c807809f085611648578e7081f3007c0d981b128be045c4cd8e411c2a08242ea85cd0032008c33b808f085611842288e711d1239f41fe80670c46)))) (q (q (ReplayFast.packedGroup 6 0x132c92886e520961afc371890d13aa304446744cb95662e3c02382cf034a4b94266859d17c2287c928839d0d7e243446488cb1e5a24e443284cb260649ac5fa85550aa227ca265cbdb0752132a486c36522322fa419e8bf89187165c72644cda5ca16742df91f121c20e1453588c307a213349538c5d06e21a8c4da48c394d6230c05d8f7317d20cbc5f548c3986e0cbc61d44cd9192232c4678f2d10ca215c26580bb2606230c08444cba6a62f6a023cb8f1d4a0b3c0d28a2f171e243415c839d1d6e45c4823862f0d7e253c1b28047119e1b8c4a183639fa62752023c1a50c5e167c167857d258e42fc73e8e63252a0b34403836321de133426582f1041239047388e89085a011a517c2cf034a243415c839d0afa28bc5c78ab31d6e0d94465886516864c0c5d4490da2e2411c317857d145e167c8f88497002624343c781b3217e11ac94a86c5096e431c7df4ebb8d7e3e0275bcbb9067a2db2752c3851e362ef2505ca0b0525398635b81b29ca306ccae3490da08e45c48f88e3a8ee71adc8238e3b22e11c96003882c895304c441a85c30e4a12a43b9890c9c9b0e0c99c45db8d6e176c95a82d70f2a571a721c3ab0ae23c4a71dc78f05ad38e636790929c6f1c6409384b6945b4d242a48e88903f0e0451641b1a6161b841e4866d2666207c3c781b09c0f3e8c1594e059a9e06ca6fcc38718de4a7a530c919124631bc530461781ae185a6f4c38b02f1374e2e491089b9f1a349ef4bfb9eaa2fea182c1e30609372e41888f69b8741941ec4dc19062090a5f0cab301fe2f846ca4dbd90ca3c8a6ddd43f10e134a67bc886f20811b4e324833f0fb5185e4a28f891b550b3e5dd8ab30a3a0b3c30b8bbd07561b4c5a1947313e34e2446546d384a215dc1d589f12b0e47dca0888c90bda3c94369461795660e1c30b8d291eaa2c42694d319176e34a46dd83a516fe43847ab8bb914322db26ddc577048a4c645db838707ae47dca0888cb119e1a3439088651122250c96f92e9213602cc0968dbb1772390c5b6839b1c164c7c24b827316fe2cac5ce81b9066e52ea6ddd319176e125c8239171173a1afc0d986fd0c962cac6d9c1c92325185e5598b592036232c432861726522d0a30bc617093a2eda30bc0d92036232c79a8f470e424afc3468865213604b497480b50166233c4a18857119222741d389f10d861b3c14186fd0216185c10a805916564c7c5b68d550131230e06b8bf48da716548ef881924121b4436990cb0e16230a6d6c5951f05326e1d583a5193536060e28f1c94d70ea453546998d32230e45688c2944f06d48b846c5944e103204cc0990d89002604c8008905b02644164d6b813252e26aac09929d9078e04c81e2906b026441a48278132209a461c099118523de04c88f691bb026446e45c38132170a492c099124920c604c8830905702644154d53848e105a167c51d15662e3c6a982cf263206645de8b112bc621c443292e9265202cc3748b42859f2edc1678d29a6422d0a167c2cf03322c441438bbd2062496c3728d28859f066458882cf18122d0a167c19916220e5ca7794f116562dfc1678085092e2e726a9cb8f0a3a2d6455981991622035606a93a49aa3567c8694d35869a52f41b993069a530eec1cb8a6d048a0c4c3da871b06f9334e32387d8831f0f1c359839b048a4c4c89d936d019a063a666c68d29f90f6e1ed92e8996b08bc0504cab8b7234f264ac5b91d9d322636780d91e9931f62978ba8831f063c9e292ba98f70e9c11e93152609147628e81a498bf24644918c6f285d147628e8bb4950b0a848e54a13923238fa28ec51d1776284c5594a7587223a92509d2791c7e186c5a1451d9776067c5598a75150a2d645dc851d17722acc5db83930ade16241ec80d90d9e2394509891712321a345d4893910ca124c9748c5188ca02cc12d451d8b4a15bc81786d922e21afc36e858924f203641c985af14262d0c48b8919175224e479a91930afe124c7da846516da074428e4c018e421a345f2d49f04b62a46200854d2b312a269b69050950b2acca0a892b16b22dfc5428bb726422d0c31f935b16552a16a0a8b7f0b4a0fdc0db894f0cbe1ebc5a183970c7e2caca2b849903c21f945ce8e3b1c6e10cc71c4a83877a32a253fd3d3063a50ec1594a7788ba50c253acbbb16b22ef42b7873e94d70e945f54a699f362462522c2a72399273e1a389ce94731afc4c74a31873e1752515c65f03a21ab4137847b1a51289e00784b6879b0e6c0e282a70799289634689d494370eac78c91fe941704945054a13a34e3f246f34a11874e40e2505c07702e12816365958c81b7017406d89ed90ca27b239dc3b301ce1cea4fec8c9122e25ac1ea8dcb0f9a28f24fad4f32a4527b604c83930aee426c0bc811d0066450a4e7c395054e47344e741d583aa46246fc468b8d16561a4f3c3532909217e04c872f00ba3de49e18975023a04cc788815925d23e5442f49cf90e225f498494a90ede0524659494f8c6a273a261c5df0985026604c85710b12253cad049df870a3142230c39908c1275e35495d093ab16040478806939f3f6c21480751eed26e63f8865f055e009a38fc4510fe2197ca7380268d3b30ac977839d0ea615842af86a90d3a45040d983770e3e207436e8110936b06cc41049af8f361e4401349a58496105a4d0c3472909) (ReplayFast.packedGroup 6 0xef41f0890d0a023d4435987070cc6195c116906d1ed209ba280c397121a0ef400e85a3297a1e8437685012a421acc15994fd27a60df437882470c62045c94747a1872e0ef400e85a3297a20843d087a71256551c7cf8f6727a653f47cc94310cc637b2201c4030d720724334860ca287084c8a18e10861b1e943d6830c8f631ec428d4be781b2035c5f351618cc6009a664c397199145461cb86ed077e0f8414d835f049250627ccc3bf0bc514067cc862f0a01450e1ee899aa27f09249d34c13a50a304a14dc6ed258e0a6a832ca7324662fea0fdc1fb14e50c361869064a23b1eac4ec51199666468c5944e85895a3a12314c41b0c52146a7cad0bf1f2944162d093f8a1a344148999078840718e4101928e8cf7172433d50c7a7be4172831cbed2806170281ec92f20de40f23d8c4b30f6140f6aa3851e80d712b4020806b01350106022804109bd3e567ca86ea80d701ac03791ce9e7b264458d4eb5a5d22d823b1c4b30ec5381e3d28026842f42a410b4c9381ae2c125f0c5b1123221945f08c92998b3cf46624dfd846e37f411840a9953e02a26f6c1c904691b7e23e856a883b557c1cb85a714061074122870d077629b4a7794f1033e168c83781db0fca2fd48438a731c0e064c36f916497eb24b45fa41db872e0914a78870d077641bc2d194ef001e37b424c81da9bdb168c1dd8a731bda064a0edc92d21a2145a007c397048a1c341dd906f0b46280c87e892d17ea145c3cd937f1f424b6c831826d001e076a20ed2e5083919961cb8eb4883b557c1cb85a728c210742a0853d0a42557c501834f06aa0d64332924103fe005400595b907ba1702332c0a1218d1076972955f072e169c20e9460803b0074007943b0b81107620e84992abe0d5420e839729e2169c332865f0caa1f8c0cf83970b460ef48368af5a2261462332c35906aa0e5c50184830ba2171457a84ad209a18c460785a3033d120e35987070de2171c124827104da03340ed441daabe0e5c2d394612abe0e5ca788a030b4e0d64a0086ed0946120c20e819e8907294ca3e845118761fa481e441daabe0e5c1de85a714061bb452984a306b20d54a78866528760a3c87b892d083a1f8c226851a883b168c57a848308c6107454f837d20de551c28c4665aabe0ef42d185a709460d541cb94f10326057c0b28bfb019a44643f186650cb240148368514a233169c251955f06b20d5457a93f3089e449ca938f6704dd30467208e8f041e3852241c5a30806101483689af090629f46088518a22b1e6c01f867488a351f45298450998b33144c88c62a227455428a51099ece3d8287ecbed1c0d438e0398069046d437e122839723b23ef286bd12704d543468b692c2a19f06240cf50cb838a4e647b7508586b242124e0c3b51381431e86390cb010a433ca2a8b65170e2e249348b7ca19f2d5c5a78b6324d22d82865cb69174e2e949348b9aa18f2c845948b35166656bc93450b99a1e39c48008dcca1132d5c2978b549f7315041ac8fb927c619bc8448609135d381e1dd8397210e29cc7038fa31f421e3454c4e078776091461a9087002e381a857c41f0a823c0cad2851aa14f518c86b509f84e21814135507da03e3d9a83bc58b163541bea8b837ca0db12cca8b9065a7a6009a831c9af2a8e4f4a402d2251009417e0808b0a8b770e4c4be85bb13050be63e882f90fb541564e383d897bf035c06c8bdea0a3168492e504d8d66294c3838655004d3d861cd8f60a07b106c31d503b8eae197c3fc50398dda294a61bc761186d379e256851500f242b22abc5571bcd40de1d28b50a05b18ac28d502b83a21d5c33293249fef1cb4a084ff1919643e252cd1a30a6229627f6c7ab064d3f96a3e8c9929353f86256853d253923be2d088ee9fbf03345fd4cc78a7a551461dc53d0f3630ea649cc93299a331a7c7c7ab1f1d37f62ff86709bf309146fe4af58ba217143cd876b0fdd1ac63588c5c95e3246449188d31bf12b5e57a8af111b62b5a5fdcbfb018a008a7edd2d1156126de12289b69f7f0ea4a554f9f8f423e7c15993d30bbd3e7e2e285c90b8e0acc8264f9d8b1a554a7c7cf8f0a353e5612482709f1f4d1c8b68f769f172d7c2988b5682d305a44258b789f134b1c411416990963e220b0c16902c2008a7c4cb85067a2d927c1c9571ed51a861e586a10d5a178a4eec34b13b93e062b0913e9ec72b8c74b48d79ec62ac2425c8d710953db61bd931c9ed70a9c1954f678d721a9c0134bfb97f6008a044cd7b1b46392c69e8e271df208340444f638a622ae27a8c5a709452bce2b7856d15e53d3694385b09e7b14c46394f3385aa09aa795c45d08a60142793cb89065e2dda791c45b04693c769038bb29e1f0d6c3fc4f038cb219940134997878e265a752c4b30a3124cea5f893309b9393694a8a52987712b422889af186f101c82e4c1182ca062408b8bfb953e3d6a5fac51f17ea14625fcc4b50b4629f428f8bf58a822fae7f5916d1f552fa65e7853117652f864c88b5e93c347ac92489e094d715bc2c486cf0b5257247be4a2f953e0df2516c72f0e722eba4f9c5a7145926d68258a2c921b0d4ca30455586263f82266d2e5059d132e9a48bb4808f069424e8047176d09e619e930304f221941b492b8808f2e3c559804709960e1478d8bfa8997011c5c78ab3034a0b3c2ce84cd17c2)) (q (ReplayFast.packedGroup 6 0x2fd2158c4ad0b4609f41be82b11ffe3304a8e430b8ae2235c55c8fdb250a2b8c9e18aea8403059c3d5848e812b235c1cb858915e616b448c88651fb63e6c2254015802a01cc07f917b1b290056aaf83bd003a005422885a70b46080404a86b3051e0e5c1f0865d061508d648c8cb8812b01ccaaf8015072e0ef41f0845106aa27dc2d3865d046a15c42418397077a0f841aa86a10129120e55e8661138246a456d877715a91146228849900291146039955f040215c400a8f71090655d42289045157a162c2d6891712323c9479a91b70c71114603985a72abe005410084832aea15c41cb83bd07c23dc41af8451157a162c33085ad204a246479a86d70c71120e1cb83bd07c2168c2568a030a7a0d6442084830f421f8c6f348418a7a12b42e885c5181e18c482647a189063fec3f185148e0f2ae49428aaa8dbf3cd44dd463995b62b749238ad28403169c100819e8bd318ac28a420180e6557c00a8571072e0ef41f085a70bd219744fb82350c72235c1008aa3157a18ec33090250d7e1b7c22d8e888dbf1c1ca278e89228e3842330c3b1125d18ee2a78e888c73557c6548073077a080455e8aa700e60fcc55045e9814601cc7ed8dcc846b49044d342018b4e067caaf8015140617a403988d70b4e0efc2d0902f046a1ab41cb9457140641141af81d104de08044108aa31d12153c28386611eee43dc8a145e9aabe00542d3819f08a31684817865d09321e82108c2111cc5081e0688149108108062d090451bc50056972820708a2557c1cb801504020ee47a8853b07c20c5631c90f3062a146a100c2070b4e500429d84a2802b01ccaaf8397002a08041dc83e1068e1bc2100d55f00e6081c00a88d715e6114492489e104021b7caad862d0bd21f0456d88db15fd17a622882072abe49042d383dd134e067a187c21b1c290056aaf839729e201ccaaf8a0308a2081ca00924103fe150400a800b061e0ef42e04451a5ca01ccaaf839708a20f841df83bd0dda03fc48644518c76114403982072abe0f744e386ed0bd23d4451790f7121928be29d84ad293251f416f916329be38424e3c5a1208a4544411463b80e6557c103845115e6235c37889f722a248dc36f863b154d1146972955f14061bb40398f51031e294c22889c71f2240ac01349c795e62af42c58ad70b5e3f2455d9207155117a697285e8937747546de49a797da5094831418f883619640c745e995962b1c5668a0911b50c3e579830f2b0a16c44e385e8925f0ed456a47638d9a35ba103c0732abe0e5c2d394bd040e0a3ca1d80ff077a19744978665027e1d8c4d3853b1ea1269e4dd954500ea551c51746df95d22bec9428af8840f169c0cf85a72abe269c37683970cba1b7c7a894bd00e6168c1de8193151612b429d890d1faa081a545c0a30ec73f6c9728762934f19741cb94bd0b420efc4108823033e00747cf490d93a22a9a3b1c76715722b8c6f046f18ece3d8c55c46df9ea2557c1cb94bd140640e47dc465d872e243231dc8db157917a65618abf11b62b12225d5b715c9107689f86ea861f2b6455f902315bd063e3cd863a815318844d34073aabe169c20e80730152112c23e819f00931acc37480c5077609141cb818f01ee0df402495028153169c0cf85a72abe1074039844b08fa0e5c1dd8a6d04ce14042f482650152263a132c245061d02a60c492e514da255c13280a88bd3169caaf841d00e6112c23e85010312168c53683bb048a0e5c5f58313251d14060c485a325ca29b41dd8245072e0d7c664944f26da1a9c35c826b1ece4b4c07c827d14fa12d4095851f0836153a23eca6d0776421c539863322ca4d8c0cf444baabe01cc5368245083a0e5c2d38fa7297a54041a98403033e0e5c12283bb20de168c0c4827d242603e428f851908962faa07cc0f9131e552c9fb440386a60e5c12295011f4e0eec8438a7320ca18cc1119213227e009a133c24528c6091485390d6846b1b647cc420388f6183204ac3970b460ef45f68193003a540c0b28bfb019a4d32039d55f083a025403990e521ee02841cb83bd0b464b945f681932a06059483c8a8b21a2509c893949b0d7211c423e837b0ad61d8c1764141840247ac316870680e7439403984992abe0e5c1de85a7083a0254039801d046a062414786b307c2168c10182670616169c0a0854f1d1242e48ae945e84cf557c1cb83bd083a0254039801d046a0a3c35983e10b464b94ab285b112323cd4133830b895a15fc222846f08e609bc679915b09c9099e88c8b3080e7557c1cb83bd07c20254972841d003a08d414781891ea202a4132924100e60c2c51742659a1e3904a2f82151d1e4534314916a846b168c0c993f302ca3f7a054cb33166229647f28b28812b140424c85a7033e557c1cb83bd07c20cb4a5e85a3003a169c4868501012a0a3c496841d046a41bc05484710dbd02a6054837d00ea40f211ad2e50de204fca4d86ed0ece100c2b880d106f62a7c034807500e633145f0823504ce3c8c7444235841217a4132847308fe08d42b5865d20d917a62d8891b107210ac744845327be147c3b787d91e9a35cc0158e951d2617a47384cc58a422fa428d899107b21dbc6628f69922e3c947c640958b46064c0b28bfb29fa03340e38095080a11c4028844501451bc64108f9f10451406872955f072e52f420e85a70b46) (q (ReplayFast.packedGroup 6 0x1be4348869503c60a8c25446f9a8d61be432281c08e8721945b794cd175608043a14cc3879e160c6618c2b073a356c5da8b5b16262f041d383cb03b6232444e88af11fa39845c0939f0ef6163c71c80d11eee05249b08307242e0a7c5d5837d294e1a8c1274e61913a39845ad4903a2d2240a661c3851ab62c4c3a18b5b074e505466183d111922274730c6cf21260344a0a8bc1176a3ddc0b1849b173e15347fe93e49ca306d48b84a3f88da008a3a1cb8116b601cc5b745cf879247c42e7836106e61d0c16b9291004d1d0e3a190288b9f173c3728e50836b1a8c35a81b48f4720cc5ad432ba1b20caa2b1c37b05564b5a262c6d7147d0c2e262830a812b158c3d190970f52025211cc667039208e264fc38b296d22ee1e28c9e904b0f1480e88bb0e9e2092486c64928c920ae19e93048d8f20ac95845db8792176c2af925110421b8c73046c18d8e1b046b54303867a5542120c393054204bc39582c10e6e20bc181824103c5149e437932c805b053c486802c835f129c2938a14835b06b40d788bc992703646494f4d8d961f2a704c72f071a3822791c7851709396e06891ae9c5b163c9304e138c8e1bda6f3c6cd0f9517561ce85d49bc70284a364dd18d1a492a6decb5f0eea2d626dcc3c103e20d440b595149b07360c19a90069b072c8c19d8b6495af2b5c9964c87990e3602263c739098d354e1c98f5c9817302c59a4d1b81b20f6a68acb33066a2e1a664c1532a5932660e28f6f219632644e44cc582ae44925facbf508413306a438b16943b4cb459d4009a3460022039c3a7065e0a8450e807293f727ec5da4c3d88462f12618c2a705d9303e0a488cf1eea3dda605c085174d2fee1c0950a97f3417c5564bf5a18a2bfa5f5cc27164d2f8636786cb16c52f4e68e8a431a352cc65c6813716cd2bfe3188feb052d040e0058102802b00545a94afb9676078458e4af983322c52579c19916352bae08e800895d315dcae64ae58e5e0cf42254ae39192429256fc149197d26e65e89433170d1c7e0898f768e3745c438d87b48cab471c42e4097a45615943cc834f20c242541df86dd0dc21b647f194f1144626e438f85d906e64ee493386551cb6025c2a347a38ac60ac42e28ade82230d34a2d40958f4606d4088809495bf1b7426b4add882610546e54adb8f324d1c68f8633054e0f140e149498dc22522569c39d0ebe2b4a563c24b004529161a58a448ee7411c8b8862f0b4a0e641de94150d4a39843b990bf04924f4cae8916706391c6e82386d925fa45c41e587130e3634541be824f26aa2b1a56cc2a7078a1e6484a936906964b8c36c86dd0e3e151c32a49499eca25248064a9f87360f0c1a582a711f652bc17393d327a20b440b58a9e95af21dc4c1815a95ab105c4cb4ad3869223ea566c3cb14163dda565c39b265d28ae51581b683631b840d8909527b502b654480ad049e2b1e9b08f7693b34b1c375863313b12b1638d89b695870e540b785d9054e0d1ca5e94b08d6f1c842c0894c8d4b0e6c3a992ef0d6e1a948a042238446475a0e7c1c507364cbc12383c5054e4f4c0e881cf036a105c9a38f831eed2afe1bd837505d12a7e6a99120951720e49d749a586a207c46dc86072306269498b4a758ede0c6a529c1fd131d27f6a9f95408cab1fdc19283230cda19549dc4909868e099243cc8c928e51d161c383ab0b1624243a289fd11963c9479a88792b2d28d62b795cc945f1b2c7af49e583761a5c709485f9ef225ac79694a910be4b024e3cdd11231270661e85b09377144c28287ee935b563c1ec428b97da059c1dc828b1c59269e0e582388f8f0d343e349699406068a497c3ab28e524b6618881518150c6e0f8925f064605246c1831a921b209c42148a3a9862f4a435c6cf14e921761d681e12a3516a629a85a89027162c9418812908321ac93546a98ea63e4497783550d520444336879b0fe120265a4853116811ff625288c08f431b2c5ae4765962e14d4586474f8c664ee2378c761027a5252354c3990ea64bbc9fa8ca906aa0ddc9b546a196aa14d45af4661974e14bc5d94639a4f22d32302d02316c517ce4b48ba30a622e6a2dac3570ff9007e302801e862b0c54a004561a22a19e2170c1671f1d0b4617082d08a3f0e6c7b645018b1220521dcc3b9135906462da8190899b003c2664449889228d2247c2452305120e1e0874e807717cc01d4253871e094a23ec393249911461c188a288970e144f241a7874a069a01cc03910b90c361c7920e8617158c1ce82b101f6158440486a90222177c87342b1873a03ec405426587361b7a0edc3a728e503e65ae947f16c5031e1e580c70182043c2e04095873a1d7440440738706416a024cb49232a2cea00acb5f066e2d42007d55f002a0e5c1dd83e1048a01cc2d392e5001e4114a5e94f113ee099480f847d131e067c86785a300921bc47d084ad061a112a007d2e52abe00542d383bb048a01cc1cb800f20a21ba4359819f019a0314664826d0b46045c2e08997012a0ac41858abc812b0e5c1dd83e103b61f945fc400faabe00542d3800f012a197423e8501033d02562d3819f0b4e557c00a839707760f84007835f080624b47d382452a0241bc97280730b46025413e921301f2112e3b2851f28fa2faa007c39707760f841228a0306aa53bc837819f21fa0eec2d1800f0fca) (ReplayFast.packedGroup 6 0x101c9be90cd09c91abe2d3854f0be63a22056c62f079602b21dcc9d90d120ee234ec7af16951a6693e8b468cbb0f2c8239171258e18bc1248a888c6714ac5ca45b5925607141ab8233208e42f42da427b915e227419c8a4904f6262a2ddc0d9250e32e20d3c00d034e15c40ca873f173116a62c485a889932e148d18b7c89872a7c14dd19916f1093e0ca8b98834f00342b881a70e7e2af20d3c1a70b4e1ebc4c88e9d179e2d345cc800f099a3dfc8f4852b0ebe1bb45e585490d9e3a0a0d3c1a7157a07fe1da86d70ae2409a0d3c5710f5e03644c883d9122e246444e81a7169a2e645e886b3077a568c1a3835326962e2459a823b1315069e2b883d9123a250c48c8f3510ca245c49c889d132203643d78589034e1eec5a68bd117960e6c1c98a4525d2200c34986cf171202e49388283092a1bf40f08934834f26443d785a7169a2e645e88bcb179e133432e852b14d62cd20aecdeb24fd03e62918bb281d717b434c400d93fa00345a740258812101c2614015a5ca2ce2006d5c513fa03ac2b88385002a009407c818f0b622464491886511a605e478680d3016604b4006815d0d762d440e7826e82bb160c04a839d0b4a2d44481910b0e3e4df40ae9434801b0e741e5875f294e3dfc3518b51054e442c47d82ed049e0d24006801e831f14ac5ac40f9804a00541c287bb0942411c8b8862f01f24d248b492c70b621ed434489191e6a2d8470592eb034d03e682391710c5e16942b8857f0fea4b1c85f85b10d0e4a5448c886502f202cc24284c91d11009600a802516b1005607c82b901f20fa41e585a30f760f3c250904722e21a7414d876f16c2069c298872d002a257a07cc18f0b76412c07c853103fd16ee5b185710e8a2d820c7cb630ae2162c1d5874516c21abca538b570a6227520b1d19916a103e62b88c63140a319a075c9fd2b8a03e40c784a116be03ac2dd82b90b62248c469816315b62d845ae8501166d069e6318c650a0230ca0b1c92b034d03ae2d2875913ea299c68f8799069622ec4ab81630c6620942e686eb05de1a24075841693eb24ac00987f50b62248c46981a796a22d845ae81a70a022c7c61e8b368feb126c3fa8b58831f12842b8818f07b11fd62948b548ea704ac09d812721d116ee5ab852316b103e64fe914518e203e42b889dd18ea281463940f981f207fe2d8818f993e245a07cccc31e1a04b437685210b76422407c85831f9e1ad43518b5f1f221d4c4d780271e061fd40c790af06ae07fa2ddc9f529361a8207cc58901f22d842dd8b569987218c64fcf2501f131c689e8b5e8d3b032c1cd9171208e18bc7ca40958d3a025261ec35723fa04541ab8c9885371114235829a81d703ac7ad495782ba04aa1f4c3cb17da44141f487ab02ce3dac1a4895698570e9c4ea4a9d9d3a2f3a547c6cf19a1091e1238f5a949b15fc5264a21825a261a4fec3850ae227f2012c52b25fe245c792802516c528464c88b7693fb1624508430d847a0c323c9c79329cd23b665c88ed254927ee78d8b628d4b0f2c35249f58eb251324eac571153926369cd8fb0924314843ed412583e20f041a887992ace440c92f892129a20b5c07680f1024a199c0118093046d256e1d991da84af15dc43c889304ae43c2486c2a103c24cb40a9948e9203097c9de817891d30ea480d88c911963cb40c280db0305226e1d48ae890d3037402e89ec907f25f479289f487430e841be407180e2406496c47a39a6e3bc410a8e4882070034081471b8c5e009a185ccd5023d04fe005813e805b4b940164095812a0e74823830b0dba1c6a262c389047a1312221c373260100b6250802d177d0bee36586cf18e100b60168195107d0a8e1ba92d6805b2d14589883f10d20a8c1dd8cfd107e0a8c1dd88690f4626345c08bc1071e50cc17f8bb510c623a449f895b0d9600b43af94a728fa1a347098b9e805b2f043bb91bb01ba4c244c1887729520e3c5d585752b5605dc05e802d165a0ce4486402d9756052c5e0877713f20414104802d09362e7ca4586471202130422142a390d20a8c3d1952517022f145ad8583071e0bec6158bc085f71b3411e8599243e3d7c841898105f646fa434c7a3107e0a8c44d8bc507760e645b78b81071221a45e09537246a2eac0518b2d2a7e52ca44dc7a311362dbc5c0889f16b51e8e41f89f70f4526361518bc491370a8c44d47a3907e0a8c3d18bc524ae0e645b789fd1659226e4198c7085472c4c151883f1136412c5c08bab0b0630ac2f589fb1781226e151883f068e27a2151cb45054626345b78b911626160c2f587a3176a2e042e7889b178126365b781a1073252f4a9f8399297a5504596483f85462e423a4c55309ed1a567d185d289af1a544c686a30d6a1d2416b84d685472efc1518b448eb71d7ca3e474381e607c48c191030cee09347d646f9951e20fc64f44a98a5a334a151cc3d1ab612a41514695a5be26344ea875b0dca135a254cb1309520ae61ce82b8895303cc7bb814916de12a45c08a21063112a60798f770b9e2f045f68bb509362e7c2a6917f27c90a8e6ad838519860f3c4fc8b5b16260e9c89e8bc128e6232446588cf113a250c3a182b50d9e38e406880e501be2fb45c0939f05462eac7e994a685470e9ca3988c9113a08f414081e510ba233c4a188cb113221942ba90f102ee02f4098882710f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d2297c39d056a0034aaf858320963f3c40586a301f614bc2f5c49b0be514be1e380f326c6057c0b285cd0b4e05f428ec49b0a9e368c6bd80a51b46183c08282770236126c23c8aff1a7a048c772805510a24aba264c24b1eb50dde25694a0801b00341ca852f0b0e0004264835520e21a7474e89f7195215c41bb85eb195e16b428e85210a521d643fc866b0e3a2c322f5c9190bd647344dc47258b9217143dc469d8002002400684c920e215c482a869c8e3b2e9ca198b7a8d3b15c458a88db1635190e58a86431605132600689f709911856649917a8bd7473458c451d8e3a2c3a264c5eb094214bc435800d0a5e0024000851d0766132425c8615265a3cb448b882c8c2b274c5c28b870a5615bc30a44c989d24d2439285712ac624640a98f3509922e1a28ecb15162e15c458c852b2b7624644328f3525d21474059869d14d62c02435c4e9209627ca32ecbcd0cba2ae2416c587237a16bc3b8c56f17991c96657858709d24d242d6856f1761147628e8b148e472ec45d68a3516811c765be943317651c462b88bb909962ef49428b7e8dbf47344de452f80020024297860516211aa624d8f208d4306d40c146458d2e1f2a297c52f001218162b890548bd7000487242d3a9360b4ca3e45dd842625849c9949c8a5f003400480010bd617745018355072a32a41bb860509322c6c32285210a5e40ec3ac93950cda1fe2322c5710dae35ba2eeca031d3a2c641aa8b1b162a17744be8f3518420e5436f8b028bd7003400480010c8a12842f54645801200043228f3d1541191607f9045012a27845808aa101b236145844095872a02522f5cb150bd619142b88b1716062c6436783d9123224748c98943038a3df4580469d86a63262322c5eb162a190e2808b188bd7160c2f58b150c861d6ca5387650d1a1fd2321d5590ae21d8c58d46158726163495095630b5a3f2c0da460586f20dc48e184cc8a5f2c342978b0e8a3b2c0c7ac8b1886731a5c1c88de6854b19243bd83390fb106d602e8aeb02ed00265a7800d001200040da8b0520e22d8c1528b59286627dc5a842a58b1a0d541ca86a916c215bc6548377239a56820dace9d16c215bc5ae8b0520e218120c7d04515b1002600090e5094200220a7c15311bd00260008b5d160a00245b1814b8ae2408a004cb5f00121a847c5818f1fca1d6c5b040098ae20004582858d16be00341ca85ad123200245a882a7068e47345b092e5208a412c0a38ac3036900262b88001160a16342d689191e6a219448b8f2d138a0ebc996956325422d640a5814f0b42050c0048b60836b06d4659409586a6515a006d10d000300340008095032a2d4a04ac001169e0a941de8001012a32a428e8aa716c62d745af858b0ae249dc2d78b37122e133479285bb8d96247a28ecb5d16be2a9c2d285a702862d8452c932116ae2cdc00784cd031e161c8de88e52b9e2464346872110ca3ad430a909a859b0ee42b540958b76147400082a5169e169481786dd22e2169c04a8b610b1215bc5418b5f1ac20acc71f8b57001e2b2448c83470f6a1c64166451d8a3a16ee0ca82a48a3b00041528b4f23d22d842d391e90c8614742c38a830ade2d7c5b1818f0b761acc97f928512322d441a395a28c87003c15945bb954e49f459b42b3954e49e459b42a5800200345a940ad8ba25312000c001032a02b40068b66811715c42c385af123a250ca6e852b10ae245c49c88c701b21b3ca3385bb1efa1bf437d8493252602d405c800701161c942f3855b08ce211449b88dd0d361c8c3b882a50e21079e0f3828280571c741594001815a2aa443580ad001a190c26685a516ce257c5b8893516e615c42c385af123a250ca6e852b10ae245c49c89cb01b21b3c94985bb28ce1a7437e8f7d0056001c00080b50ab6119c322882d108a4b9446e8b750e461dc4152890e926b02b4006864310d613342d28b6712be0e5c49a495f8ae240bc35f80d907b2245c49c92a509322da249ad22b207e0fdc2d283cb12074d441248a7e90d702b455480ad0f0349e459c4615825a02cc5f242339d9e3bd471386151dc907761198d6503b9190e05686428d4b37ec73e84f31d31190e5088aa88b6b253c821934685731a347b0427b923232ba0d3c77b04f502b60d3800d015a0ae40ca8b950ae212845c983d90d9e24744a1836d8dfa191c184c49b17150ae60ca857113b604142c4913d171e0ae412886a5172e0e4c5158b9315b616d41ec86cf16f22c9448b8919123a23941d681e1113a22bc43289430d261a3c141828102ee05e437e80df01ca0db4019864313da0c243c089251f6d0ae60ca8b3d05722e5c43584a1172523ee45d8b8a8b6b2b6c2da48bb8c961bf23fac6cf137d0ee62b483b8839b0734ab646eba5d24afc0598dce82bb1bac0ae8b4a8dd7197452c8b4126422eb232ecbc726422d221dcc57f15221392166c57f059a354a056c1a722e2557c056800f208e18bc54183950cba2b241a387b50e32428c00789f307721484a0b8f208d3b036424943b98b4e3a24166c4990a9902b62d281431506411c8b880ad07724b1c34382cd088a1a7455c8abb14b22ac234ec69d104a29643d78b40815b0e545419171208e27dc36c80ad0fea45c482386d90bbe0e542d283cb0dd60f82412c7af16911fd654184990d5d1cfe62884928dd715fc22284ad0ec2) (ReplayFast.packedGroup 6 0x3a601b82b5001a0f1c27e80f301d204549b184d908b6113c273c37b06ea134226cc2b5001a13f407983c7006e03a408a93630b4e121e3fc845d8936151a08ac11508ba335482484d888bb03cc1e3816502be173426485c1186a07be1bd8375295d04563fc87f10a0e1c9466a848681d30ad400684fd01e600dc0ca8e9d0ae21eec1e382770b4e1c8407487dd0fce04540f7819326c616144c995791fb228f20f7c0e903de0ad40068277078e00dc3dd8e9d09fa0654079872101d21f743f3811508ba126cad7445d8236084208ac57102fa04540c985850a09045608a81ef80ee139a08ac10503de045422e40e9806e1d1c3ab82b5001a13f407983c70b4e03a49b185130a4226c43fb87b90c6e25848bc82128a270ad400684fd01e60f1c07481930b0a00dc39081951d3a15c4282c5050b5903a601b8e9d09fa03a47f487f70a421c840ca85b10a0b246479a8f47172e2f4468a801a81d30ad400684fd01e60f1c289850501d1144e15a90d50019141601b8757056a003427e80f3078e14143fb89af049a0a4a282c2b5001a0f1c27e80f3006e1d5c74e8521056a0034a3c837b0bba16c448c91cd166513f615a800d078e169c279cc550349113e14e844f040a002c61284d9a26e0baa268d5812729116e8c790b508b61fca243d0491d65117669e8efd1d5e24f472544539c2256ba20cc5a70a8e10645d28b8b167e15745d0444f8cb2463c316829c88570134176441b83b20bb220ccd1d0a5231f21fdcb8b00362e9a1cecb3b23322d3214dc29b17310c46291852917350b4e61a80fb06f652ba145c3c726c605940af851301f610142314065a0fe3c8c5e74037806e019427485a709323c840c6c54d1d1103ee5638c3481130e3c2b8817680cb00dc27482b5001a01942d389e701120692067cfd70a5e0a5a032c065006e13a4044c5a7093615341fd4065aabe0e5415a800d078e0f8403282452696513c240826a80cb033c1ca82b5001a0f1c044818901a206541f080370b4e0194095827d105a197448c891d0a56215c0c680b301f50636084828a81f713a4744854d027a3cac09e83c705ba0b2c0e98be50f1a1af2067c86b006d02261ca82b5001a0f1c0ca83e113ee00dc274808922e23ddc1588fe922624d9ca0f936119aa50340ec80cf1c224fcc5514089856a00341e3839507c20224122934b0d724db496b408981120ad400683c7032a27dc01b84e901f6064c2b2855f0ace01944168919123a21944a182d30166063414542d38cba15c42d3825b0d1a1a1428286bd080e180c272854d08ba04b49f980ef0dfe2ada145c8650ae20a2a0c6c91910ca245c792857124d64ba461f919918b10196274934900ca4bfa07dc58709d2507c9b08cd5019e4fcc81985710b5a245c7928abd23322aaa044c03709d2412c9a485a70a9227dc3d98395056a00341e3819507c2160c0a3880b0d460b7407d818d1dfa380c27984a309023b942158fd70c62113c044418d872a160c4058147006e13a4825818d08e21362158c37b054e2b32074ccd5296201861bd8a0a806f0ad400685a701d200dc97e806113ee0654167904b0e21018607482b5001a0e540ca85a305a615fca2d89e713ee0ac407a80f70312018409580a104fa04f41bb84091fa20b74028847309a10ac62bf85a3078e4d8c1588165014230d412584450b8204f42048fd105ba11cc02842d381d200dc0ca800f0a2e169c24c863a85174ba4ad58ad0806f03a40ca85a7006e26d41674025895a15fc51d846b0049057660f8c1d1eb2300a01bc037099a0ad400685a7051603d407b84a302ba018629d949b06ee0182145c03701d20e5415a800d0b4e0a2c25182b1895a0f1c9b1815f02ca168c29d82d328fa0ddc61b878d0e9a009c1888c06851713340aec5170b62019648c8f3502ba2aec32e91a31561018609d8022806f0ad400680e90b060e542d183c70b4e00dc03284a308561d6c40592430eba1d2c351847108f21204013856b0992183c20d84a50b8200a426685171d9e368c7728061090e10642c4911711c615b479f4065856a00341e3803726c603a42c1839509fa11c40a340378b4e0ad400684a30eb610ac07b80f501d20a2c2c182fd0b4613341ce851724861a8c23c848121620ac47678d7b1c06114c307841b006e3bd477280652599145e46b92791011114e31490050f62145a1cec5a7056a00342518583072a168c1e3845308ba202c9218471090251d413e83e105be0b7402840ef82ee0e3c58e40e9aabe1284aaf839d01d203bc2b88b8f17722eec3a28bbc8a5f0a4c7d18fa10c62296a28ec0f3078e09141cd88c501964db44c445058d0a525a077c2b5001a03cc1e3936317da05940af85cd0992170407783770a0907be6d18d7b1dfa392c83580a500be188444481ee8a0b126c35740ef8b9a141407744cb848a0e6c95440ef8a42169c08d849b0a9e15fc09e84091fa2014439082dd039619e46138c0d11ce398a074c2b5001a557c07480ef07f7126c7908e8881df0ad4006955f0b4e443c074c0f31eee45c421490470dc60f1c13b85070a1a177c0b2815f0bca30dc2e684c90b8200a420585eb22e23ddc283810502fa03bc6d18d7b1d9e018405280e9109e23641fd811b02450e76297839d056a0034aaf80f302fa169c2c1904b1f9e202c26586a301f6046428e45b580f2)) (q (ReplayFast.packedGroup 6 0x2e3a126c529171d08ce389919683e725ac4ba8f2d1e22060c0dacf2d030a06b40da40518a5601420f7c2a7260d074e1c988651e6a504c0bb41cb87520e4c2c685ad24da558c48c805d10ca17840bc80a513d901461d781531222154cab140378b1a41da00fc051006e0ad4006801f0b4e072a0e6cb170ef62c22078c3c9278a0e6c4db839b048a032c05884cb04e2427c078802283970e6c12283bb290a067c0658f32831b2c442948b0c82bb2c3c2918b1081df12647904037806e169c00f80ed8942067a067c3b7039500de00f85a703420ad4006870d006d030e2118b8880a3007c8864037803e0ad400685a701da15fc0d089e7018619e401b85211e4255941bb84ad05c60c3c89c8c10806f169c061818d0246046c07684ad056a00342d3801f0342279c061867907760e541f0857f006e41cc2d086e310423e643b08407186e139428182db00a100de0918113056a003406180ed0b4e007c0d089e713420eec1ca83e10afe3a2425686792096007c15a800d0b62245c48c88651e6a07344aa815d001600dc18781d90c16182416d8fd0806f3c9400f82b5001a033c077803682bb255433c82b5001a30d410285c501de0c3c89693932add03be33c904b141205740778c27025a134c8969560839b16c448b8f25052e0b7435f95a71412033c91d892d039903b635780c38936048a058c24b01da11b406180b081e303c42b141cd985e304c61641cb875e2e22091c5a7003e067a067cbd711462f52048d4772bc62e2201bcff31669007e15a800d006e007c38685a70395007e00f82b5001a00dc2d384a10e810146613830f164d010ea608918803f00dc048801f14a20ad40068037008601441fd80f3003e3ddc048834b0eb236fc3a9942d078e0d5ca3c9047051a1b8c2da849b019e06cc16e840702462c9a067c04300a20ad400680f3003e3ddc01b83fb0b6a02446df849b078e0d2c1ab87590ea650b4a3c828b208e0a348cd82d7080e138c16d860d0d1a033c07dcd1d17a6290c4d1894a819f38442c488e5183d007e01b809106ae0ad4006804300a203cc1e3849b003e08cc3f6862d201219d40c98565186d007e15a800d006e010c028809106960f1c1fd80f309361d640e68357003e1d4c3f780fb216a1c9433b81d900da0c3c5938b2b0a523a2200fc0510236014408c8091006e1f9415a800d008601441a583c707f603cc067849b0eb207341ab81d3003e0c3c3528b2a803f0b2c00f41d3856a00341e38043006e1d641a581cd06ae0184a3c801f2ac20c3c6c984d517d5007e16d801f223d07362bf8409027a33549bd84e481230ad40068037008601441fd819501e61d641e381ef209610140488f770562074c823939105ae07347d78e291b25074e15a800d28f20dd4273948d05a60ba4a168077025a084c5048589188204ee93a817681230f1c3ac80f303de10141fd82df01220dec15480610526064c0f98567004617340584091878e1d6407981ef080a0fec048813b26460bac174837505260a6480b81d2812303cc0488e29065102461e3878d05d20b9c168824b00460244126440581e60a9c4ab92110653113c01142df85be174c1bd837506510b7e22d81d283df15fc204813d0de207bc16f84e5095e4b5a1fdc53d06ee1362194d39509a21c949c642df881204f48af949e8517412c021424da70a024c37341d3a16a1fc2074cab724f22d1a049c1f50cb608da021c0510942010c8b882b5001a01440798f77078e00dc9c8904705ae505489e8cd520923ebc74e85710a3a065401f8757129e0ac4a3c837529620bb4196912d09360ca420c4051806e0ad400683c70b4e32a40d24043806e3a7415a800d00863d5c4ee85a7078e024c0ca85a700a211747444093869613ca028c5a7132655e4074868b1779010e04980370086014415a800d0b4e0d540d2835703a508ce07983c70cee0a4c313824d0dcd074e079849b231e174c14b837b06ea18b480b8205184a0bb2021c051056a00342d3803701260d540d2851d06ae0b7c3f780430e4a42d407985d3052e0dec1ba90c10016309420d40438fde03cc1ab87bb078e0ad47c8936309b226ec3cd94791fd20dec1ba8a5b0086074c205828b05ba114c11942df80a2169c01b809306aa069416f845c861f3a3c1878d0e85bf148415a800d0a3a03cc01b835706aa0cb41e3936309b226ec2a0947906f60dd402182df225a10aa16fcc2707f5010e021956885bb343ca2c8e8e80a30ad400685a7006e024c1aa81a50a3a0cb474e87210fd60b7c16e80511d12169c4c9957901d2326c22540518b4e06940798571078e4d8c0b2815f09b2173408d8051080a3a24ad989950cc1072e28e81a481d3169c4c980f90a460eac3914093856a003407489e7006e169c2b881a5012619bc32d81cb0a8e121c3f987b90a0a089c9cc86948a0b3e8c33b44878b4e00dc33785470cce196c15a800d13ce1d1c52d85d30d7e121c74441cb806e199c32d866f056a003474e857113ce3e4426c8a5b0396174c35f84870b623a2448c87e710ca0bac0968f0d09fb426c5cb4487ab665634330409381d20ad400685a713ce069401b809309b2121c3a384fd03ea1ee422e87f689fb046c11b44d981e60f1c9b1816502be1704227c5cd0991024e04989a6822b0a5c149862714b503a615a800d0b4e03a428e94850349) (q (ReplayFast.packedGroup 6 0x8f41c581bb04ba225c44e885d16fd0b1616295b6856f0a841988fba835f2f1c0d78bac855f065415a84e9056e0d3c84a922b0f3253c47f186e30aca157c1b985d9023e0abc16194e506961392157c4e90b4e2eb429189b30e420abc3f887f31e06151a15bcb1517060ebc0a9932d10e63f1424d82b717410c9629189b283f30c94193837303f20d82263c3b31219123625384c688d3253c8b842b78a52161c20887492ac509a62ad848c81bf037c00f85b501be000400f82b716ea0e4c2b884a116e2272c07983c70b0e13a42d3850107b228149658b39122e24645bb868d0d1e1a4c462824511fa219479a8f7705264ba484d93fb029200cc390826916d604c471686510e5211a456e426990ca426c0968f9b06e64b7c0658269293e101c2008a992052153215bc0df003e0adc2dac19516cd0ade06f8001003e15c42508b7101e613a42d3838507b2281448c892316ee21944698f770b9e05dc0bc85b516e604b405980d316ca126c2028b690a8e4f9206fc36d0796169415b856f094213a42f580df01e606547bb8b930b6a11741f3850107b22e345ca8b3d123209141348c6f23260a4c3f08dbf0a8a08945c584771a21037e2f582b701be11740ca8b8c81bf17d42f582b7071a15bc2c3810507b24b2c48c891d0d1a219479a88eb12864ba484d8801016600cc096812f0e42527c1fa8401032a276c5a98b8b0d9e14a420888bb0be6037c22045f38a5223b21b6c4a106da17ac30185f3032a0adc22e838d0ade0ad4250858717322e34365850107b215fc9658eb1167a24643468b790196219479a874304de426c40094bf025a1c8437584e48c070adc2b787fb032a0ca41ec45f58bd612842f9c195172517ae15b85b18ade317c1ec436d856e1fec1f385b1032a2e52154c4e905510ade15b82df06da15c41ec892311a612dc2a4cdb113fa2e1c5b081250a910db615b82df06da12de0ca8b9686db0adc16f82db17990b7e2d284a109d2160c16f85cf00264d4482385d7252a12dc093871e85bf13a435482fd094213a42d385eb17262e542b892ff05a2246448e8b8d10ca250c6f495b7016604b41b68b53080a2de416f8308880b03cc7bb80b108090db625082fd17261b3c5ca84a106da2e4a2f5c4e90b4e15c497f8919124621944698de92b6e53346d880b3025a17cc2f580f31eee02c45d78b85080b394420b8409221e10122f9c9fd16be0b6e19e82da8bd70cf41b245cb81960b9e35d839f1f090ade0ca84a105ce0adc5cb8bc917a215062b88a04856f0adc5cc85410a52126c5d345418942161c97f892311a636c45c48c2b0b962d8c3a18b34856f0adc294852306120eac2508571140a2eb45d0875106df288499142b789420adc5c9857125fe1d8c48b8919123a2d4c792886512860a6cadb94cd0e8604b45c686cb164a1d4499188fa856f0eac1c084a10a8215c497f801b204a246446386bf10ca174cadb823b056e0dba2a0c3ab0ae24bfc8128917280a1e82173c5eb05ce2e645e7852b067a563c97f42e789d24b942a082e708a618ca2f5c5b1172d0b9e25084e925ca15042298b93172a15c417345dd963201445e645cd882239f2071c381179a2c6407380e286070c0c1f38b1715e220b2181cbcd16320ea418145bd970a0f9c5c345b18ac60eac7438bcd090e20b22a0c5411679159e1f38bc68ac72f441f38bce8abb2c7c16886d30d6e2d5a2abd415170515262e58b328a832d0c5a68e87169113c65ac8b6107ce2d7a194c9171e4a0ca48db8b9909e22f42194c92311a624641c58b5316c60ca45b0453b96b22d4c5b18e8716bd0aa65b18b5f1b7a0aa20e5c00d00022c1a0dac91910ca3c3448b8f2d1e163cd41d483850b1a15c42438f47039612fc0da41cb8ae2072a134c57f0162032c4328f351f36464c6a9826909621bac4e18e29202913c61d384868957552c37185e2890f0e2c48c8f43124503961d480e486070e2c2b8848681cb0cf44f540e38b1a0ea418140df81be039436340dd8912038c06e88c1106a13c438784aa880752ac7a7924685a717d416941d38aee074a140c3a705010b8e1ac840283ab0b8c0ea418fa1c2063a298c5c91b7104a62f9948a801b0ad4006402b825200aa123c0c5048d0c161d6830484f30e1413c452f8ae63fda28ece090a09144e2d7891909e7219479a84f28a0b46cc42f4503a4f22bf2279c6eb1aa50c86190891885bf14d42c3896305bd139e84886ab245a1db48c344d586ea4672269c38b0ada04dc02144d19ada3a02021c58d008616b2265c1bb1c1d12be19f81bb244112a62de8a28890f161c2958a9488bb34ac6574257874a095a22dc7fd1aa5114e2b886da889f0a8419991ee84c711f448c40bd8c8e01762b8858d0b5a24644328089025e56ac05b80bd123620e448e8943075e237c1998f9d00ba0be43ec8d5510621cc439387790d8223dc34886f682a3038c0a8826288573cb47928cb12951095e1c282a104ad106e19f86fd27ce1f6220cc0b31bd1102e1619046880b4f7c7ee43fb8afe138427184b10812265a1a5c40705ad0ca66378cb6855314ac15442e78eea0aa216fc3330ef612a216dc57113590b4e82393510d06317212bc32f04ad0b46a668865123214c42ab8a148597466478b8db085634f5c4b542a98d96204a146c2a105190a668b48928851b0ccc37c428b8c66) (ReplayFast.packedGroup 6 0x81c1c6845d10061a5c59d8b4118de2904092834f2a86386211bc00f002206cc15742078366003c008805d140605e40ca86430ae216242d789171e5a4cb400f8b4b170e183c0928bb1166603a6aa1954080bb01740d98089803e2ce45ba850116e1017600781950366190c2b8858d0b5e246479a805d046e491c5e3405d8366003c00881950c8616342b885af123620e448e89431232219448b8f2d01d216841df83fd16962f245078bcd011204b4a4d8ba50a6a191c20d805d16662e1c1a687ab063503a60d980e902f32d0c5dd8501176d03a6008800f032a16240d980e906e60dd4321857102f216bc11b8919123a246c5a585dd141e2f345c38865128620e404495ab0a5604cc09780b702a220d40888b33069a460c103930682231b4c32486c10df903a62c4801f001e00440ca81b30ae205e4307823717622d2c2ee8bcd0b7a14ac0888b332a863ecc8a584ca801f004414c800f21ca0acc074870d05990ace2ed82cc81d300440748299001e0b3c2c383970ae216bc1598918859b0e5c4db8245197a45c42aa8a6c85673e6c5ba4299a1ca0bf407481b30532007c5ba8b3926422dc2074d0e50b4a050c074425b855a2b520dbc50318ad03a687285a500220acc81f90470b1215c416b85af123221940748397048a106484f40e980220acc50190e50b1206cc2b885af12323cd443290470b4a40fc16b82cf282a06dc15a85a701d20c2c1c9845d1002200c40a8b410e421a3420392e90166096a159c2b3099a4394007858700220e5c16687710b5e24647cd8bcc859b00441228cbd072e26dc2d282b5077e169c1f391bd123221942b883fd2b6e37a42bf812d0166427c0a7871700560b32159c1b70ae2099c6e192791691099e93c8b4a836f43942d2814321ca169415a8011077e0a641cb8245036e18fc1fb8a6d15461f8c18e826726ea0b720dbc1b7053306cc5528abb0a022ada11bc56f102a16bc4e38b4882f3159c5e440e9836603a20a7c245072e41f47de40118366053c0088001001200349728b3905662c1a008c2b5029e0e640d983bf02f20044a0a81950ee60a62008c14f02f254dc501857107320efc91a92e50022160c0a38795129a1a3490a87210d7e0d2c1928b0f20aa2d5a0bcc14f05fa053c0a185a125ca15c40d98179046e2d0c588883316b108de0d98571029e05e41cc81470d1a08dc5828b170a561fd211bc14f25ca15c41cc905507b22d7c48d852b00a220e42ae94bd0c7505e65ae90551629053e0a78195046e003c0a78001056a16941cb825103660efc2a2840b02f250541fb903f0b4a240a0bcc571059e161c00085a7071613c42d7891910ca3cd4adb8179299a04b40598557245223944008c01175d155e507808b1799102e0a78001056a169411b8397077e2a9c55d8393036e505431f83f7208e2aac551876f0d7e102a0dbc00f036e0b3a2a2c237001e0b3c0a780010b4a0e5c0d983bf17920e4c1f38bc7282a18fc1fb90470d7e15120a7c5710aae16d458282370bd6280c8308b59029e2d422f5c0091b862d7a2dac557001a08dc1df85b50c7e4184a10873b16024d6c58445b58ae216d439d8b068b6b370c39d8b168aaf15c45b09055163108de11b81b30b6a155c5ae8b37264206545534557846e065411b80010b6a155c1c981b30bd6543c5a08aa50b4e162471f80d90d9e3a6c48b83db0d1a24e439f45eb846e00042da85010aaf0e4c0d98b470aae065455b4557847a06cc9df927f0e5e218c5e390f50aad16d611b800116962d842da8195157516d611e83891dba49dc93f80d10b0e218c7bb8bbb21ea059c5c343fd979a0b445d84237836615c411b42b390662dc211bc6430b1a41545ae8b61102a2cda0dbcabb07ce2ae20d9c5a70bd606cc25089e9033e45c40db87df13ad06ce1fe81950bd60ff40db865f25fa0004a0a90470d7e45c43b78a03059e06cc1598ac90d5a0cb46df87df0c1a0e5c2b882370bea2a9a159c0010566180c5558aa30b6a2a922f5d1e907fa06541fe92fd0002411c35f85f3059e133482285eb0caa2d7a2f5c571000219646e185ea8cb30b4455d8ab11fca20dc55745f38ae213a42788659157203642f98499174519662b883e7157603642f98499174919564128ab887fb1284872412382462aa2090d061072e0eec12286e90d6615fc066847b25ea0df4015812109c905b629e83590cda1fe43fb897b0eaa0ff40b64651a4d653346254547847a43d22a2c76f056a2d745978b83081707842a388b5112a228411d828301a20c7212dc25b09461514af0430b96963b7493e80d10a4255e47bb840b080e0c2c2714299a08e45c42d293510d120c74a1d82988bd72e1c5b085eb169518ee5a88833167518de084917d030118ce37182c31c0a1fca314c23d1081183e2c391c08bd70e2c93f823d21ea218a11bc571046e2d445b082a1236a17ac5ab460d840609ba2f5c38b056a06e4a5f95d7058908de2b88397046e17ac06c85f309322c9a2f5c3ad05420e2c2f58546846f15c406c85f309322dea0d9d2fd282a24ac0db865f208e1b648b8862f06b23f9c11b8d6514ee06ca301c7af16762c7457d80d92a52151a2fac38b15462aac15083ad150a17ae4588865105e47ec6f445b58caa151a2afc0d91b0906ce3fb87f90c1206ca2adc0d91e75151e1988a8486972d64a9d8b2b1686)))) (q (q (ReplayFast.packedGroup 6 0x445b181ff099a08da000c1b50002022c5a98381001227ea008c08b036a000400484e90b0e037c008820716c62a9c2b892790b5e2cdc8f4891709e23c948308162840f06d406f85870116000400485a7049e2a9c5ae8571071609ec15485af25ca24645b088651e6a200410395b6802306d406f84e9011600040048299055e0044553853b0ae20f6411b86b106510a66045829916ad0abe0da808b000200445ae952b16a500460458010853306d4000808b16a60e040048b63075615b42c58e0c84f749dc59b424f811606d400080e516ad08de59b8e4316a507fe0458aa683b7223c0f641cda99a2ec2071c0e3178d022e0ff808a839704dc4c3408b8012072c0ed8abd011605062668638811700240e581db157a161c04592771699022e004808b0396076c55e81cd036a2e641de823709321acc8308953174e2e2459a81411bc508de2c380090116072c0ed81cd036a0004a878bb3071a15bc2d385af1232219479a909b1002081e09687212646128a0edc009049e06d20e6c009036a0004a878bb30ade1fec15a856303662f3c5de89751fca231c2d48ba6839706d4000808b0ade0e9c24383d8811706d4000800917a215c40e6808b17320e9c9728b4d1e26076c55e88d1130e0db4463812d177a526c0bf8ba70b522f3a045c009036a022c5a692790395022e0da819504a200245e891e917960734a9b8bcf142e2af404584cc839b00245e881b500022ecca668865119607345cc81db25ca2d320e6c58300124b949218b4d0d1a0c340e5c1951579039607294cc836b06d458281ff011206d68728605039606d42b7902309422d720dac1cb0c0a169c5b08571204606d45ae41cb8c0a00420dad1e9034106ce0048bd116ee491c5e741258012158a044c009163501de432838b2b6e17846aa405180122af2008cb6300130144004801125fa0002004c01f0011003e1cd81c526163d9c988400d848a0f2407982931eee0c7c8b84009801e0044044812500120044007800d079206cc0798f7716ea0e1c12280f3052601dc06f8b6d0b1213640b392cb199a30d20d9c12504a20414008800f0ae200345ba8b07036a0f62007c1250012003444085cf0022003c2d38b0701e615c42c485af1232248c43288d31e1a3b1c1b2812d016605a45f6840513e50036007801116cd002600881cb001a004400481b306ce2dc20d9c011001e00345b34179848e3ddc06584170812527c025826e802306cc2d881cd0366004409285cf02f10736028812501be06cc008913d13fa2d620d9c00f0b4e069400780510022037c89e8b8e835f1e1c0aa8dca82f300442b892b30a91050e44d88e88163246420084f2802302c400882b5001e04945ca8571028626b44408169162e0b7c0d941438ae253344328a5e81cb219413d40b185b602c40928051002212842c084b90b4a0ad400782df17262e3c0d785890ae211140b485af08da246448d802510ca20e4adb812d251a3f447428b8b0e4214849f440b1801e0b6c05840e385a22eb2058c2d1171901ce93e8b3c802302c42b7812500e6038c0088bb92a1e2ebc2c485af15e2121c58b83a504022e12008c125016201cc071801101960e342b7872f248e2a1c201833d1aae25c41d1836911560b1c0dc826f0d721a9c2f18b11144e2dfa071c0df060501ce0078072816300440718b610286039405882450792037c46280f317761b8c7bb8bed0b8251e42f186b929f903965e6800f172e039458c414380222f340078b97067a1334295959081c700445e6800f172e0e9ca5588cb11a2219446380e302f2037c5dd857107fa050cadb4179979a0e9ca5588d1118e46f426640e3801e038c5cb4011801e0144008950f024a037c0398a19169206cc12b8b8480230044007805122e21dbc2b8838b172e2f345a5833d22362aec06f80f317763ddc5f68149170e235494b850e80e7543c5ca8b8d07ce20dc5c78fe517150046028800f0716049406f8179039a00445ca8b5f169201cc5c24011a48e25ac50c801116790736a87800f035e06cc57283a709e208045ab41b3975e08045dc41af971a08045c7417980a2049406f8571001e2e5c5e68b4b07fa2d845dd83a703b623444c388c7028716a4096949b17490496007955e80a3003c886401196a6151c5bc400f8022003c0ca8051072e032c12280f125ca09c4346805d024a2c1c5ba858d11c90176065805d048a03c41df863f21be002c0898c34824b003c008805125ca06540658245072e09c4346805d024a0efc84f86a70716178c2c492cb177504962c385bd11ca177202ec3bf029e1b945294051801e00440ca81b300ba0e640a185cf028e16843468125003e2c1c5b88b7316da014429592ff16ca2474a5e89430dfe2c82092c05d001e0e640a386a3028616842c280110b9e27a400f81950ae204945dc8b1105a20f645d4891709ae11847968b7f06be1b940fa83af0e7904962b8805d024a003c2c1894d0e42050c2d0801113d20cb42e7819507b2245c48d8f2d107206bc0bc89f2835f0bc499681cd162e14ac3ea4179801e160c4a687210286168400889e9065a173c26b849b170a3c849f48b7a824b003c0a185a10022173c0ca81b3162a2f1c5db81af00a2135c5c1405d8366022402e81b3001e00445018179046e15c40ca86430b12007c2d7891712323cb44328f35265a) (ReplayFast.packedGroup 6 0x2eda021c03700360eac000955f0022169c250804300e6072c5d4404389d2148c06f8bad0296057201bd55f003612842b88001172600dc5c7915920462c2a01bc0110a520c2200dc0112abe00dc00d857100122e645c48bbd1b62232c43295b7299a04b45d9949b02fe567201bc001003600245cc8bbd22b2220458d401b801214ac06f852901f22e645e78b1b174e1d441d4836e802300040088037008602dc2c58571071616b448b80bd003603741d882a1204a22f435f823b0ba608d200dc58b0ae216b448c8865299a3cd400481fb024a3ed4637836d00362e345c78a4d172902f62b880b70b1616b448c88652b6e04b4a66891d1286245c792838b008600dc0088001017a47a406e83b10542409445e86bf0476174c5879537022103760ca8b08817b15c405b858b0b5a246443295b7025a533449188d3122e3c9401b8011017a4a148cc8db1172a2e340bf8b8e817b00042e5858b0ae216b449188d316f224bc59d40b7802200dc021838b0ae200245c48b1b032a16245cc8f2707d5010e05b858d0ae20e2c26980430b5a04cc09780dd122d02de2c680370022002405e857109a616b448c8bd117663cd405b857f036611f45de40bd8b1a000400485cb0ae20e2c26980430b5a04b448b89231712285c5a68bb31e5a234c9968db1177a2e640bf949b23d22f3c5d380bd179500de00880370b1615c41c585ad122e246443295b7299a04cc09780dd01ca05440ca823580022c644cc868d0112128432141518002162c2b8838b122e246443294cd2b6e04cc09780dd001204941b69159171e29845dd41259616298458c40e58002004401b858b0ae20e2c2d6891712322194a6695b7026604bc06e892311a6172c072953b00020024092836d22b22e3c4978b42824b2c2c4978b0281cb004401b858b0ae20e2c2d6891712322194a6695b7026604bc06e812d123a250c79280e523d20654088cb0f162e2c542dd8b1129362c34365943681cb000400880370b1615c41c585ad122e246443294cd2b6e04cc09780dd1246234c00480e506da45645c78eb7003503966608b0a81bb3c9479683b7258252a491d9309035a0372044c0cb1f7901ce8ac81a0806f004403980890afe15c4000800917a202dc5de8fe522b22e9c01b88370b5a098c5e740b78ae2000400484a125fe037c5e589191636219479a8af11bd24afc7ac8b9901661a347de8b4c811302240084073816e00440448001071615c41e08009177a456458d8037008616b409689171236248c0bf949b1e5a20e44698bcf174e3efc5cc839923d22f2c32380730fb61b4c3e8832d14ea2cd2039c12d0b061c840398fd0816f004404480010b960e2c2b883c1001213a42c384a125fe2f2c50b8b4d01be245c48c891d1236248c58d8f2d10ca250c41c88d3008637a43e280b7173254dc5e781511aaa044459a834d03e20c6c4b78113052d0226000827b00122ecc5de84d322b22c6a039c479101d00460728011011204942c585710b5a245c48c8f2510ca3cd40398235059a3ed415482cf0afe11f41638ab8855300248cc839d24fe2aaa11ac58b0ae216b448b8f2515762e1c93e9199099a2d2a039c58b0ae216b448c892311a6245c7928009056607ec637801b00e60a6c26641fb972e2e1c197801a824b0394008955f0ae2012409282cd05520b3c256853d0afe354c11a408980220394aaf857107160abc1a780890b1616b448c81fb059a26643468f351e8e1c8443285711bd256dc09680b3293e42446ac41fb8ae2162c2d6891910ca37a4059834f00020f042d38abb24fa2d2c0fd8245029e1ae42e8879d03fa4b5c867832681130394008955f055e15c402482cd05520b3c256853d0afe4a746a9905901110b3600084cd072e29a497f42af871615c400082af024a162c4cc85ad0d1a24644328f351bd23ed40598ab91f7a0b1e93e8b48824b04942668009157a2f3ca638b4c855f15c400083c10092162c2d6891712323c944328de915762f3405980bb169613340a7891f03fa28e2024c00917a1004607282af0b160044aaf95370ae216b448b89191e4a21946f480b30e0e49f402480010d763ef2159caad1b622aaa008c2af01ca557c2b8801123d2162c93e85710b5a245c49c8f252a6e16042d382ad0d320b1c5a184ad0566067a163c5bb169100468f495371572162c2d689171272160455b90231542004455984ad0567168c5f6856b01a211943658492855f0394159955f2a6e0abc00484cd25fe01945c48bcf12363dfc1998a8a8567557c15682af8ae2002455e89c116990ab600085a705310aa60048587157a49f45a642998d7607ee062819e81cb03942b880010532162c2d6891912462194469838b1bd256dca6680b3039a3f6c4cc8c6f26521a341f88b411f7a2cc2062c3c1048a0e5c7de837d019a0314156827d03f6008a14cc0e504f60a64436897700123c745e840e58552162c07284cd0ae216b448c88652b6e53347ed927d16810396154858b01ca2ac493e92e516810aa66f5827b053313342b880090ca22af213dc00901ca2eca127c0d715cd08dea4d942928f9081e0808b1883ff28145b841b582022c0a0b1cb0b28662de2045c3b70a5210ac24d8879167d00463ba8ab71ed246f2000c08b002206d4000800916c6162c0ca81ff099a09ea000c08b00022d74250808b0012)) (q (ReplayFast.packedGroup 6 0xa640ca81412136218c432886d1e4a232c4bb84a103f600b40a0814b1eb2406c95f828b04f61a34065913b039636c4a3f815d001a0542168c459008a103201cc4bf0071000600093a8859b000463542cb80020bea016c00100590b1e000881a858b000460c42b780024d3a159c0012a490abe000939e855b00049d542a980024de214cc00116250a2e0008b4484f700045ad4267800214da131c00118f109560008c9c84a70004650424d80022eaa11ac00118c1080e0008bfe83ff00045fe41fb80022e420f6c0011959079e0008c38839700045b741b7800231fa0d9c001191906360008c8e82ff00046484169800227e20b1c001176905760008b8082a300045e2414b80022efa0a0c001178504ee0008bc0826700045cf412580022b3a091c00118a5045e0008b2c8223000455a410d800231b207cc001199503be0008cce81cb0e3c6db40e3876e16643cb897d10e24c240c1876f15bd038607a841681bf105c7bd40dd8d5a53da064d2950dcd02fe3d39020817b01eca6c93fa816302c405bc3c922dd02c671d9252814b0dc4897408fa5fa0a3a045c6b31b0101ce2bb838720ae43c422588931192232c39587370d1e22740d68865213604bc09982bb117a029c05f8849104e20a449280e10d92079a033c86903050196a21845480a3477c4c288d3260901261c084a880830004086403781ae113a010c4810405007e1d585908037000412a4015871a0a849f893368023163c36780d91c721bec1418f7d0dfa1b0c24a94dd0bce1a6c033893b03d9000600f8000801309141cd940d1b9209aa000c01509420054000819500110006008800116e2052c5834009800200242b881ff16cd005600d801500021e0200ac011002a557c266808b0599006e0008122802b00442c5800116ea048c93b8014801300245bb401180122ddc000c00109420082000c01b0ae200840088521006e15fc24d8001095a0192000c0010b1201040248529176e2054472868b16861a34044824c809301045d08b9d01be052c0c64041801256c201bc01b2a1e00845d680091766162c2b880010a0228144728b41006e2e3200dc021003612842b88bc900122f448118a05096e2c6201bc68d0111008600d8011004201240288073006e0b3c020857f08fa284a020c037099a543c0524037aa1e162c29085290082023c052803724f22cfa052d2791681023e294858b0a42023c01b8e3f0716000448c892318de3e6c4698cb7072e2e2a047c49906210106294858b0a42022c0208037167e4c845d0408b8a5215c42c585210002023c01b899d01162e2a01bc57f0ae200da047c4e90ae2162c00085a7133a264c045c61b0b5d01ce008801b00420124028950f0b1601cc1678571156215fc23e95a080e715c429084e92b0601cc558405195760144266826680a32aec2b8858b24ee26745a58b970b5e0e5c48b8f25233253c45c3404980360044004804900a205042b885210012161c29480f9174e01ce2bf80378802144a010c01b002214842b88021006e133416785170afe12b40db80659aa6284a01bc5710a4213a49a48f21179a15fc058882c80430b442958535099a0b3c01080371fca1cbcaba93bf167d00de1338aba80430ff45588b41145a4efa00dc00100360eec1cc80370b96160c0109537246a54ec1f0880b2a7e0cb4390808b2a822ca4021d5391645008601b801b23d215c401081950022010c1c5806509361d948118ba10a6a2f1a032c57100125674a4d832107b1008601b8011003647a40108009177a44442b8819520462c42010c4e90a56037c010911102962c5a021c57100122fa40ca95592046038a01bc01b006e00041cc94ef002254dc02184cd2a7e54ec2c1814710161a3439080650b1601cc93b808b96762c7415b8b4080e7028c5528aa31fb653a2032c38b0ae200245a68abd166a02ec48040438b0e4b94020c523168249dc5584037803600041dd8011008215c401b8043099a145c2c584cd011612b42c185710a42000487285a30ad611ac23685af12322194adb812d1d0a1384204808f0b8209f408b8a7d0c6a473a021c0090a5601948d58b84806f0e2c0048be92b3a008426680368083006c1cc80110a4201042c58043099a160c045851714ba01ca045cab324ee5532039c4ad21ca059c2d1856b215a11ac3d68e06808701042c5801b002200042d384e90a5640cc93b82991691010600d801100122fa4ace82ad0716008401bc5890ae200dc05e949a806f0024559927718990086004852b179d006e0088001003600dcaaf85cb0082008425080430ae202dc039817f025a394c1978541170501ce2b883ab070215045a38b83175a0a846d8832f026e094c16240438002172c29182cb16fa1d440454021803601041c0803702d232dc46888c70b160082020d55f006e006c2c580110ae20e2c02084a1008601cc06e8b8e80e715c4598817710c63c9402acb7929862e4a021c0df02c501062c1954f051612b425c835d02d20414290800104ee169c0d0817d01e6365c26c8029019210240208d751d463464052843b00aa21341fc40378036162c00880010ae20e2caaf85cb006e010c03984a10ea2022c05b80dd82fe02f6096813a81170eac27480df01160dbc0c64073806e006caaf80010b9600442d380bd00e603ba05ec54108a62d1a05bcb430846) (q (ReplayFast.packedGroup 6 0x1a2494a802b024a0f5c46488cb1272278c5578b69174a0cbc19180d90b1e125420984150aee112c05a80770131049613b93510d0e1a2434191710f2a0f2c0e18f612aee50c43ac92ed26960faa015c49f079e067487083cb227a12745bd83ad005604941d0cba115d22e92015c02b07410b4e2be80630b7e108413b849f093a067489e904705a64d441f380470c46028c34186871b5e512482744218b9e2d52183c39b0796411c8b8862f04922a22181c89b167d083e311909b1909027e10781bf04b221fc4568a7a80ff3d1404f846b00fd098e3678f7c82ff05740d28111060605fc0a8425388ca48020bfc3b1022205fc129816329c21082129c33311f20a843bb83b1077a168c1268595102e25f44bf8f3511663de4183837302921114365936308ca396a0bfc2990222006c159817f04a6098c9a988711e6a3de4080837282ff10ac0889441003605fc1598597030a21c479a8f79084110ae06b811088430dcc379804085fb0bf428243a38e4204b41d1441b8aee0e141eb941111961c844328cbb1be910662bb8644877315dc19cc33901b50dee03a904286e7052c19fc31702820cae8f493fc836f0e2c1c281b6864736c46078318862f0504172c02d02210b5e09683b885971fc428387f8858b0deca4140f987820d3407c837307c103e607c90cf069a4c1a15dc04102210a0e117867883ff3fe47fd41b3833603e20c8c649067e1f4a07cc4a103220a0c0ca80c7036603e414381fe836706440a882bb12fa06cc3b78f8c85770a0c1cb8f9b018d0a0e0ca81b30322031c3b7829905ae052a0c8c2e5018e06cc4fb8799032229b425082bb022d064614186e1205e06444a4428383660c5c16582e513ee0c5c0168117058a44ac60890db0bf20a0a0f3c283022d06360c681e685cb0d341dd83e106ea044c8c142d7851605445198f58859706cc1dd8a731f56043c317814e8367066c01681b302810a0635f841883670a040d9834f13ee06542bb813b02d2072c14c851d02a10b1616e918128bd0aee09d81cb02961ffc1454281857606cc1a689f70502045c0e5828b09ce550215dc9f703660d3c0cd87fb0ece028c16381cb049a04dc6f04281848a0e5c1e0901f0366485452582d7021e427a0c3c187240506ce0d983c107c20dd4089919c83670f041f0819b06e60c8c0f8811707820f841b9832303e227dc53684a107c20dcc1918399033606cc8c491812a86126c3f88280836706cc0a0828b02960a0c3ff898d027506ce0f3818d0576374c4c687011c5e1f040d942bb8236342a141c1cb02820a2c4f2814a831b063434b8b7085030b1c2a78129058a3bca120c3c1065508fe30e90ec83c727fc6f041e19a8a1bd46a341cf86a60b920bcd135226503ce32b916080c31ad4470400d8836031c2bb800d074e0184ae6828a801b003413d40ef859a5412030c19503f6031c2bb83870196003413d83a7203650443678f1b23ee232446581510d1a1a3c349889d10ca464c974909b006603bc0e58ae50e560aec0978061027622f4068849b047e0a0c16581e302b903be006827b039e0e6c9f7815d04e2045c11d81e1050101867bb814910ca4ba484d8033115e1c84a8782bb049a22f40bc823f04820572006c00d093603ba006c0f3001a10842158061051510ae006815d0842106c0e580f31eee05241e38a3703be0a2c1228ce88843003420d80c70aee57341d2815c801b031c20d9047001a15dc35f838705161a5c79b441b832a07ea20cc5ef257d102e3468c2281b71b3491e8f5f1e52036c4be440597962d741f98b14880733d4390812d05d633bc67584bf17c50ff60a081fb1e5e09ea1fcc39b18610fde5cb8b670e722e321f5c7f300621fe21bcc6cb18e905361d2814c849316741bc824504923e248b743e7884246e431885aa817b02f43fc43d98aee232422d88ca87a70eac1e943a3839e5584565439d895a166c2be924308e215aa1b7c5930d410db6a6692f111f2218c796836d176e42ec57c436d80822e4c5e38a0317960ec40cc935316290d9e8a48f7721d601e487d93468597505407742258d2e0a2a0f6c41729f2008a063c02d028101867bb83cb048a3d4ca3c8f6f018e0182077c1950de603bc165950481df1bcc1e380f303da3e847d180ef048a0a4c96b8feb06ce1bcc6118225202e0db2077c02d0de607b47d08fb101de4c6c14541ed86de3a52077c1ed0246108c077436f8d9605421b6cd0f1cfa10dc7474367832e04ca1a5c26511950ca65d390e117450ac61588f58864b40c47e6925a86430ea47984125892e2cfc09283cf06422c0c23485cc86432f6c0cb8046824b0ea48708125070e0f3c1908105008e0f5c4648f2d14390c8624f8aa4824b04942df8b4a824b006c091802d02490c7e2bb8804863b006c088431ba4961a8c60a860107320d8429f89af21090c465e48ab717062c546dd9476855f09ec0a887b705150ab613d80e705310976156830903f60cb409d833d03960abc0d0825d061b12840a5425d805a0504185828b0aee0e1c34b8f592b9a0f8c4b9836b074e04b4329825d04f606e407989c923050c2e0658c98861307ec09d8111067a0c0e00d81ca85fb15dc70442df870e47e216dc2df05b50bee6e088bc85bf0b7c13d802d0282371c84d42df8942052c01681411ab607ec1f1868d0d2e022414542db805a) (ReplayFast.packedGroup 6 0x78e0cb81d1801a0c32057c56b015e064a07dc0fb00550646088832b057504ce1a5901a81c70d5c6f740738b3612b49518e84805700ac5c58133033201ca05fc38f017649ac90e85511f82225a039c073161a07440998b69017e2abc0718ba700c6496c5d2876f26522cfc0c88ba30652280c31f8b7b059e47b4593419182662c340398b6903a202fc0718ba700c62e945579329167e12745d0839724b61dbc2108f7912d625c4796883903222c9ca5e826281c702fc55781330202113a039c0bf00e607440718b9b155e4b949818b3e81c701cc5868ba501c6078c1aa81d125d202cc5cd8aaf26062cfca428b5528362e849738ca883c72c3403980e320e22e9a071c1d1174a426c09683950266038c5bd82a7068e273c9db925b174d038e5d18ba517362abca3b924f10e101ce4fb81d100e604b484d904b174901ce5868b7b075e04cc1ca81e301c62e9c8258073265a2b5c43b86bf1306083c3ac83550a861fe427187f305d22afc01f8a8d08f2453a107cba723ba2e8a071c1e3161a04cc79c875f174a038c5d341e3826615e42ce925b206241c40f18f39095a1d8494a85de83c7496c2bc839521661d34155871905da0ba42728353225a496c818862f077e0aac24e81c283a304cc0cc8b0d10c63cb405f81e310c63cb405f8aaf03a22da41078b9d208a098ea3b8b7a841f4cb44fb8b7a83a3218c79681d1041e098c0be8133173a02fc9968b7b21c2078a131c13303322c32107c13303a22e8ca6d8ba500c62e9c4318f2503322c34ade8b9c83a304cc2cd838b10da25dc43388ab10c63cb40e88b7b0542083c5d1833311f2098c1648b9b025a3de429c84ad1fba4a8c5d242638266066c390872f182a2bbc0cc947717e5083e501813310c63cb40cd819903c72c345d395e3155d0746099859b056a07441a7853f0f3e1fcc3fb85fb0af604d42b484ad2a7622e20e8c13303322c3415a81d1208a218c5d380a30266188c5d1820f0ece078a107c59b2496305430087690e2a16e498641d1974604cc2568539208a0664436897703a23de41ce8bf283a304cc2cd8863261a2e9a09ac34f0f3e2bd43fb40bf833604ca039c13303360b3a015c133093e00aa033d0a507522ba446488cb1e5a019a015c42b174e083c5d2802b174607441d380bf070a0f5c467894311963cd443281331eb24ba484d8f47257e14bc059812d0d1a098c3cb83cf033a02fc0e883a7070a0f5c467894300562e8c4658f351e8e219497480b3213604b495f868d02661c84039813484c71c846408c43263e098c60b4135a08e1afc37e87c91d1101ce2ce854b08ee527a015c133017e01cc0e883a7041e4384379802b0a8615ec5bd838507ae232479683cf0a7e011c99688cb1e6a21942ce8aaf13c62e941d08b0d17364ba484d8f47257e2cfc823813502621ca426083e726a243748b480b50e6a1a3c56e8ec50d8a3932107c1330b72083c5d183cf026602fc0e883a7070a0f5c467894304ea2dec19b8e6305721a3437d86bf208e067215cc57d100e203416c835c84eb15f42ce904502e60fbc3d480470d7e1bf437d8e890d1a1f3c4038e6304ea37ec27691071cf9083e169813283a301cc5aa416587ae23240d685771432232c4328f2d06de0c8205fc453174101ce03981d102ca02ec05f83a91ee505960b28459079204cc98c859d017e0ea40398ab715de17542e7882310422b845d186bf0c5e1b8c41588cb119e21944a194cd0df6289457641d1893e04ca0b2c13308b24c6405f83a900e62ba40b2849f156d059605f8c0900e502fe2158ba7161a04cc98c8073017e43842e78b7b074a0e8205fcba302664c645d080bf026601cc0cb8aaf26422e920afc59d0a7211140af816506ee28fa05fc133263201cc0cb83c90b3a175441188210d7e18bc3718f4b06ca232c467886512862e845578383017605d41b1862280e701cc05f842b026607446248bd92632083c6238a1f06fe3d52107c20f1889074603980bf08b22c3409983c9146238cc5d2407388b20f24099807314622cfa039c0bf00e6232c5d281d1214a2b02123cc871edd074605f8b0d070a04cc98c929f03a20c0c62241d1826603c47a58ba321c22dec6d88b6880e72e940999319174202fc0e88b0d048e0ea40394247817e083c0788b6880e731bc039420f86062f620e8c99f1582019c7968ae280cf165c1d48067267502fe59f845908b602fc7ab8b68817f116422d8b7b03a22e8c1d2833701a6232c79a88c9115e04cc1e38a31032e167c1e782b9008e02fc10793c508ba09f412385c0841f21940998c850f2e083a22ec24516d250341559108857309143bd8b6908ba2e9415c92be88bb0f1c9e2940d26ae265a0e8cb7b08b604cc1e380b1074a28c41c283d7119621945d28b6925d2074435c80b304dd116e15a8133078e28c421583cf174a543c50c8b9b17460ca482380b10a862dec3198db106b636cc465445988562e9a22ac5b908d23b92229c49d02650f361a483cc889f12745d0442b82661274a7f8ba088432da43978ba4882b108477f84151e11108621087bd0f923bf2210cf010f7e3bd220ac7c31df50ca619481328827150c3ac83ea865f150c27141258ff61bcc24e83728133072c09b824c805712742bd849f0b3a0b4c1c283cf21c22dec1d68277033a44f4823917126a20b3c35f876f0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x2d423e88bd10ca0e7486382cf213612c4204812f00ee014c040815502e2026c6734077852a01dc41885c30486113436a878703ca1892028c2510432075c061805111923c94a3f8bd104ae2dda0ebd321172d051e196849f1d3a007c972804300260d440688219024a02ec084885310ae24e44678051173225142ca86cb1e3d014663480c28027075c0288012824b2ce459e952b169901462cf83c7032647c4058849725ca010c092801f0b063a740288fa30546028c0ee904f028e1c841ba81f5230607fc54c836108d64a548338399212211ec2068e1509a22a04022843519ad0e662428d5106e30dc41cc83e59a0e10c47334399886a10b468143719ce6371473290011a0907768f880b1024a01447d1849725ca160c74e8fef25b6397432d81f503ba0f9423c836d88be117421784391ce50a8e62e82a3254d004e0eb812500261bb45f08e9486c32ce459e8b4125e22cea009c59f0b060494823917100264d447bb83c125290c3e1f3861501fe11da10ccaad157a108c55241f586e243520ebc0430339014614b81f506c20dc47fa4043803e04941cc819900c6066ca7786ed0c2a03fc0218be11b4d010e0928e9d2a6e066ca9d8c150e4208645b8401f824a007c01682ba803f3a7409292e523e2075c00f832d00860c3c260835b21c20db45b88b7700a22ce21b6d2e5024a0db4aa08b4686db0e0419695411f0e2d32187c043003e47c474e92e503ae30543f48497093e0284187421986da2e0a021c01f065a3a7459082192a6e3054a9d8b290e42010a10cce9d25ca2c740928b2f065a2c941ad90e100a22cd200fc219003d0db65d6836d156d08668f88e9d25ca075c0928e151cc608641058e8f1c8218b424b8674803f4b9474e8125165e2c8458e8389098e2c9400f8b010996505478d8b34803f131c5928e9d16424b9458e8389024a2cbc26590e1166a166450d801f163d132e6c18e62898f4b9458e8e9d1642049459783992a76066403183e116462c0459a83bb113e2c7a260cb25167a55045b344bd8d46413a25bcdfb09da39f223fc3b501b2424c922921c84970d340f8824a824f049ca2243799a4e10b469943439a8210e469342559a7a35042198d3284830de46394233816e08cc929423f876a5382106c4b72b8613a425b84c10c5608fc70a8ffb00160904abf820d1a0600f42fb825519be12f4133890711b20ffa12ac62b184a3fea106c62b1ff6002cabf8feb22aa13a48a4843b1cd6361c71a8255041a0d0c6b481bf10fa30a21a1c47308fe142212ac02f1cd637c471a8e6f0be2083418086210032221c445900b1226070430f878b056a39b438485fb0fd21da2120c4b70c563fec0298feb22aa4524260823f095a343c21d82552a8a3e0465f834308f637c46c38e351cde137418087e904810d0e65f84b909d209bc1a1828b1c2a00bc12c8d8f1c7a3c146fb8107041a021c83480188687295c6b18d71098e357212ac4b70c560d0c15c87e3095a417422290ab0bf61c4c23580f31f510906101825501ce090408644c784ce0064447890a8983343c21d84791ce108fe11f84c1045e12da260c4b701421eec2508678896f343c21a8e7c847f1eec315823f20ea43fc687843b1ce108fe11784b71a1d06a60d4861d047e19fc443888f1ad644a225bc229041210ec3dd8e151ce23904861847b22921c0c3828d731b2a30a4422884320161bbc0df823f1d2112a62cd8444892b00641808926892710842d9440590221b2c202449183760a2a243c085022d12068f4814088ef0a546ce4225844a052a232cf2f04691186389871a8707166c1c191ce88bf39a473a842d1cfd117673384331cc911067568ea1085a3aa2015c441005510ee21d802a88b7192c015443d887a00aa21cc43900550216042802a8107020c0154081810200aa22cc5330055114e296802a889f14940154437886e00aa21ac435005510ce219802a886310c4015442f885e00aa216c42d005510fe21f802a889b1904015442b8c9a00aa210c647005501ce29c807283db0f0c0f64015875e0052028c3ab00a1053e1dd814e88231b5c54741cf872a073a1f3c2f707cd08fe02f823e86cf11341b343cf8bae14c21e0c50d1c6d0b462fe82d08743065c00642c78baa0b1a0f9c57703e50e762bb8d52827f005c09f404b809645d449943838af2166c65f84ad1e7218d426f8ffb001601fa1b7c04700c60b3a17bc36f227a280c17b436fa27a0dba1bfc4950ab212421b7c96924ca031c89e829904f63cbc50181fa86c70e4c5238f5886bb42b425691128697474480d4331808e490c16743298f223a92141c45f05050c866f98c7709de39ea186c245072e0eec1be430396920bb63658595162e2ae41db80d7211e25e46e88bcc85d34a9401542d988e61112169c19700590b1e016831c858b457415cc46f08890aae437933c852b10440154263877e1bcc0208111001a0824131813b1406072c14a8275056e05bca10805d051656d46f24275836609d214ac6f30082044400682990396280c1048a23056e05bc14a828b0d2e06ec9f5429580820444511815d0662280c0b1805d098e09ea13ad09514461d3c7f14263877e32a409d424b87820a5414b824b21620b12107c6b3018907fe1e38ff903fe2fd484e942a813304a42a7876701460b1c04c8dd882ff078c97e817f0275) (ReplayFast.packedGroup 6 0xc46fa851f016601845568ab7154e0d2c55d406180c2024468d8b5280c32d8406c80608123029c1d2841a80e702440398aad15560c645544091972e2e1c18c8b7480e70244053831900e62d4a053c07316a102465a7807381b201ca040c49d05ee411c24b819721c203441e5916f002606643b7836f0d7e15ec97285a526a24a54252806100e7163c14a837f11e223d449c8fc511a6216c452893f09f613d40398b8316ba2e4c1c283a5279901ce0398aad021610fc37e4073870e406c81b83d680c32e5c5c38b61074a0e142c7829506fe23c447a8fc511a622949e684fa80270bdc009828b092e411c1e5916f00c200cc5a1406186f643ac7bb401380260bdc0cb836f208e125c8838033852a39f2009c1d102220c740e583890012505482392fd02ba1afc13d83ad0542156a004c1d10575001e0048007002603440678abd02a200cc5e8801f25ca0d445a689450aea2ecc2a1879318ba1d443f9879d00c100ce03b8b99019e2af40618bcb00662ddc004801301a2024458d81510af6543c9908bb3169a150c03988c91196233c49c88651e6a31bc1ce8943092e12c43759383081209f4073407380ee2e640198b770012001c0488b1b20360d945b1833b00a22cd2019c0771732001c1c280091d3a2f440198b4d1eae0e6c5b18a451fe100ce0048e9d17a215dc00980d1019e251455e4009800e004c0678abd01222c6c03b8b99179e00245e88033169a01cc0408b77069215dc9df8f1522361c843968b63014e2ecc17780e081032f3c03b800917a228645cc4073979e01dc5cc8b3500662d340048bd1019e2af44f883ec80672f3c03b800917a2001c0678abd1732054450c8b77079a2cd41a083ed1196233c4328f351122426c7a3812d0e420fe424b81b9010a10ac11040098026024458d800916c603d401980771732033c55e800702a203442cf8073169a37e47ab82450d760e7c12d8b77019a0cf41399383038e302a039c01301222c6c0048b6301ea01dc5cc80cf157a001c06880bb128a21642ba833d0682029c5d98b77166a037c09e8ad2801301dc5cc80cf157a00cc0a883850026034487c88cf10ae250c08480bb169a47142498bca800f054404080cf157a004c0488b1b00e601dc5cc80f701ea09dc5c483a501a2285c1c280bd17a22ba42bb83db07ae2d348fb80b3017202d446488cb119e1a3c43288572136042c003800916ee0a8409782fa817b01dc5cc838517120e9405e83d11e4e0cdc54e40bd819e2af4009807301a2233c42b8109016602ec1738b4c80e72e2400980d1019e2af403b8b9916c600cc0618bcb00e62d3405e88c9119e24e442b89430216039e5b1801301a22f842d9843706fd02f603b8b9920364b945e840738176042441e84508067125c0a8401382a2125c0a880bd01862f2c01980cf157a01dc5cc807316ee0cf419d8bcf166a004c5e8932118de2d34465848f20362d8a039c091163605442cf8073017a2fb45de819301862f2c0678033065a0a9c91f829501ce2f440098bcf08a616e477240e7817a01dc5cc80cf157a030c5e58033065a4c845a68f5702662d8a05ec0771732033c55e80c3179600cc5c48f27074a0cdc19a8bcf166a3a745e8932108362d32039c0c31796024458d83c716c6033c55e8be10dda03646c8403382a202046ca80771732033c55e815106ca232c79a80911636167c07383c70326052424b88c911fa219403980bb169a4b945e88f470e4215dc12288cf112216e43798107024a2f3c05e8033166a028422d821f1a82077c8c7829c824b233c4a188cb1e6a05442bd842123461bf45d9848909160f62039c077173205441c280cf25d23b1c0ba8bd10aa2154c2ba812d00262ecc5e78073177a0a5422984f681cf01dc5cc838516c60e9c1e888c9119e24e442b8b63019e2af43798151092e16e45f086ed01b20dfc6d08435021502460488b4d00ee2e649728bd10b2e033c7188abc819f127c0a840c3893a0542048c151093e0242053c07717320cb419e8341066e2ddc59a81ef1711024603b8b9911862af203bc077169a02440538b1a810312745e54077818601dc04040c382a2066c0488b1b02a212745e586ed018501de0488b1b0d6601dc3768bcb02a2066c061cb6301ce05f45f080ff1b2101de3468091163605449728bd1257e25ac796819b157a09141c983970b2e035c0c293d903020da406780b30292268403b814f03fa09ac5bb898f037218bc18f832d064d029e0a880a703362af2053c151071e035c05d83db1ee636ac5e8836b10aa0984925409183320542040c15125ca2f441cb8fbd1f3602cc43892e910da25dc7a3807715e602240488abc80ef4b945e8906113422f3c3978b7680ab052c0d8815080a30d4424783cf03e2181ca7e8d650cb63d9a019c35106ae0d6419681a50066051c0284033833a0694019807715522af41c08f868067167c2bd86f317322cf45b38b7925ca0e2c15083b1172e46d45c680550a8625f44bf88651e6a20bc23e88b309fa4ba495f8f470d02029c167812d006604bc2f687210e561e14840830502920fec5a94077834a15ec09292e52a5e2f445bb8b890aee543c1d282df1aae43c45d9868d0e4202cc2a190c70802285c5e88b7717120e1c2bb950f05420e946d882df1aae43c45d988c91196234c34685ed0d1e1c8439580b30172)) (q (ReplayFast.packedGroup 6 0x232c79288651e6a482440c877f012f186404b40a780962e4c1c3814d048e2cba039c0670296065c0398bc700962e4c1d58385014e2edc78c920a814f2adc053859500962e4c033814b02ce02ac4648f25241246dc3b78b5d197e2eb4a66930316e23d5c5a340ab8096277c5c940a780e62f1c2ca806700962e4c43188651e4a232c904920b236e0fc41f6876f176e2d741968b2f02ce497a039c04b17260eac033807313ba3f845b88bfb175901ce2ca804b17260eac5008bb700e62f240308ab72b0e329c46488cb0f061df479288651e6a206404bc6d11e8e4afc99480ea80e72edc03383c30296125c8f88073097a05ac0a58bb7052a3a745b8801f06a207e48bf87f30a862eb405181371b8901ce74e8b710e421d445d6844f1365019e025819d00c3127c0a5404b809601845db814b014e2c540cd8ab70042578c5a3887110e602ec432889911664ba49818bc9175a010c60a924b0ebe2f1c3468b711e9202fc12f8b8316ba495c597404b829606640a5800700c62f2481886bf03362adc0308bb700422d1c99488631272012c24b82e880c3052c033814b1022066c0538073156e018458a812d168e02ac072407380e62eb404b814b0aea066c55b80a7162a00845a3926b0157218c796804b2581029e0cc814a812f052c033c007208a06640a5819b156e018c0108067168d01ce0a58539095a3f742cd857b2025019e05d831080572f245c9806700562c52007c24507364db4007406797922e4c4088013178e0e1c1d48067097201cc0b28bb680e70ea44088013178e2b945b8814b0f2e21c446589a901a6165c1968b8303060f145fb4067972620440098bc70a5e2eb2015c81100262f1c0a58197156e28645b8802b175a1cb429793bf074a0e9c5a38b831eae2d72015c81100262f1c0a58a1916e2065c55b859d070e15ec0158b83054e0fa41b78067119623fc87c836507da2d741968b2f281a120c0f88f41168e1dbc0a481890b1e4efc39087cd05de13e420b84a501561322033c57710ca3cd4994909b27f60e8c5a3402b9022004c5e3814b14322dc42bb8197156e0e1c1d283372996313c78991f721e2232c4678721168e1a3405988650f2e23ac84d836f025a125ca4f931f08a60a541fa8b2f010a00aa010c06700c20674818925b0c5e204485f802080cf01840ce903124b618bc1cb881100422b147b34061892e01cc0688067048a001c2888cc5033a0e5c1dd8a6d06fa018435f8fa305223ca48b98b01231e0b72039cd9500ce001c972804b00e6025c536908705c62c048c7845b1d1d025e04b805c80e74b94003806700e6017204bcbdd17f101ce143819c80cf001c20286ed01fe18546d34061877609141cb9087131e41ec0ab8f8504d60b54111405d840e2aea025cb1501ae2ada010c007004206741cb8173078a1274124831307c100860ce8007077e0e5c1f080210096001c818925b0c5e0e5c1df849d083a092416a404b800e40c492d8397077e00842ce857b002612741928249258e41bc7264021800e004c1e480b7048a067453683971f7a09b4186899b2a8e0d7c28882e28027001c00980150af6008492980b1016e00fc02e86b9093e01842a182c31a9e101ca6b819d065e0d641aa804a80c3008402e80b10d72125c24f83e7033a16e431f870d1f7a0284051847b06e1017624f819d004202dc058803f092e0f9c02e8543080e0db202ec2f7093e0dbc24b90e100ba113c5588b0f16822df42c9815301ae02ec31b405d85ee127c1b78021016e1dbc058803f0b9e43842dc805d06aa4f8202ec06100ba2c3c58c848d160d01761d7815300b901865be8b87091a2d9202ed32b23ce21c45588b4127122ec2010c49f05ee0dbc24b830e802b004c00380210516017414c827b002a0354088401584f608f414c83b305ee058c016814100c20efc65481cb055a00540ae809712da052a030c1fb00c2072c13d802d028208f414c82f702c60ab400a815d1d764252030c27b005a05041c8823d05320bdc0b1859300c2052c0c7816f02ba0adc156895b05e635fc07192411992045a030c02d028204140b4814280bb0a2c14c85cf0282067c250814b00ba226c0fd405d833e0bdc0d9805582de0adc6fd4021800e004c01081b100aa0aec01092e502820a640b4810500ba019c0fd4021a5ca050417b8163053209ec01083bf078a07ec0ae932d1e5a232480d4021a5ca0a6401081170c7e0ff2010c0210942052c972814105321eec13183fc804309ec08880ff034618fc83081172842157c0ae4013800e004c1e5806103c6091403990e1092e411c05880b72512172435c803f0042034489180f701ea02f40538179286102f61cd91092069029e0098ded21c24b940538609033216e478740a78d7209b4137839701660d6c4b08aa307b62cca010c061016e02c401f80130d72125c870824503c60f2c17b8f7719aa50c405381c9052608e413790ef0041029e03090e11eee004c12283cb28f102466998ee70b7210fc7724073800e018497e800880c3004c03081d104f60444039941502ba24ac040863f0932045c2439376810307440d240738012018600992e50b4a0f2c17b857b21c2125c823819722de1afc1b7876f0f1e1e540cc8f6701023ddc0a48cd5286212741249351252a12941e085b900e6070c3ac806126961fe2030c76f0c7a) (q (ReplayFast.packedGroup 6 0x207c4b24049895a3f74096804880970c7440880130087126404c4011801e2044009813b0066044400d81cb143207ea007c14100e2003c5ba81411022004c5e686f30022010c210804b17621d9c22c87330b72003c5ba881100262f342d283cb05c23bcc5c3836700ca0ccc7718ecd088210c41418d3a809720440098bcd0022010c210800f16ea05042d28539095a1114100846d170e00941c582a1066627bc7ee8721015a04b409f8ffb05921454454876f12ba1f4a021c00f16ea20440098bcd028206641c58b97067a0d9446588651152073411b820105422e1a008c81100262f340a080111775003e0a0800f177620440098bcd0023125c021400f801e2d2c0a0881100262f341f48b8700ba2aec0cc8b97066e31a44658865260603945d8812d0a7212b40af94990705003e4088013179a003c1f48b87028206645cb904700221afc01580d3119e250c24b84210df9004624e8140801f05040cb881100262f345dd801100662e5c0078b3307962aec97d88c9119a20e402a8b6100c2012a02ac0d9034d00464088013179a00cc5cb800f16660d045c38f5715962d8411d83a700ba2aec1b288c901b2227499a8284801f05040198b97070a2eec4088013179a0f2c0078b61074e017455d90f91192233c44e89391286018c02a801100e312740154063977620440098bcd00c3050424b845280ab20440098bcd17761dec0198b970796003c5b0858f02820e1487c88cb10ca232447e8055025a05dc2a984f5092e0a5202ec197028101564088013179a2eec3bd8033172e0cdc0e281411b6a1c84ab0808b060d012e4088013179a050498c800f1eae00ac59982a5170d010e2298141052a115201bc94f220e4d1a019c021093a0032010c033004200ac0068037000e40c435f8f92806f1b2c7c9403380560034010803700c2163c0cc8033000e012c021805c8067018c0198aba809700ac0068021006e01840cc80070d960bb448f8981128601747e9924a806f066c0064021801a066c0068199005600dc01081b5154900de006804b000e004c1b7819900422a9458180d700562d249d28037163a192474784970cf100de4f38d35167200dc59d403380c640c458c86bf0176185a006c07102ba00cc0a0800d0516058c02a802b0d2e023c14c8527257d023e34b83a10272044202ac07102ba00cc0a0800d0516058c02a8015233225f425088652652044202ac07102ba058c02a827b02fe0a6404784a106390156038815d02c6003414580550396029c262815080ab0154058c195063901560388054814f04ec006828b047a01c40ae803302820e440b182b505421cbc199922f053216948b8904726ce422c36e828d0f6a43d41268719114e15fc2b582d70591023e09d81cb006e01ce250811080e300cc0a08071072a0d1c153831d0366065413d86df053101c600680330282058c0e58071000e004c09d872f00e609ec047819505320ab47a383b30555023e13d828b0222322406c814b1b2a03fc047908d270101ce0388007036652940d982ba80e3072c006828b006605040b180710276029c4be89811e6a250c903824d0156045c058827b00e600ac34b94f480e706cc03940b1876a20fa055c1cb0516082407440a782c600340198141039601c409d834f0516029c08b81bb1c2a550c12687391c2a460489591891cbe343410e8e8c814f46dc13d81b302c6163c3e3804b00e726940cf407185161cbc03891b7123e09ec35f81b3022202ec7a3897112e622ac32984af022e03e48f240718e5e25f479a8f46806700b48f482ba801b00349728140801b0e5c0b1800d02a200cc065839300e205740d9827b236e0ed44be8f251e6a4afc3468271047620bc48494f3039501c60a8919912fa3cd495f868d011209ec6af8195053100ce088801b022200340b18151039601040198111072e01cc0ae919912fa12640388f9b04f501ce830820f027608fc13d403382220a6406b943327160574830813a801b00cc15d803300562044009813b072e058c006829900e6057415b80a703963de445b8f48814f003414c83af019603c413d82ad0d9e256c43888751e6a228495f868d04e24fbc11d8289022d01ce0068299036609ec03981cb068e09944de4073836609ec0068d29053100ce0b180ed08d2126401940718dae03640ad88f305d1019e1dc827a8097019c0cd802b00960182033c04b02c501861b78ab3000e06640808b10809700ac025816f00c2010408881b300e20ab46ca4061892e00ac14a806108a6012c8bf802b029205bc033819b14de008403986cb0606010c0538aa1154a2aec1c78418814f00ac6ce80d716064c8458c4073800e004c0318b17179a2ae46048b4880cf00ac14c80410276019c0884061852a45fc772806102de05242dc802b0a9a0a642518067802a06cc156818680c300ac025c3a103320aea015c04b1726052c033859f00c2001c009802b07962f1c972916f10460b1c5a381970ede1afc5b88ab701760cf413c8bad06462e0c26b8b5d01b231ea030c0a717924b940538bc900c22adc0398b8300962e4c1d5814b168e51cc13f88c911962f1c792886523324c0c5db920d1759029e0308ab700e62e0c0258b93075628040538b47015651ca053c061156e012c5c9940716ba01cc5c18a01048a02ac6d880a716e102ae2ca83ab1192) (ReplayFast.packedGroup 6 0x5606e80ac8003005402180010065010e19f802d04ba07ec126813b0d3e0a6200ac81100290006379837305ee010c12e808d012a00b4000809d070e026495e8082813b08d4aab810c813300b4021808d012a00041c382f704ba0f544658f35100215cc2328b0e812b010c0fd408d808607ec02188ef05ee00b412682a904ba555c09d40438086168417b802d077e49741ca809510420f843b7832d022e1264094824d053204ec13d872d08564104a5687d681072c3c396820280871fec17b8042805b00b40c88010805b00b4008407d8c4e43743384069a8fe1b2c7cb405d9c2a016e08b84910395016667c8e151c22082c68087ed041a341a01ec46f009a133cabf402f8c4e19e433a918f007e029a014c029007a04442dc802f0cd2171487f85fd00ab39c473e842d1d1100f608d802f805201742ff85fd0bf219a433385e5041201a47f5807d007a0154041854f097200bc68b8ea708623a7a017c0592bb600ba02cce1f19e210c470d402f9d7e348402d802e807b00a403e81110bf217fc611803d005a17fc2fe80590246387412c81191ad101663318224807b17fc33480691fd601742fe85fb0bca082402c80ad00fa17fc33480691fd601742fd86670bca082404c808d007a0704441900f0a9e12e405f40998cd2198c03e85f9005204442ff8c23005a01a47f5805d0bf6026404e80c3031a0bac09682da8187044416082da813b33ac2188e16811b385404682bf1a0210c472b408d9cf210c4686407d8b7201f2041c5f90bf63ba476a84311a8501f633480691fd617f406e80d280d3017433186690cce17146fe402f805e455c8a940659a9210ec76c40298bfa198c334802900ca041425180691fd6037406a406999fe391421d806880cb198c3348105094600a42fe85c5045643fc03280698b72392a032ce45085a391a02cc43b0a42016421684bb19da576c6894059819e033201dccdb1b4210ec6cc40298b8a19a4061909d0cce198c0148967020a128c2fc85fb209e06ac02e85ff0bfa179410480591d2e00ec0328d191a8e349c67b8d330cfe00f48a9887b11061bbc04e900f01b245da01dce1500d239f47388e63057e10b401e81c11d12220c7e3900f0076373202cc07d0106019402c8ed908623bba02cc0590bca037c7518e1d1d8a454c43d86ef011a42dc76d82f10cf5037e02c81ab08623bb47558e230c3a19fc8a9887b11061bbc492900f03d603661ff87290821030e33386690cc600a410480c281af16e475740c392ce17e42fd85ff0bfa179470a81df052e36547498e711d2e274474a803d0352090205fc03d07fd00a605f866300ba19a40148105094616e42fe8ea31a3210ec75740bf8052030c3318669020a128c2dc81df017e17e42fd904f00ba17f433380d92b8645541b389ef208a037c06b82f51c05035e0708da901ae2fc4a1e8b0e81bf041425189ef01be0bd40708da908b2093c58740e197de328c7198c9681bf37fc21d8ce681b3198c33480290bfa036406ec379086a10ec76240cf819e34942168d3081b3041425180d58b72034e6558c9508623b92067c43508763b0a066cecd1dc610c469d40298186198c3348105094616e40ef80bf183617ec02e85ff0bfa199c2e385c521fe0334067802921ba4d441f7882317ce2f7caca833d066e274462d40298cd217f402e85b90cce033402f81df0bfe17e42fd85e5041209dc1e48293273200a40ce40cf9caa395c2168e58805338549af943121a6295401480cf10f61bbc8bb81e91096395a067d05303822a5c15e8d66819b362c6c3842d1b11030e3318669020a077c60d805d0bfe18f40688d8d10461afc118807d0216216c4a386fd005502fe02e85ff0cc619a481890dd28b608c40fa8199198902f63108494816f127c550408f8602023a02ec05d045e17fc334820d1d11017633186670cd2017405b90dd2132570c90c85b9059a3a5205bd5c309fe42648a48229052e2a6c4b3405d845e17f4334805c815b0f9473940a78b5602dc86e40999c4210c467a409180620d72047c7890c42076c4ac408b9d963b0421a8d2280e341a461440659a8a3bac2188ed680c30184764843f1da1018621e843b1de1015602a8d2d1a6e10b4690405580aa3b2421a8ebe80ab10ec2188ede806f06840898bec804b320c64c400f8022125c40880130022066402a800f0de615ec2d28037008e14e4256844500d611b401289ef1fba3e94056813f1ff6018a01bc4e9052a00dc73e405d9ce239f42188d0e80ab065c008400f8022065c008849700c2017400880551022004c379800f0b4a0f2c01b806500c618f44e684070ec2138c09690470d7e1bf4af3894080cb15ec9af91352862011424289150ec245c4823868308c1018e12a8091086a10dc77a40618b72004202ec0111022004c37985b90ad25284236805500ba105c235847308e211bc863823326a1017623585a50256265c9a840558b4a14e4222815f032e0ddc09580fc809712b42bf85770e5e3de419991f312e204b441c949b09be1084490401180220022024d50f0395004625088110026003c2d2811100220c740e5838d00961114100846b02ba0a8402492fd1f3209ec2bb83ad0c520a2c1cb950305b20372024c011063a072c40880130276012c100815d001e1cbc0fd83330b4a1114236802522e21dbc02485210faa)))) (q (q (ReplayFast.packedGroup 6 0x8621f801d01120b14712821b05723fac724847b1af20224274805b08de15ac284850b1e0a38041808019111622344308847219230a46eb8d9f009a008484e40618c7a007403040d58176431205ec70b0179034e74980cd9d1e1bd474a40cb8c4e01f2008c4350021022e065808b085a0332067c08900ee01aa066c4311a71032e770808b087634ba063c9ab156d017e02f8884818b022403e80370bd1030e2568fdc818301f401b902c805f17ec01f87f2800300bc00040b7816e000205fd5df000102ee25480008167104c00040b1a41a0002057c31b000102b62d58000815745bc00040a7a4b6000204ec6110001026679c8000812f3054000409592a20002046d031000102262cd8000810714e400040818a7e000203bc579000101ce2cf800080cf06640004063893a000202ec4970001016e2bd80008087010c000404b893e0002012c01300490106645800080431714206401d8b72000200dc46301f5003603180008013035c000c00105ca0504039814b003a04ec020800903963de44b58f2d001a006c14c81690222543c17e824d02a2410413d81b302ba012c203808080130ad400082e502820e4c00e813b00360a64039814b022200241a9830b05163d6434b896b12e20f8c7968839025a008413d81b302ba0ebc2cb818303e612e4396849b0252108417c402180e6052c1d983631d7a0a7c0dc81ce8013045c00e813b00e6052c0049238803b0074039814b003600041728111028205a414c80130aee01040d9833904f50076009815d00420074145402180020b940a080730562052a00ec00105ca05042bb83930026006c14c8073029600743468f4c803b0004088804104a20b940a0808900ed0026039814b00360004172811100120084113805d003a016c0a0829902ba072c009838d0aee0ac4365828b08161f2a00ec0410012008411480010222019c0638c99003a02cc6a6406780120084113822900e6052c00082e502820a2c34b83e3025a298a02ec05d00b701cc004862d00b601f202ec021000200240f880730296006c172814102d20a640338012804301cc00081110082017401081b304ea03ba010c05d008200248c693730776020c0468ca900410236039800105ca17e434286bc8043002431682050016020c89b80208107002431682050016463402e80410002044438680cb21bd01f633c80290ce10176039867900b7000424d811080130024000811b0221008600082e500e6079a004c01b03420004088800900b600840d980730296006c00082e502820a64009815d07262a4c17f94e305150086004805d004101de039814b003600040b482990026036c13d405b87760efc010c07301dd002600d800907760efc13d829907e601da004c00900fa01cc041808d022e08c402d911d004101f600480830002044404681170462016c0d9807300fa0e5c0e38095001a44140b0862701823e5204ac083001201cc04681170462025402d407d8012020c04681170462016c00d925500fa0f8204acfed004101f622190450bb1016e0008111036601cc0a5801b07c227dc1cb829904f64954376810319490026041800907c20e5402d807d00ed0026000811100e600342d0849b00110236108808380e60f74041820928be17fca1c80ef00e608242ff86730ba2000408881130229020e0418353022d020e000811100b60f7c31e80730296006c14c8597010609ec0d9835f005208b4046828b0d2e3d644b58f2d012a03441408296812b006c0c281810566020415b408d94e6043c808408380e6006c14c805b029620cc820828b10e2464c116811681030f242554073800201ca03ec1cb02764a2c0ae401d86a639dc346801c80b7000418b40418342006e00081e30221004621f8e7480030104379810500fa0a64000815d06e60cac00893fd001a0ef402d83970036072c1508081093219941f084870142045c19691b5049a14f4090831528aa09ea040c151251604ea02dc01b039601f414c828b01760104000832b00220544379837302ba4a2c09d805b02f6093202dd3fd001a12b42bf807d053201041958011055e168c082853d093205b40ea806b00b6121c67b407d82fa511a02ec811002501262c78add09ee06bc27a40438086012464a843d1de9012621f843b1da5010e1a18d3c806f19e40148fa8805b1b2c7764025801219e401483c91f5201f440e401d86a60092004c9cd005219e2000c02d0086012400080f903e207d4a5e400180860174024834d006e0004019857f078612b45f6801d051e2fb40b385a3078615ac057846b0012008c3d280f321c5017601b82ba8093012401b80430222000402e803302a212b42d1857f018a15ac129827a80bb00dc18e805d2a860002024c037063a000402480810156045a040c03701020442024c049006e044414580818d660102024c68d006e044402180bb071e00cc0a88bed01f209ec36b847e8087001c0fd8037032200dc18e83ab0092044402086f3061206dc1f888c9119606b44328f350282112c2ca8dad00860f4a01bc195006e01240ca825d03f605440b18a65027501260008fe100660202004c1f703d90006004800101060124126400181621284000408381060414240800081070444169814080030c740e581fb000206440a04001849a00040a887390ae655ea021c70b012d) (ReplayFast.packedGroup 6 0x16c0298033000610a410b850d2026006a029c033014e141c001404f80060524517404d80962ab4031804b156e019c01c8149016d00a603180c50182010c07180292152049c206808a808b0a5413484fa805f0074017404380c619e201fc01d0fe500ee00e87f6806b00743fc401980962ab2002c00500ba0002002c04b00620074002801900ee019c031803501fe00e406782f7095a1bb402e8217005618545f09013007500d601a8019003a18cc0464035800a00d401eca7100730174001403580ba000c02580310032018c03b8005019e12b402e8083007200d404980c88073012c0188019000a033c04180672152018c00e83eb0166020408f87f701861e6c03f4019800a00cc02e8067000642a410b80192afe3d14165400580620074019879f0fee1fcc017800500ba27dc09a835d0e2a1daa01ac4d529dd00c60448033009601ca016d155200601d4048401580961852008c04b01fd000600e80010022005400fc36d141a000a00ac01100020292008c01122fe000a008c0010022000c527806300b60224285856b08e2034c015401180020074044805b0006010c28590128003012c3f4801f0022018c0008023002a020403795c3165e00b4009401580c60044011801f0fd2000400e800322aa0054abf804d165e004c59486cb1bbe3be425f8f068043012c0ce401180960cb41ac83570cda004455b801315522ab41c080591b5900461a8801f0006004423d8a7127e5004600e8011003f012c65a4019803a005e021801181b6000a002c0af003d000e00180051d1e39c421c800b803a3a22001c003084a007402a80058096000c022809b00da014c00b80a10412112400e847900c637ec23d8011000a02fc04a840d1e8a00ac744800b086611346bb8e471c463bac0df809f10f63bb437792cf21b9002e962800a800b0074001844908f2016c002401180b6000c224801d08f20b4405f800581ce0cc2001c01d1bf6000c02180051a7a3bd421b8ee500223bf4237847908f63fac0388d7b1c96085400c8887111a402c42381bf1852389c6d180d50129004669e843701b23b92002c003000a0084008825480430364021400b9dfe38ac01a8ddc800b000c021804b1bf600e427780050112146c28c90ad0966025423c847b00e200c47a2802100163fac87d803d1a8233fc0f085e70f86035a01ec43f1c5635f472785f104b202a2018c03909de010c20a80308073352c21f8f00806300847f58031087e393c05e8efe806335046a4806119fd000e7448003081e0054031804b1bf610d427680050112030428d80bf0ac21f8c3ee82091a9200f467182c5006a100a002c033008d000e031804b1bf6000c002803f002a01340278dd51c46015c0198047064200dc01c803080af37ec060851b0ac200e63ee8209007100fe001800b20090016001800b200a3b92001ce89000a000c21d80e1011213a400a914919ba018c071862b1bf600fc2fd87e90fba19d428c90ad041212d41a28d4b1a321eec02f8621056a42840a28ce2807f10ec0708063002a038c27487bb0c5637ec03284bb04ce24143778feb00b600fc0118cff0a1200646a54005aafe016c23c804b000a02fc25b8330800b55fc23780bb2b85000e031801501c61eec8a48d9b1bf6349c02b862b00b63facae18e4509d200fc2848edb0046023c00c830111162234430884702b200146148003076e3dcc043406f808e025c167402380ba018c03782090096031c31e867900462adc55680690025016636580128047008c03182090132031c018806f010a19e4074809d019a17f404a86750c5a0162074c04b008e0a5469940cd803a02640118014818f008c04c80a5803a0032037c05d00de007404c8023041200cc04480630062146c0338149014a00ac0428025016f28bc05b40a580660224037820900c60264000802b004a1b2c6a3406f81320074011806e81330824025805d014101be02e800c80470174104806f14f2008c7f582dc80df008c7f58c1080470824315806f0bfe008a037c0630ce9008e2128feb28bd008610480e9009611e401180eb041201bc1fa80211fd6084c031847b01da025402781d919e62bdc4e1801d014a43a404c8565218a45fc66c8193019a031a076c20900de3fac70840eb9fd6082403780ea80473fac104806f004603ae3058e10804743ec0058017220e02242068023088903a6031844680df01bc880406189de0182073c4b71d11039601b80cb0159038e315807c819f019c0b740838106033a070d5c30029037e2568027818a009a06dd155002900e608e80391cf101ce039819c81af184c3278931003102460398192805b0a54016402780ba020c021402388d611b4013841f004502060418089012101c600e80711a8a3bac21a8ef6804b009400340718042351421d801d1ded00860108e8b00e23b5a01fc08101120ca4235926f007e009a038c5fd2b86400c005840d08de02ea010c63d0042348400e804b1a6e035c6a184db19c2016c23780d91fd63c1467d807109d20224162856b1a7e142c2db8ce481af035c78280d980b611bc0de40d7803a34dc025863d00b611bc7f58cfb00e213a404482c50ad634fc285806119c901c6198917f09de3392030c7bd01790086030843f0c7a007401084270f46109c724917f237243147008f0508f6367c00c80711af1)) (q (ReplayFast.packedGroup 5 0xac019800d00f2010c01b8077095a029c587800708b21b2c0148da104960052006c01b000200ac210806700b600cc007806b161e1164006400f800200440158421001e014a008c0670002006c002805d00e600ac21080111602010c00c8d08802300440688013069a00f2009c01b077629b47e18b03163215dc036400f8036019c0118b0f000200ac02e847b08b2004c007402380ba001401984ad00b6012c031847500ad006e004806e8027001403d801d00a9003e0008421001b007477a4009804e00163dd8001800a019c0128b95000a002402e801d000202ec2358c3b198e00c400640018002016c00e80390312062c006802d005e00ec1e0803f00aa11ec6028070801301240028067008e0074004805d052a013400d8ee480130124015800500ce00945cb8067008e0194009800f167a1b2c0228b67001225f414d91b716a6008c0288b24801301740008f3518de3d1c390801b001200d2022c01300ba163c0338759153e01645bc897f13021e147e2883b008901260028067008e00740128049171a2e5c74e805d1662028c2278dda809300ac0028067008e009402792e92136017c0308b310aee01942c789db167a2e341cd84a7026201644be897f1e6a291445f81d31f8a4afc7a38b7908ce1a4c394804880b3004c40891b705363d5c5a9404f805601943fd800500ce011c012886310da3c944bb8f470e42004c59e84c307ed0096012801329fe00aa012c02b000a013c0124027803a01740134025800a019c012404f879602ac0278058804f01d4013406f800e01bc015404188ae283201dc01d008226bc2358056801b000400e800d21d600ea031c06301bd01ee03180e28097012c041407980c6031203bc063019501d603180e4806300c41ae4019810a006201bc063006d01ce0258cc480d7012c018806a80e34fcc00c40478096011a037c101003101b64a2801880cb4c8400c4061816a006202fc0b900310166018882280af00c42b54053803235046d281071af90026004807b1d5613ac75c402b80c600aa002c063005600840298005162d014e00c80530202001a029c031000a029c817804f8c5e018c00e805d00fa009e027800c804b2e54a7f80068033017400c401f8096018c2568083004d006600c8025009e007a012c03100c600644088024809f00e4214807921f602b200fc01d001b007c006404d809631743a880b108f2138c00d8039140e037200cc019000e018c02594ff156d011600181490089006e00095c3237200ea00cc04b00322ab400d90450065006e033800700ba018c0258ab7009e2a8200cc04d0032001c02e8063006200140728067014e) (q (ReplayFast.packedGroup 1 0x240018421000e003c020800b08a61164023801f00d22e32007c00f00ba000c0c4801d002e11ec038400f8042003600e805d00360004002801100ce) (ReplayFast.packedGroup 0 0x1000a003402e801d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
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
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h39 h64 h76 h78 h80 h88 h102 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3181 u61 61) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,(R (R Z4105 u12 12) u76 76),Z984,Z984⟩,⟨(R u102 Z1749 102),Z5306,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2553 113),Z7378,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z148,Z3493,Z148,Z148⟩,⟨(R Z1170 u24 24),Z4660,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5610,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2688 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3719,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1380,(R (R Z4921 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2222,(R (R Z6818 u24 24) u88 88),Z2222,Z2222⟩,⟨Z2867,(R (R Z7842 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z3884,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z7083 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3260 u125 125) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u24 24),Z4200,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1812 u103 103),Z5381,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z7536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3540,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z4734 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5701,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2764,Z7694,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z4939 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2242,Z6843,Z2242,Z2242⟩,Z2946⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4023,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5017 u12 12) u76 76),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2420 109),Z7154,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4342,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1840 u40 40),Z5462,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2634,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2634,Z2634⟩⟩,⟨⟨Z276,Z3594,Z276,Z276⟩,⟨Z1323,Z4774,Z1323,Z1323⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨(R u39 Z2790 39),Z7737,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3827,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1431,(R (R Z4959 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2276,(R (R Z6873 u64 64) u128 128),Z2276,Z2276⟩,Z2972⟩,⟨⟨Z907,(R (R Z4062 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1590 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z7225,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3056⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z4466,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1864,Z5567,Z1864,Z1864⟩,⟨Z2666,(R (R Z7641 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z317,Z3642,Z317,Z317⟩,⟨Z1350,Z4828,Z1350,Z1350⟩,⟨Z2185,Z6759,Z2185,Z2185⟩,⟨Z2822,Z7778,Z2822,Z2822⟩⟩,⟨⟨Z554,Z3861,Z554,Z554⟩,⟨(R Z1464 u76 76),(R (R Z4977 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2314 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2992⟩,⟨⟨Z941,(R (R Z4080 u12 12) u76 76),Z941,Z941⟩,⟨(R (R Z1654 u88 88) u128 128),Z5229,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2520 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3206 u125 125) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z4110 u12 12) u76 76),Z989,Z989⟩,⟨(R u102 Z1756 102),Z5322,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2557 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z164,Z3501,Z164,Z164⟩,⟨Z1174,Z4671,Z1174,Z1174⟩,⟨(R u39 Z1993 39),Z5633,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3729,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1386,(R (R Z4925 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2229,(R (R Z6823 u24 24) u88 88),Z2229,Z2229⟩,⟨Z2893,(R (R Z7852 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z755 80),Z3946,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7109 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3022⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z1024,Z4240,Z1024,Z1024⟩,⟨(R Z1817 u103 103),Z5409,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z7552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z5715,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2771,Z7702,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z452 65),Z3769,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R (R Z4945 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2247,Z6849,Z2247,Z2247⟩,Z2952⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4035,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7171 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3043⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4358,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5472,Z1848,Z1848⟩,⟨Z2646,Z7613,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z286 102),Z3614,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1330,Z4794,Z1330,Z1330⟩,⟨Z2164,Z5863,Z2164,Z2164⟩,⟨Z2794,Z7749,Z2794,Z2794⟩⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,⟨Z1441,(R (R Z4963 u12 12) u76 76),Z1441,Z1441⟩,⟨(R Z2291 u76 76),(R (R Z6882 u64 64) u128 128),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2978⟩,⟨⟨Z922,(R (R Z4068 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1594 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3455,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z4502,Z1139,Z1139⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5572,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2670,(R (R Z7646 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z321,Z3652,Z321,Z321⟩,⟨Z1356,Z4845,Z1356,Z1356⟩,⟨Z2189,(R (R Z6794 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2835,Z7788,Z2835,Z2835⟩⟩,⟨⟨Z558,Z3868,Z558,Z558⟩,⟨(R u29 Z1473 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6972 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2996⟩,⟨⟨Z957,(R (R Z4084 u12 12) u76 76),Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5241,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7318,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R (R Z4114 u12 12) u76 76),Z997,Z997⟩,⟨(R u39 Z1770 39),Z5358,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z173,Z3512,Z173,Z173⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨(R (R u39 Z2000 39) u40 40),Z5646,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨Z2738,(R (R Z7678 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u80 Z384 80),Z3737,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1392,(R (R Z4931 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2233,Z6829,Z2233,Z2233⟩,(R Z2916 u61 61)⟩,⟨⟨(R u80 Z759 80),Z3982,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1509 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3028⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1036 u88 88),Z4251,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3574,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1299 93),(R (R Z4744 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5772,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2775,(R (R Z7722 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z466 14),Z3793,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1415,(R (R Z4949 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2254,Z6853,Z2254,Z2254⟩,Z2961⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4044,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7177,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3047⟩⟩,⟨⟨⟨Z87,Z3385,Z87,Z87⟩,⟨Z1095,Z4396,Z1095,Z1095⟩,⟨Z1854,Z5500,Z1854,Z1854⟩,⟨Z2651,(R (R Z7626 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3618,Z300,Z300⟩,⟨Z1341,Z4811,Z1341,Z1341⟩,⟨Z2174,Z5871,Z2174,Z2174⟩,⟨(R u39 Z2801 39),Z7754,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z530,Z3847,Z530,Z530⟩,⟨Z1448,(R (R Z4967 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u45 Z2297 45),Z6903,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2984⟩,⟨⟨Z927,(R (R Z4072 u12 12) u76 76),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5056 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z4515,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5580,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2675,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z332,Z3683,Z332,Z332⟩,⟨Z1360,Z4885,Z1360,Z1360⟩,⟨Z2205,Z6801,Z2205,Z2205⟩,⟨(R Z2839 u103 103),Z7818,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3876,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6980 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3002⟩,⟨⟨Z967,(R (R Z4097 u12 12) u76 76),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7333 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4118 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1789,Z5376,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3528,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1198 u88 88),Z4724,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5668,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2757 u38 38),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3759,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1396,(R (R Z4935 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2238,(R (R Z6838 u64 64) u128 128),Z2238,Z2238⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z813 80),Z3996,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z7133,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3032⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z4274,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3581,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1315,(R (R Z4748 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨(R u102 Z2779 102),(R (R Z7732 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z483 u12 12),Z3813,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1422,(R (R Z4953 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2269,Z6865,Z2269,Z2269⟩,Z2965⟩,⟨⟨Z883,(R (R Z4055 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1580 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z7203 u24 24) u88 88),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4444,Z1114,Z1114⟩,⟨Z1860,Z5508,Z1860,Z1860⟩,⟨Z2662,(R (R Z7636 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u39 Z310 39),Z3633,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1346,Z4822,Z1346,Z1346⟩,⟨Z2180,(R (R Z6736 u24 24) u88 88),Z2180,Z2180⟩,⟨Z2815,(R (R Z7767 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z536 u12 12),Z3857,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1457,(R (R Z4973 u12 12) u76 76),Z1457,Z1457⟩,⟨(R u45 Z2303 45),Z6908,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2988⟩,⟨⟨Z932,(R (R Z4076 u12 12) u76 76),Z932,Z932⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5212,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z7275,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z4565,Z1160,Z1160⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5593,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2679,(R (R Z7657 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨Z347,Z3707,Z347,Z347⟩,⟨Z1370,Z4898,Z1370,Z1370⟩,⟨Z2212,(R (R Z6806 u24 24) u88 88),Z2212,Z2212⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7829 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3880,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z7017,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3008⟩,⟨⟨Z971,(R (R Z4101 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1734 u38 38),Z5300,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2549 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3182 u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,(R (R Z4106 u12 12) u76 76),Z985,Z985⟩,⟨(R u102 Z1750 102),Z5317,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2554 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z154,Z3495,Z154,Z154⟩,⟨(R Z1171 u24 24),Z4662,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1968 102),Z5611,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2708 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3722,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1381,(R (R Z4922 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2223,(R (R Z6819 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u104 Z2872 104),(R (R Z7847 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3885,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3016⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3261 u125 125) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z4206,Z1017,Z1017⟩,⟨(R Z1813 u103 103),Z5399,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3542,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1267 29),(R (R Z4735 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5705,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u102 Z2768 102),(R (R Z7696 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z4940 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2243,Z6844,Z2243,Z2243⟩,Z2947⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4024,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1553,(R (R Z5018 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1065,Z4344,Z1065,Z1065⟩,⟨(R Z1844 u40 40),Z5466,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2635,(R (R Z7587 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u102 Z277 102),Z3595,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1327,Z4780,Z1327,Z1327⟩,⟨Z2157,Z5846,Z2157,Z2157⟩,⟨Z2791,Z7738,Z2791,Z2791⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3829,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1437 u12 12),(R (R Z4960 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2280,Z6875,Z2280,Z2280⟩,Z2973⟩,⟨⟨Z908,(R (R Z4064 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3060⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3451,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),Z4488,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1868,Z5568,Z1868,Z1868⟩,⟨Z2667,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u39 Z318 39),Z3644,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1353,Z4831,Z1353,Z1353⟩,⟨Z2186,(R (R Z6763 u64 64) u128 128),Z2186,Z2186⟩,⟨Z2828,Z7779,Z2828,Z2828⟩⟩,⟨⟨Z555,Z3863,Z555,Z555⟩,⟨(R Z1465 u76 76),(R (R Z4978 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2315 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2993⟩,⟨⟨Z953,(R (R Z4081 u12 12) u76 76),Z953,Z953⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z7307,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3207 u125 125) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z4111 u12 12) u76 76),Z991,Z991⟩,⟨(R u102 Z1757 102),Z5326,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2558 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3503,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1186,Z4682,Z1186,Z1186⟩,⟨(R u39 Z1997 39),Z5641,(R u39 Z1997 39),(R u39 Z1997 39)⟩,⟨(R Z2731 u125 125),(R (R Z7673 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3732,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1388,(R (R Z4926 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2230,(R (R Z6824 u24 24) u88 88),Z2230,Z2230⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z756 80),(R (R Z3974 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5002 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2385 45),(R (R Z7111 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z4247,Z1025,Z1025⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,Z5716,Z2107,Z2107⟩,⟨(R u102 Z2772 102),(R (R Z7704 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z455 u77 77),Z3773,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R (R Z4946 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2248,Z6850,Z2248,Z2248⟩,Z2953⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4038,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7174,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4362,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1849 104),Z5493,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2647,(R (R Z7617 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),Z3615,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1335,Z4795,Z1335,Z1335⟩,⟨Z2165,Z5865,Z2165,Z2165⟩,⟨(R u39 Z2795 39),Z7750,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z524,Z3835,Z524,Z524⟩,⟨Z1443,(R (R Z4964 u12 12) u76 76),Z1443,Z1443⟩,⟨(R Z2292 u76 76),(R (R Z6883 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z2979⟩,⟨⟨Z923,(R (R Z4069 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1595 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z4507,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5577,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2671,(R (R Z7647 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z328,Z3656,Z328,Z328⟩,⟨Z1357,Z4847,Z1357,Z1357⟩,⟨Z2197,Z6795,Z2197,Z2197⟩,⟨(R Z2836 u103 103),(R (R Z7790 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),Z3873,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6973 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z2997⟩,⟨⟨Z959,(R (R Z4094 u12 12) u76 76),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5252,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3232 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R (R Z4115 u12 12) u76 76),Z998,Z998⟩,⟨(R u39 Z1782 39),Z5359,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2577 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z179,Z3517,Z179,Z179⟩,⟨(R Z1195 u88 88),Z4708,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5651,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2745,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3741,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1393,(R (R Z4932 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2235,Z6830,Z2235,Z2235⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z776 u77 77),Z3984,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5008 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2395 45),(R (R Z7116 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3029⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),Z4252,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,Z5424,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨Z1304,(R (R Z4745 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5775,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u102 Z2776 102),(R (R Z7726 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u14 Z476 14),Z3794,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1417,(R (R Z4950 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2256,(R (R Z6855 u64 64) u128 128),Z2256,Z2256⟩,Z2962⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4046,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7185,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3048⟩⟩,⟨⟨⟨Z88,Z3392,Z88,Z88⟩,⟨Z1101,Z4414,Z1101,Z1101⟩,⟨(R u104 Z1855 104),Z5501,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2652,(R (R Z7631 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u39 Z307 39),Z3619,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1343,Z4813,Z1343,Z1343⟩,⟨Z2176,Z6714,Z2176,Z2176⟩,⟨(R u39 Z2804 39),(R (R Z7758 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z531,Z3848,Z531,Z531⟩,⟨Z1450,(R (R Z4968 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 Z2298 45),Z6904,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2985⟩,⟨⟨Z929,(R (R Z4073 u12 12) u76 76),Z929,Z929⟩,⟨(R (R Z1628 u24 24) u64 64),Z5196,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z7254,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z4528,Z1146,Z1146⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5581,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2676,(R (R Z7653 u24 24) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z334,Z3684,Z334,Z334⟩,⟨Z1362,Z4887,Z1362,Z1362⟩,⟨Z2209,Z6802,Z2209,Z2209⟩,⟨Z2840,Z7820,Z2840,Z2840⟩⟩,⟨⟨(R Z563 u76 76),Z3877,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4988 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3003⟩,⟨⟨Z968,(R (R Z4098 u12 12) u76 76),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5275,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3237 u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4119 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z7526,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3531,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1199 u88 88),Z4726,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5697,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2759 u38 38),Z7688,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3760,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1400,(R (R Z4936 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z823 80),Z3998,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1531 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,Z4288,Z1042,Z1042⟩,⟨Z1833,Z5448,Z1833,Z1833⟩,⟨Z2626,(R (R Z7572 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z261 14),Z3582,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1317,(R (R Z4749 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2150,Z5787,Z2150,Z2150⟩,⟨(R u102 Z2780 102),Z7734,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,⟨Z1424,(R (R Z4954 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2270,Z6866,Z2270,Z2270⟩,Z2968⟩,⟨⟨Z894,(R (R Z4056 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1581 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z7212,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3052⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4446,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1861 104),Z5509,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2663,(R (R Z7637 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z314,Z3637,Z314,Z314⟩,⟨Z1347,Z4823,Z1347,Z1347⟩,⟨Z2182,Z6744,Z2182,Z2182⟩,⟨Z2817,(R (R Z7768 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R Z537 u12 12),Z3858,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1460 u76 76),(R (R Z4974 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2306 45),Z6910,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2989⟩,⟨⟨Z933,(R (R Z4077 u12 12) u76 76),Z933,Z933⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5216,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z4567,Z1161,Z1161⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5596,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2680,(R (R Z7658 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z348 u103 103),Z3715,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1374,Z4900,Z1374,Z1374⟩,⟨Z2215,Z6813,Z2215,Z2215⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7831 u64 64) u128 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3881,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1493 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3009⟩,⟨⟨Z979,(R (R Z4102 u12 12) u76 76),Z979,Z979⟩,⟨(R Z1735 u38 38),Z5302,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3183 u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R (R Z4107 u12 12) u76 76),Z986,Z986⟩,⟨(R u102 Z1751 102),Z5320,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2555 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z160,Z3498,Z160,Z160⟩,⟨(R Z1172 u24 24),Z4663,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1975 102),Z5615,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2714 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3725,Z353,Z353⟩,⟨Z1382,(R (R Z4923 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2224,(R (R Z6820 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u104 Z2878 104),(R (R Z7848 u64 64) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3886,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4999 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2382,(R (R Z7095 u24 24) u88 88),Z2382,Z2382⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3263 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z4227,Z1018,Z1018⟩,⟨(R Z1814 u103 103),Z5404,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2600,Z7547,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z195 1),Z3543,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1273 29),(R (R Z4736 u12 12) u76 76),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨Z2769,Z7699,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z4941 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2244,Z6845,Z2244,Z2244⟩,Z2949⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4026,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4346,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1845 104),Z5469,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2639,(R (R Z7596 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u102 Z283 102),Z3596,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1328,Z4783,Z1328,Z1328⟩,⟨Z2158,Z5849,Z2158,Z2158⟩,⟨Z2792,(R (R Z7740 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z509 u76 76),Z3830,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1439 u12 12),(R (R Z4961 u12 12) u76 76),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2282,(R (R Z6877 u64 64) u128 128),Z2282,Z2282⟩,Z2975⟩,⟨⟨Z920,(R (R Z4065 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1592 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3061⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,Z4490,Z1127,Z1127⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2668,(R (R Z7643 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u39 Z319 39),Z3645,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1354,Z4836,Z1354,Z1354⟩,⟨Z2187,Z6774,Z2187,Z2187⟩,⟨Z2831,(R (R Z7781 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z556,Z3864,Z556,Z556⟩,⟨(R u29 Z1468 29),(R (R Z4979 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6960,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2994⟩,⟨⟨Z954,(R (R Z4082 u12 12) u76 76),Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5231,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z7308 u24 24) u88 88),Z2522,Z2522⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3208 u125 125) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z4112 u12 12) u76 76),Z992,Z992⟩,⟨Z1762,Z5342,Z1762,Z1762⟩,⟨Z2574,(R (R Z7503 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z166 u12 12),Z3505,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1187,Z4686,Z1187,Z1187⟩,⟨(R (R u39 Z1998 39) u40 40),Z5644,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2734,(R (R Z7675 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3733,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1390,(R (R Z4927 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2231,(R (R Z6826 u24 24) u88 88),Z2231,Z2231⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z757 80),(R (R Z3975 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3024⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z4248,Z1030,Z1030⟩,⟨Z1820,Z5412,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3570,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2773,Z7715,Z2773,Z2773⟩⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,⟨Z1413,(R (R Z4947 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2250,Z6851,Z2250,Z2250⟩,Z2958⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7175,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z4366,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1850 104),Z5498,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2648,Z7618,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z292 102),Z3616,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1336,Z4798,Z1336,Z1336⟩,⟨Z2170,Z5866,Z2170,Z2170⟩,⟨Z2796,Z7751,Z2796,Z2796⟩⟩,⟨⟨Z525,Z3840,Z525,Z525⟩,⟨Z1444,(R (R Z4965 u12 12) u76 76),Z1444,Z1444⟩,⟨(R Z2293 u76 76),Z6884,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2982⟩,⟨⟨Z924,(R (R Z4070 u12 12) u76 76),Z924,Z924⟩,⟨Z1604,(R (R Z5054 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z4510,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5578,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2672,(R (R Z7649 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z329,Z3680,Z329,Z329⟩,⟨Z1358,Z4861,Z1358,Z1358⟩,⟨Z2198,Z6797,Z2198,Z2198⟩,⟨(R Z2837 u103 103),(R (R Z7793 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),Z3874,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2998⟩,⟨⟨Z960,(R (R Z4095 u12 12) u76 76),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5253,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3233 u61 61) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z4116 u12 12) u76 76),Z999,Z999⟩,⟨(R u39 Z1783 39),Z5363,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z183,Z3524,Z183,Z183⟩,⟨(R Z1196 u88 88),Z4714,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5653,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2747,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2747,Z2747⟩⟩,⟨⟨(R u80 Z390 80),Z3756,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1394,(R (R Z4933 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2236,Z6833,Z2236,Z2236⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z811 80),Z3990,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1527 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3030⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4254,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3577,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1307,(R (R Z4746 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5779,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u102 Z2777 102),(R (R Z7729 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u14 Z477 14),Z3799,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1418,(R (R Z4951 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2259,Z6863,Z2259,Z2259⟩,Z2963⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4047,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z7186,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3393,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,Z4416,Z1102,Z1102⟩,⟨(R u104 Z1856 104),Z5502,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2659,(R (R Z7633 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨Z308,Z3620,Z308,Z308⟩,⟨Z1344,Z4814,Z1344,Z1344⟩,⟨Z2177,(R (R Z6719 u24 24) u88 88),Z2177,Z2177⟩,⟨(R u39 Z2806 39),Z7760,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,⟨Z1452,(R (R Z4969 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u45 Z2299 45),(R (R Z6905 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2986⟩,⟨⟨Z930,(R (R Z4074 u12 12) u76 76),Z930,Z930⟩,⟨(R (R Z1629 u16 16) u64 64),Z5204,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4548,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1957 102),Z5585,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2677,(R (R Z7654 u24 24) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z340,Z3688,Z340,Z340⟩,⟨Z1368,Z4888,Z1368,Z1368⟩,⟨Z2210,Z6803,Z2210,Z2210⟩,⟨Z2841,(R (R Z7822 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3878,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3005⟩,⟨⟨Z969,(R (R Z4099 u12 12) u76 76),Z969,Z969⟩,⟨Z1712,Z5292,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R (R Z7336 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3258 u125 125) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R (R Z4120 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z3536,Z190,Z190⟩,⟨Z1200,Z4730,Z1200,Z1200⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5699,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2762,Z7691,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R (R Z4937 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2240,Z6841,Z2240,Z2240⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4002,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3034⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4318,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5449,Z1834,Z1834⟩,⟨Z2628,(R (R Z7573 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z264 14),Z3589,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1321,(R (R Z4750 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,⟨Z2782,Z7735,Z2782,Z2782⟩⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,⟨Z1426,(R (R Z4955 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2271,(R (R Z6868 u64 64) u128 128),Z2271,Z2271⟩,Z2969⟩,⟨⟨Z895,(R (R Z4058 u12 12) u76 76),Z895,Z895⟩,⟨(R u93 Z1582 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z7216,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3054⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4458,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1862 104),Z5527,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2664,(R (R Z7638 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u39 Z315 39),Z3639,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1348,Z4824,Z1348,Z1348⟩,⟨Z2183,(R (R Z6747 u64 64) u128 128),Z2183,Z2183⟩,⟨Z2818,Z7776,Z2818,Z2818⟩⟩,⟨⟨Z550,Z3859,Z550,Z550⟩,⟨(R Z1462 u76 76),(R (R Z4975 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6920 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z2990⟩,⟨⟨Z934,(R (R Z4078 u12 12) u76 76),Z934,Z934⟩,⟨(R u80 Z1638 80),Z5217,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2518 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3080⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨Z1167,Z4658,Z1167,Z1167⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5598,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2681,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z349 u103 103),Z3716,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1375,Z4901,Z1375,Z1375⟩,⟨Z2219,Z6814,Z2219,Z2219⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7832 u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z724,Z3882,Z724,Z724⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z4995 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2358 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3011⟩,⟨⟨Z980,(R (R Z4103 u12 12) u76 76),Z980,Z980⟩,⟨Z1736,Z5303,Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3179 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3205 u125 125) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z988,(R (R Z4108 u12 12) u76 76),Z988,Z988⟩,⟨(R u102 Z1755 102),Z5321,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2556 113),Z7496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3500,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1173 u24 24),Z4666,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1990 39),Z5616,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2719 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3726,Z354,Z354⟩,⟨Z1383,(R (R Z4924 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2225,(R (R Z6822 u24 24) u88 88),Z2225,Z2225⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7850 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z3899 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1504 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3019⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z4231,Z1019,Z1019⟩,⟨Z1815,Z5408,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3563,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5713,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u102 Z2770 102),Z7700,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z4942 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2245,(R (R Z6847 u64 64) u128 128),Z2245,Z2245⟩,Z2950⟩,⟨⟨Z830,Z4034,Z830,Z830⟩,⟨(R u29 Z1555 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z7169 u64 64) u128 128),Z2435,Z2435⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4350,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨Z2645,(R (R Z7604 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z1329,Z4785,Z1329,Z1329⟩,⟨Z2159,Z5851,Z2159,Z2159⟩,⟨(R u39 Z2793 39),Z7748,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3832,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1440,(R (R Z4962 u12 12) u76 76),Z1440,Z1440⟩,⟨(R Z2290 u76 76),(R (R Z6880 u64 64) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2976⟩,⟨⟨Z921,(R (R Z4066 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1593 93),(R (R Z5051 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3062⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5571,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2669,(R (R Z7645 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u39 Z320 39),Z3649,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1355,Z4842,Z1355,Z1355⟩,⟨Z2188,(R (R Z6778 u64 64) u128 128),Z2188,Z2188⟩,⟨(R Z2834 u103 103),(R (R Z7786 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,⟨(R u29 Z1470 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z6971 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2995⟩,⟨⟨Z955,(R (R Z4083 u12 12) u76 76),Z955,Z955⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5232,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z7317,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3209 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z4113 u12 12) u76 76),Z993,Z993⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨Z2575,(R (R Z7505 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z167 u12 12),Z3506,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1190,Z4690,Z1190,Z1190⟩,⟨(R (R u39 Z1999 39) u40 40),Z5645,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2736,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u80 Z381 80),Z3735,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1391,(R (R Z4930 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2232,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2232,Z2232⟩,(R u49 Z2907 49)⟩,⟨⟨(R u80 Z758 80),(R (R Z3976 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5006 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7113 u24 24) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z4250,Z1035,Z1035⟩,⟨Z1821,Z5414,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5770,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u102 Z2774 102),(R (R Z7717 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u14 Z465 14),Z3792,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1414,(R (R Z4948 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2253,Z6852,Z2253,Z2253⟩,Z2959⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4043,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7176 u24 24) u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z4374,Z1091,Z1091⟩,⟨(R u104 Z1851 104),Z5499,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2650,(R (R Z7622 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R Z294 u78 78),Z3617,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,Z4808,Z1337,Z1337⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨(R u39 Z2797 39),(R (R Z7753 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z529,Z3843,Z529,Z529⟩,⟨Z1446,(R (R Z4966 u12 12) u76 76),Z1446,Z1446⟩,⟨(R Z2294 u76 76),Z6890,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2983⟩,⟨⟨Z926,(R (R Z4071 u12 12) u76 76),Z926,Z926⟩,⟨Z1606,(R (R Z5055 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3072⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z4513,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5579,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2674,(R (R Z7650 u24 24) u88 88),Z2674,Z2674⟩⟩,⟨⟨Z331,Z3682,Z331,Z331⟩,⟨Z1359,Z4866,Z1359,Z1359⟩,⟨Z2199,Z6799,Z2199,Z2199⟩,⟨(R Z2838 u103 103),(R (R Z7795 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3875,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4986 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2332 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z2999⟩,⟨⟨Z962,(R (R Z4096 u12 12) u76 76),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z4117 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u39 Z1784 39),Z5375,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2579 49),Z7513,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3527,Z186,Z186⟩,⟨(R Z1197 u88 88),Z4722,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5660,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2749,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u104 Z392 104),Z3758,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1395,(R (R Z4934 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2237,Z6834,Z2237,Z2237⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z812 80),Z3994,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1528 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7127 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3031⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z4266,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,Z5437,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3579,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1310,(R (R Z4747 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2133,Z5780,Z2133,Z2133⟩,⟨Z2778,(R (R Z7731 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z478 14),Z3811,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1420,(R (R Z4952 u12 12) u76 76),Z1420,Z1420⟩,⟨(R Z2265 u12 12),Z6864,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2964⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4054 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z7202,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3050⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3395,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1105,Z4442,Z1105,Z1105⟩,⟨(R u104 Z1857 104),Z5506,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2661,(R (R Z7634 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u39 Z309 39),Z3632,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1345,Z4819,Z1345,Z1345⟩,⟨Z2179,(R (R Z6730 u64 64) u128 128),Z2179,Z2179⟩,⟨(R u39 Z2807 39),(R (R Z7762 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z535 u12 12),Z3855,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1454,(R (R Z4972 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u45 Z2302 45),Z6907,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2987⟩,⟨⟨Z931,(R (R Z4075 u12 12) u76 76),Z931,Z931⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5207,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z7273,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z4563,Z1148,Z1148⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5588,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2678,(R (R Z7655 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z343,Z3706,Z343,Z343⟩,⟨Z1369,Z4894,Z1369,Z1369⟩,⟨Z2211,(R (R Z6805 u64 64) u128 128),Z2211,Z2211⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7826 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3879,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7008 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3006⟩,⟨⟨Z970,(R (R Z4100 u12 12) u76 76),Z970,Z970⟩,⟨Z1727,Z5293,Z1727,Z1727⟩,⟨(R u49 Z2532 49),(R (R Z7338 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3259 u125 125) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u24 24),Z4198,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z7534,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3538,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5700,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2763 102),Z7692,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z4938 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2241,Z6842,Z2241,Z2241⟩,(R Z2942 u125 125)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4009,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z7153,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),Z4322,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,Z5452,Z1838,Z1838⟩,⟨Z2633,(R (R Z7576 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R Z270 u38 38),Z3591,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1322,Z4770,Z1322,Z1322⟩,⟨Z2152,Z5844,Z2152,Z2152⟩,⟨Z2787,Z7736,Z2787,Z2787⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3826,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1428,(R (R Z4956 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2274,Z6869,Z2274,Z2274⟩,Z2970⟩,⟨⟨Z906,(R (R Z4060 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1583 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),Z7224,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3055⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4462,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1863 104),Z5531,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2665,(R (R Z7640 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u39 Z316 39),Z3641,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1349,Z4825,Z1349,Z1349⟩,⟨Z2184,(R (R Z6752 u24 24) u88 88),Z2184,Z2184⟩,⟨Z2820,Z7777,Z2820,Z2820⟩⟩,⟨⟨Z551,Z3860,Z551,Z551⟩,⟨(R Z1463 u76 76),(R (R Z4976 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2313 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2991⟩,⟨⟨Z936,(R (R Z4079 u12 12) u76 76),Z936,Z936⟩,⟨(R u80 Z1644 80),Z5224,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2519 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3082⟩⟩,⟨⟨⟨Z147,Z3491,Z147,Z147⟩,⟨(R Z1169 u24 24),Z4659,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5603,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2682 49),(R (R Z7667 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3718,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1376,Z4902,Z1376,Z1376⟩,⟨Z2220,(R (R Z6817 u64 64) u128 128),Z2220,Z2220⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7841 u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3883,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,(R (R Z4996 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7056 u24 24) u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3012⟩,⟨⟨Z983,(R (R Z4104 u12 12) u76 76),Z983,Z983⟩,⟨(R Z1737 u38 38),Z5304,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2552 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
