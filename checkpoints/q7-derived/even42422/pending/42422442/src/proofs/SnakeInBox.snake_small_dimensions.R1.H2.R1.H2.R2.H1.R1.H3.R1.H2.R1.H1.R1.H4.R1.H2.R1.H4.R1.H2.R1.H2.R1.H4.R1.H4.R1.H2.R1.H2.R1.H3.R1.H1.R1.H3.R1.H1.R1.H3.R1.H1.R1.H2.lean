import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23953 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 109963377180726) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 127557308317776) (lf 123709085556937) (lf 123709085556937)) (lf 16175177961)) (node (node (lf 13624270987) (lf 14227767363) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 7379481350381815316524) (lf 12953526455) (lf 12953526455)) (lf 1827027) (lf 140204310323415)) (node (node (lf 118209782145159) (lf 1144000075715018768) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581241) (lf 101164197019656) (lf 1581241) (lf 1581241)) (lf 8929278100447367282850) (lf 3293449)) (node (node (lf 15637880969) (lf 7084324429206577840156) (lf 15637880969) (lf 15637880969)) (node (lf 7181295691) (lf 82473304375316) (lf 7181295691) (lf 7181295691)) (lf 1071986469458493610) (lf 3211591))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 134702591025301) (lf 136352327729216) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 134156257230956) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 918820095354028164) (lf 16912449603) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548467) (lf 9371846805035894243374) (lf 1548467) (lf 1548467)) (lf 15101305037) (lf 1693419988264484920)) (node (node (lf 1279055281468375052) (lf 900814488306286608) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8412670172896167502018) (lf 81373255860236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3391773)) (node (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 9076626829067826954262) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091621) (lf 3539279))) (node (node (node (lf 13221666949) (lf 123156241842192) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957911) (lf 131955086458956) (lf 101717107957911) (lf 101717107957911)) (lf 9003002017000365523092) (lf 139104664330421)) (node (node (lf 1224988445433233416) (lf 864790088998453300) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389107741) (lf 1144013269854961716) (lf 8389107741) (lf 8389107741)) (lf 15101321431) (lf 14020088509751603462204)) (node (node (lf 1368227) (lf 1144014369366392848) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 7305586271203111387150) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781927) (lf 3375405)) (node (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 114360350015526) (lf 61028331806735) (lf 61028331806735)) (lf 62129856929839) (lf 3440987))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135804116066455) (lf 69826975162455)) (node (node (lf 99516339626131) (lf 954875276826345539) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 1080981565829988430) (lf 8523341871) (lf 8523341871)) (lf 843843) (lf 140204243271870)) (node (node (lf 12282355879) (lf 1144052852273938448) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 108861181181966) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388489) (lf 3391803)) (node (node (lf 1974447) (lf 131953073193006) (lf 1974447) (lf 1974447)) (node (lf 44535523123217) (lf 127555697705016) (lf 44535523123217) (lf 44535523123217)) (lf 1080995317913796782) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 131955422757064) (lf 135253889826896) (lf 131955422757064) (lf 131955422757064)) (lf 16577896691)) (node (node (lf 24740152582155) (lf 15033720928) (lf 24740152582155) (lf 24740152582155)) (node (lf 136902151184565) (lf 7527172396562072010796) (lf 136902151184565) (lf 136902151184565)) (lf 1810525) (lf 9372063017957968363734)) (node (node (lf 963870385950048390) (lf 12214255632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 108860778528776) (lf 680003) (lf 680003)) (lf 7315693605) (lf 3244303)) (node (node (lf 3020251147) (lf 9371720694350722990108) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 107762072190996) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129722662989) (lf 3424585))) (node (node (node (lf 2483134469) (lf 548880) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 13422411848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1998964) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 136905641320661)) (node (node (lf 918828892453707908) (lf 17047249022) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (lf 16980353237) (lf 136905775456441)) (node (node (lf 10537312397) (lf 1144008871808172048) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172895966150788) (lf 101164465455116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927751) (lf 3522845)) (node (node (lf 11068532857727317475340) (lf 963856087936253980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 114359276273686) (lf 130306155323533) (lf 130306155323533)) (lf 132507057627309) (lf 3391829))) (node (node (node (lf 4764803079) (lf 138546787147792) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669463) (lf 14227767374) (lf 135802102669463) (lf 135802102669463)) (lf 65426780905495) (lf 9298276040563618382004)) (node (node (lf 1225023080250834952) (lf 1116992774085738550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (lf 1843297) (lf 139104597278908)) (node (node (lf 10773348923200854310916) (lf 1080973869248479248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 82472901722126) (lf 40136939708425) (lf 40136939708425)) (lf 66528037642341) (lf 3506477)) (node (node (lf 11142328850567594819598) (lf 136350985551916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465414) (lf 107764488110136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856700463) (lf 3408225))) (node (node (node (lf 1140924423) (lf 13087719478) (lf 1140924423) (lf 1140924423)) (node (lf 3825655861) (lf 138552827412566) (lf 3825655861) (lf 3825655861)) (lf 1108003719927611542) (lf 140204444672243)) (node (node (lf 117108525670533) (lf 138546787237955) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325175) (lf 9372026971011221946454) (lf 17114325175) (lf 17114325175)) (lf 1990885) (lf 3162371)) (node (node (lf 1368229) (lf 100066027552796) (lf 1368229) (lf 1368229)) (node (lf 128107132035269) (lf 9002947934765865107470) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803273) (lf 3408193)) (node (node (lf 16174817453) (lf 105565196386356) (lf 16174817453) (lf 16174817453)) (node (lf 62127843418185) (lf 135252279214136) (lf 62127843418185) (lf 62127843418185)) (lf 1974385) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 138550679928886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 9003083079038570184784) (lf 5839167571) (lf 5839167571)) (lf 16577880243)) (node (node (lf 42334217707533) (lf 16107462768) (lf 42334217707533) (lf 42334217707533)) (node (lf 516157) (lf 9150503889449974857772) (lf 516157) (lf 516157)) (lf 6510321693) (lf 9372063017957162926262)) (node (node (lf 3825393673) (lf 638992) (lf 3825393673) (lf 3825393673)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (lf 16443580645) (lf 3490065)) (node (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 134150351650836) (lf 59928551661581) (lf 59928551661581)) (lf 62129722466349) (lf 3440973))) (node (node (node (lf 4630814725) (lf 105564055535632) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 135255500439656) (lf 134704470319253) (lf 134704470319253)) (lf 139104933028069)) (node (node (lf 9597698182) (lf 864785697394393132) (lf 9597698182) (lf 9597698182)) (node (lf 4362575917) (lf 9371909855430677545006) (lf 4362575917) (lf 4362575917)) (lf 16980353181) (lf 136905708437688)) (node (node (lf 15101075613) (lf 1144009971319816208) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 1146892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6912794663) (lf 3260709)) (node (node (lf 15906218155) (lf 9372026939125384740892) (lf 15906218155) (lf 15906218155)) (node (lf 8117504253868195217548) (lf 1228822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167116) (lf 3359063))) (node (node (node (lf 4764917767) (lf 864780749122306076) (lf 4764917767) (lf 4764917767)) (node (lf 105015642742935) (lf 16643981390) (lf 105015642742935) (lf 105015642742935)) (lf 12618104419007622332438) (lf 2023543)) (node (node (lf 12013723795) (lf 963875879145463872) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 1144024264971239496) (lf 16980091053) (lf 16980091053)) (lf 1585320401457348688) (lf 69826975227967)) (node (node (lf 15369412773) (lf 1144026463994478608) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 7305658328797149446158) (lf 57729796874309) (lf 57729796874309)) (lf 13282196222757368004680) (lf 3506479)) (node (node (lf 12819226767) (lf 100067235512366) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644900102929432590) (lf 8707800052675719594040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438094895) (lf 3514795))) (node (node (node (lf 13490004103) (lf 13423108168) (lf 13490004103) (lf 13490004103)) (node (lf 8120639543) (lf 138553498501216) (lf 8120639543) (lf 8120639543)) (lf 761931) (lf 140204444672215)) (node (node (lf 954862087519248530) (lf 1135023662652096579) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1441187619047702584) (lf 6051171642093026263048) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990887) (lf 3293443)) (node (node (lf 1515685) (lf 10469621788) (lf 1515685) (lf 1515685)) (node (lf 936859236700815496) (lf 130851414065166) (lf 936859236700815496) (lf 936859236700815496)) (lf 9150666052579048063176) (lf 3522881)) (node (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 114362363281476) (lf 62127843418129) (lf 62127843418129)) (lf 62129722695761) (lf 3457393)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 134702591025331) (lf 12885540928) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 130857453863016) (lf 14295916691) (lf 14295916691)) (lf 68727597867093)) (node (node (lf 112710479093899) (lf 16643981379) (lf 112710479093899) (lf 112710479093899)) (node (lf 516139) (lf 7896026214343152943150) (lf 516139) (lf 516139)) (lf 8389369933) (lf 66528440393785)) (node (node (lf 153935386165268) (lf 16107044880) (lf 153935386165268) (lf 153935386165268)) (node (lf 117111747322053) (lf 78074720927756) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3424537)) (node (node (lf 15772016811) (lf 7896026204447548293148) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 130851816718356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101) (lf 3359055))) (node (node (node (lf 10000375941) (lf 5235040272) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 13690847308) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 135255903092846) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905641205941)) (node (node (lf 9346855575561) (lf 1135001675037114412) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 7896026217641687826484) (lf 4094074909) (lf 4094074909)) (lf 8523620447) (lf 1711436585663037532)) (node (node (lf 303139) (lf 864791188308672528) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 7305577264003856629774) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577847527) (lf 3227943)) (node (node (lf 15906349229) (lf 105564659515436) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 114360215797796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298226494919463764140) (lf 3490135))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 123159530176596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804116164759) (lf 69827109511223)) (node (node (lf 3557007381) (lf 1135012667535679552) (lf 3557007381) (lf 3557007381)) (node (lf 4362592303) (lf 1144026463994495052) (lf 4362592303) (lf 4362592303)) (lf 15101305041) (lf 1720444884026638398)) (node (node (lf 56628540203047) (lf 1117009263874179088) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101424440460528091144) (lf 8560117990604973473806) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 136904835915977) (lf 3522869)) (node (node (lf 1433773) (lf 11677581358) (lf 1433773) (lf 1433773)) (node (lf 62127843434573) (lf 130854232637496) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485231) (lf 3309923))) (node (node (node (lf 9597722763) (lf 1335374) (lf 9597722763) (lf 9597722763)) (node (lf 8120705081) (lf 139654083887216) (lf 8120705081) (lf 8120705081)) (lf 1558297154291384394) (lf 136905775308983)) (node (node (lf 5838659603) (lf 10469212176) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028280) (lf 81372987424776) (lf 175926223028280) (lf 175926223028280)) (lf 1925315) (lf 3482023)) (node (node (lf 15637717129) (lf 131951865233436) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 130851414065166) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726059) (lf 3227973)) (node (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 114362497499206) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107241) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 8929043885775664726162) (lf 112162400469046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178579145) (lf 129756331606096) (lf 132505178579145) (lf 132505178579145)) (lf 16175177937)) (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (node (lf 136902151184567) (lf 7527082324569524437036) (lf 136902151184567) (lf 136902151184567)) (lf 1827019) (lf 140204310323383)) (node (node (lf 100065692762246) (lf 11543085072) (lf 100065692762246) (lf 100065692762246)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (lf 1876069) (lf 3326217)) (node (node (lf 1044936279761125512) (lf 7379472334386467536924) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 9002758786880050085908) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3293511))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460757) (lf 138551351017536) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879364) (lf 1933420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 112434528969722038816768052)) (node (node (lf 918828891447050372) (lf 16913031292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (lf 16980386013) (lf 1693419988130267192)) (node (node (lf 1279072873654419468) (lf 94563234840592) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7822338331541218279556) (lf 82472767504396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449944167) (lf 3440925)) (node (node (lf 59926403964965) (lf 7896125283639350624284) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 101165136543766) (lf 130305886871693) (lf 130305886871693)) (lf 132507057823949) (lf 3178833))) (node (node (node (lf 13221798021) (lf 131948912074768) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669491) (lf 136353133035596) (lf 135802102669491) (lf 135802102669491)) (lf 1098999269653250196) (lf 134705544077493)) (node (node (lf 10035389073414974177288) (lf 954870335466537012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953559221) (lf 9150548929844295155764) (lf 12953559221) (lf 12953559221)) (lf 17114603743) (lf 139104664527037)) (node (node (lf 1400995) (lf 1116998268757737488) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 82472901722126) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3391789)) (node (node (lf 11142328850567594852390) (lf 117659287601196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028197556239) (lf 114360350015526) (lf 61028197556239) (lf 61028197556239)) (lf 62129856897071) (lf 3473755))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108007568553951430) (lf 69826975031351)) (node (node (lf 117108525670547) (lf 1080976073842098252) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575607) (lf 1144031961552699470) (lf 12953575607) (lf 12953575607)) (lf 106994141370981130044981282) (lf 140204243140798)) (node (node (lf 12282290311) (lf 94568469331996) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 8560181040999756775438) (lf 128107132035271) (lf 128107132035271)) (lf 16175145189) (lf 3473723)) (node (node (lf 16174817455) (lf 136351119769646) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192783) (lf 129754720993336) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374702) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430988) (lf 1704016) (lf 131956429430988) (lf 131956429430988)) (lf 16443662547)) (node (node (lf 24740152582149) (lf 15033172035) (lf 24740152582149) (lf 24740152582149)) (node (lf 16711622837) (lf 8855337969871575646252) (lf 16711622837) (lf 16711622837)) (lf 6510321749) (lf 9372063017957968363702)) (node (node (lf 117659959222406) (lf 12885426192) (lf 117659959222406) (lf 117659959222406)) (node (lf 1614019) (lf 114358336749576) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3375377)) (node (node (lf 7181017131) (lf 783712102304301084) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 114359142055956) (lf 1679437) (lf 1679437)) (lf 62129722662957) (lf 3457353))) (node (node (node (lf 4630618117) (lf 1597456) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 116561655005256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 2015350) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905641320629)) (node (node (lf 43433863553039) (lf 810742501865848876) (lf 43433863553039) (lf 43433863553039)) (node (lf 104466222563498) (lf 1116988373153202222) (lf 104466222563498) (lf 104466222563498)) (lf 14832803997) (lf 136905641238713)) (node (node (lf 12684861589) (lf 95662746484752) (lf 12684861589) (lf 12684861589)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3178789)) (node (node (lf 11068532865973856059404) (lf 1080949679992717340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 8781587010278994346006) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605) (lf 3424597))) (node (node (node (lf 1543626759) (lf 139646432993296) (lf 1543626759) (lf 1543626759)) (node (lf 100617327796375) (lf 14362001486) (lf 100617327796375) (lf 100617327796375)) (lf 12618104422856248672326) (lf 9150688575524852891828)) (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 9150503894947532996662) (lf 12685058205) (lf 12685058205)) (lf 1585320401457348688) (lf 139104060407996)) (node (node (lf 10773348927598900822020) (lf 112155421147152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 8781388847497343172622) (lf 57729796874311) (lf 57729796874311)) (lf 66528037642313) (lf 3359023)) (node (node (lf 11745452199) (lf 138550008840236) (lf 11745452199) (lf 11745452199)) (node (lf 100948774286038799349235726) (lf 108863999754296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438324303) (lf 3440993))) (node (node (node (lf 1140924421) (lf 12886237248) (lf 1140924421) (lf 1140924421)) (node (lf 66524279136309) (lf 139652339056726) (lf 66524279136309) (lf 66524279136309)) (lf 1108007568553853078) (lf 136905775538391)) (node (node (lf 117110136348821) (lf 139646433083459) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (lf 1876163) (lf 3187075)) (node (node (lf 1515687) (lf 105563585773596) (lf 1515687) (lf 1515687)) (node (lf 114912455598217) (lf 114358739402766) (lf 114912455598217) (lf 114912455598217)) (lf 16712081641) (lf 3440961)) (node (node (lf 1974465) (lf 109963242962996) (lf 1974465) (lf 1974465)) (node (lf 44535388905489) (lf 108864805060676) (lf 44535388905489) (lf 44535388905489)) (lf 62129856946281) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 139650191573046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718215763) (lf 130855843250256) (lf 7718215763) (lf 7718215763)) (lf 1108019665060905138)) (node (node (lf 42334217805837) (lf 16107044931) (lf 42334217805837) (lf 42334217805837)) (node (lf 499763) (lf 9371864818334892130348) (lf 499763) (lf 499763)) (lf 6241820749) (lf 9372058511608756486326)) (node (node (lf 3825377289) (lf 14227767312) (lf 3825377289) (lf 3825377289)) (node (lf 1613893) (lf 1114120) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3522833)) (node (node (lf 11611234443) (lf 7527082315773431414812) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1212436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792233005) (lf 3457357))) (node (node (node (lf 9463472261) (lf 105557613084688) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 130857722298476) (lf 134705007206597) (lf 134705007206597)) (lf 139104933028053)) (node (node (lf 95667109314694) (lf 864785690951942188) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575901) (lf 9150666020136072118318) (lf 4362575901) (lf 4362575901)) (lf 1826911) (lf 136905708339384)) (node (node (lf 1573020) (lf 954862082686615568) (lf 1573020) (lf 1573020)) (node (lf 98531217821735768159698950) (lf 129751768203276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040927463) (lf 3326245)) (node (node (lf 130303739125901) (lf 95669054717996) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 127553416003606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007368016167084) (lf 3408215))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 4765048839) (lf 4765048839)) (node (lf 135802505322663) (lf 16912449614) (lf 135802505322663) (lf 135802505322663)) (lf 12618104422856248573974) (lf 69827109511283)) (node (node (lf 14161207443) (lf 1080969474624847936) (lf 14161207443) (lf 14161207443)) (node (lf 16980091037) (lf 9372026963314640552008) (lf 16980091037) (lf 16980091037)) (lf 193520556818512) (lf 1720444884563640414)) (node (node (lf 125906229502117) (lf 131948912164880) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 7305739393590442262542) (lf 44535120437257) (lf 44535120437257)) (lf 13282196226605860044872) (lf 3522863)) (node (node (lf 16040583343) (lf 105564793733166) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8781587028970692018232) (lf 1712209) (lf 1712209)) (lf 140203907735787) (lf 3539297))) (node (node (node (lf 13490004101) (lf 13422362691) (lf 13490004101) (lf 13490004101)) (node (lf 4362543157) (lf 139653010145376) (lf 4362543157) (lf 4362543157)) (lf 778323) (lf 140204444672183)) (node (node (lf 954862087049461892) (lf 1135023667417153620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 78074452492296) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892547) (lf 3350935)) (node (node (lf 1351817) (lf 116558702215196) (lf 1351817) (lf 1351817)) (node (lf 8560226109437932765320) (lf 1163278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13355938164705535279146) (lf 3547567)) (node (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 127556503011396) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662171728) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 134155988795496) (lf 16309215443) (lf 16309215443)) (lf 68727597867061)) (node (node (lf 112710479093893) (lf 16644595832) (lf 112710479093893) (lf 112710479093893)) (node (lf 417835) (lf 900815588220796974) (lf 417835) (lf 417835)) (lf 6241755165) (lf 66528440295481)) (node (node (lf 153935386165256) (lf 16643981328) (lf 153935386165256) (lf 153935386165256)) (node (lf 125907840344261) (lf 9002650696090946486284) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3490073)) (node (node (lf 15771984011) (lf 7527136358968959959068) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 9076897043945958047764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127639757) (lf 3408207))) (node (node (node (lf 11074117765) (lf 13086867472) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 116561923440716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 990909030104334484) (lf 136905641074869)) (node (node (lf 44531361898509) (lf 878300895061114926) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107765) (lf 7822320306140008218676) (lf 8389107765) (lf 8389107765)) (lf 6376054863) (lf 1711436585663037500)) (node (node (lf 319523) (lf 954863182198259728) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 7674512145478718750734) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040911047) (lf 3260711)) (node (node (lf 15906218125) (lf 109962706092076) (lf 15906218125) (lf 15906218125)) (node (lf 44535523139655) (lf 1343524) (lf 44535523139655) (lf 44535523139655)) (lf 9298240007367613317292) (lf 3539287))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 131955623329876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135804653068487) (lf 66528440279127)) (node (node (lf 5704491029) (lf 109956397858883) (lf 5704491029) (lf 5704491029)) (node (lf 8523358271) (lf 7896161338824648720460) (lf 8523358271) (lf 8523358271)) (lf 123709958095056) (lf 14093884494345342271550)) (node (node (lf 10847144912193109418018) (lf 1135023662652096528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754491495030974873608) (lf 101164599672846) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16712016103) (lf 3359031)) (node (node (lf 12953444525) (lf 116559910174766) (lf 12953444525) (lf 12953444525)) (node (lf 44535523155985) (lf 134152767569976) (lf 44535523155985) (lf 44535523155985)) (lf 140203773452463) (lf 3342691))) (node (node (node (lf 11476770955) (lf 639043) (lf 11476770955) (lf 11476770955)) (node (lf 106115288719541) (lf 138555109113976) (lf 106115288719541) (lf 106115288719541)) (lf 1827037) (lf 140204310421719)) (node (node (lf 5838921751) (lf 819740897712504848) (lf 5838921751) (lf 5838921751)) (node (lf 175926223011896) (lf 81372987424776) (lf 175926223011896) (lf 175926223011896)) (lf 1925283) (lf 3514795)) (node (node (lf 1515657) (lf 136349911810076) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 134149948997646) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3260741)) (node (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487368) (lf 127556637229126) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 132507192107217) (lf 3277175))))) (node (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 12214452278) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 130855843250256) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587536)) (node (node (lf 909820592747806859) (lf 14362001475) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16711622839) (lf 7896026213243641315372) (lf 16711622839) (lf 16711622839)) (lf 1728715) (lf 140204310192311)) (node (node (lf 117657878806662) (lf 11677319184) (lf 117657878806662) (lf 117657878806662)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 7047258181) (lf 3195149)) (node (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9002839851673342902292) (lf 13758980235) (lf 13758980235)) (lf 62129722712141) (lf 3375433))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 139650862661696) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 1949806) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 112434676543674628493180980)) (node (node (lf 918828892453707914) (lf 17046986878) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564851) (lf 9150503890549486485550) (lf 1564851) (lf 1564851)) (lf 15101304989) (lf 136905775554793)) (node (node (lf 1279072875734867988) (lf 1116987273641295888) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8412634141899923931268) (lf 8707538819708075819020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 3473693)) (node (node (lf 59926403915789) (lf 9150503880653881835548) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 108861718052886) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091597) (lf 3244369))) (node (node (node (lf 1105927) (lf 131954482479120) (lf 1105927) (lf 1105927)) (node (lf 105015777091735) (lf 138552156323916) (lf 105015777091735) (lf 105015777091735)) (lf 1761367) (lf 9298276040563618513108)) (node (node (lf 1225023080250851340) (lf 1116999922052169780) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953559197) (lf 9371909858729212428340) (lf 12953559197) (lf 12953559197)) (lf 17114587351) (lf 139104597410012)) (node (node (lf 1466531) (lf 918844280247222288) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 8559964868217642598414) (lf 44535120453701) (lf 44535120453701)) (lf 1908841) (lf 3440941)) (node (node (lf 11142328842320922066958) (lf 123156845821996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028197523471) (lf 127554489745446) (lf 61028197523471) (lf 61028197523471)) (lf 69826572574799) (lf 3318163))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (lf 999917328870719638) (lf 113038991888536552793096246)) (node (node (lf 117110136283283) (lf 1144026463994478659) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 1117024657037197390) (lf 17114341567) (lf 17114341567)) (lf 1892581) (lf 140203706269886)) (node (node (lf 15503646887) (lf 95667980976156) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 114358739402766) (lf 114912455614601) (lf 114912455614601)) (lf 16712016101) (lf 3350935)) (node (node (lf 1581229) (lf 138550143057966) (lf 1581229) (lf 1581229)) (node (lf 53331750412305) (lf 130854232637496) (lf 53331750412305) (lf 53331750412305)) (lf 1144046262788341934) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 8781695128555888640080) (lf 131956429430984) (lf 131956429430984)) (lf 16443662515)) (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711688377) (lf 9298059827641410191404) (lf 16711688377) (lf 16711688377)) (lf 6510321741) (lf 9372063017957968232630)) (node (node (lf 1543675913) (lf 13422362640) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 114358336749576) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3408145)) (node (node (lf 3154468875) (lf 8855220867485170778140) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 114359142055956) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930637) (lf 3539273))) (node (node (node (lf 2483200005) (lf 94562496643088) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 117661166649416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 129757942218856) (lf 134704470319301) (lf 134704470319301)) (lf 139104664576213)) (node (node (lf 81605370723237347941498886) (lf 810742495423397932) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548349) (lf 1135002771931119662) (lf 1548349) (lf 1548349)) (lf 16980353229) (lf 136905708437736)) (node (node (lf 12684861581) (lf 1080959575597105168) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 114358605185036) (lf 47834058006599) (lf 47834058006599)) (lf 7986798663) (lf 3195173)) (node (node (lf 11068532865973856010252) (lf 1144000075715428380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 114359276273686) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3490133))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (node (lf 135801968418983) (lf 15033172046) (lf 135801968418983) (lf 135801968418983)) (lf 12617996332616565440534) (lf 9298262528114529304756)) (node (node (lf 12013707411) (lf 105558351306816) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 9150548930943806783542) (lf 16980091061) (lf 16980091061)) (lf 1585320401457348688) (lf 1139544861982818492)) (node (node (lf 12148121765) (lf 1080976068271767568) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 90169483231246) (lf 44535120453641) (lf 44535120453641)) (lf 13282196226605860044900) (lf 3408175)) (node (node (lf 11745452175) (lf 139649520484396) (lf 11745452175) (lf 11745452175)) (node (lf 100949364581849158054887438) (lf 108863999754296) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 69826438324271) (lf 3473761))) (node (node (node (lf 4899086345) (lf 12885450816) (lf 4899086345) (lf 4899086345)) (node (lf 4362543159) (lf 131956428636256) (lf 4362543159) (lf 4362543159)) (lf 778333) (lf 136905775538359)) (node (node (lf 810733704834072708) (lf 1080980466318344259) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1144019871287656622) (lf 76974940848136) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1876131) (lf 3195139)) (node (node (lf 1368201) (lf 109961632350236) (lf 1368201) (lf 1368201)) (node (lf 128106595131529) (lf 127552879132686) (lf 128106595131529) (lf 128106595131529)) (lf 16175145161) (lf 3473729)) (node (node (lf 131954281660588) (lf 112162266251316) (lf 131954281660588) (lf 131954281660588)) (node (lf 62128917192781) (lf 108864805060676) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593222676) (lf 109964048269376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 135253889826896) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 81000834017446539126980612) (lf 16107724912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 499755) (lf 9371909854331165917228) (lf 499755) (lf 499755)) (lf 8389369941) (lf 2039929)) (node (node (lf 1261038683465875464) (lf 14362001424) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 97926681079912863791333380) (lf 129751499767816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3211543)) (node (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 9003056024455457079316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824868412175078228012) (lf 3490125))) (node (node (node (lf 10000343173) (lf 109955995164688) (lf 10000343173) (lf 10000343173)) (node (lf 31339772698647) (lf 138551887888456) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 134156257230956) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028021)) (node (node (lf 11678113930) (lf 918841537910636588) (lf 11678113930) (lf 11678113930)) (node (lf 8389140541) (lf 9298239972726016966702) (lf 8389140541) (lf 8389140541)) (lf 6510338135) (lf 136905574121656)) (node (node (lf 1835164) (lf 1116991671687872528) (lf 1835164) (lf 1835164)) (node (lf 127008023060679) (lf 130851279847436) (lf 127008023060679) (lf 127008023060679)) (lf 16577798375) (lf 3162407)) (node (node (lf 15906218149) (lf 98967589650476) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132620) (lf 130851950936086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356) (lf 3424599))) (node (node (node (lf 9597689991) (lf 11543273516) (lf 9597689991) (lf 9597689991)) (node (lf 135802505322647) (lf 17046683726) (lf 135802505322647) (lf 135802505322647)) (lf 135804116164807) (lf 66528440377431)) (node (node (lf 1220629) (lf 1080969471201927232) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 963882476215320652) (lf 1564735) (lf 1564735)) (lf 193520556802128) (lf 1720444884563640382)) (node (node (lf 8412526040113556504708) (lf 138546787237904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 7674674275065304383502) (lf 57729259970569) (lf 57729259970569)) (lf 13282196226605860028488) (lf 3391797)) (node (node (lf 16040452239) (lf 109962840309806) (lf 16040452239) (lf 16040452239)) (node (lf 44535523156041) (lf 114361557975096) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735783) (lf 3162467))) (node (node (node (lf 109960357789828) (lf 13423370312) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524816023605) (lf 136355548954736) (lf 66524816023605) (lf 66524816023605)) (lf 778315) (lf 136905775440087)) (node (node (lf 954862087519248516) (lf 1144046259834699888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1441187619047702584) (lf 9002650693891923230728) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892515) (lf 3416479)) (node (node (lf 1908901) (lf 117658213859356) (lf 1908901) (lf 1908901)) (node (lf 1044945627757707400) (lf 127552879132686) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235) (lf 3178821)) (node (node (lf 7717953587) (lf 123157382692916) (lf 7717953587) (lf 7717953587)) (node (lf 53331750363153) (lf 1605700) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792662138960) (lf 3178869)))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 135255500439656) (lf 14430134419) (lf 14430134419)) (lf 66528305913909)) (node (node (lf 112711552966797) (lf 16912449571) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371881738282) (lf 8855337970971087274030) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 8389369885) (lf 66528306077753)) (node (node (lf 153935386148872) (lf 16912449552) (lf 153935386148872) (lf 153935386148872)) (node (lf 125908377215173) (lf 78074720927756) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813) (lf 3522841)) (node (node (lf 8633859947400709554314) (lf 7527172387765978988572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 134150351650836) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639725) (lf 3457359))) (node (node (node (lf 13221601413) (lf 116553870237712) (lf 13221601413) (lf 13221601413)) (node (lf 93696104703966975552176150) (lf 117661435084876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1098999269653364884) (lf 139104664461525)) (node (node (lf 44531361898505) (lf 107214061289518) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (lf 8523604055) (lf 1711436585662906428)) (node (node (lf 417827) (lf 1116992771199516688) (lf 417827) (lf 417827)) (node (lf 1035937878814244998) (lf 8559955861018387841038) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911015) (lf 3309863)) (node (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 7674674288259443916838) (lf 61028331806791) (lf 61028331806791)) (lf 1957999) (lf 3359067))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122609976533143) (lf 66528440148023)) (node (node (lf 5704687637) (lf 1080973869248479299) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 9150539935839179931724) (lf 4228309039) (lf 4228309039)) (lf 843877) (lf 140204310388959)) (node (node (lf 10847144907794593103878) (lf 1135043453861691408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 107761669537806) (lf 114912455614661) (lf 114912455614661)) (lf 15638257865) (lf 3424567)) (node (node (lf 16174669997) (lf 117659421818926) (lf 16174669997) (lf 16174669997)) (node (lf 53331750412361) (lf 135252279214136) (lf 53331750412361) (lf 53331750412361)) (lf 1144046262788374758) (lf 3178857))) (node (node (node (lf 13624254603) (lf 1597518) (lf 13624254603) (lf 13624254603)) (node (lf 12416639157) (lf 139654620758136) (lf 12416639157) (lf 12416639157)) (lf 1810643) (lf 140204310421687)) (node (node (lf 10256777044238822162438) (lf 900805692213133328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581247) (lf 82472499068936) (lf 1581247) (lf 1581247)) (lf 1990851) (lf 3547567)) (node (node (lf 1908921) (lf 138548935098396) (lf 1908921) (lf 1908921)) (node (lf 5302231115) (lf 7674521155976508391444) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3342661)) (node (node (lf 16308936883) (lf 139650057355316) (lf 16308936883) (lf 16308936883)) (node (lf 101553310987325458780586000) (lf 130855172161606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175194349) (lf 3342711))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 116560447045686) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 134154378182736) (lf 132506252353737) (lf 132506252353737)) (lf 7986913395)) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 12953526453) (lf 7527136367765052981292) (lf 12953526453) (lf 12953526453)) (lf 122060556353738) (lf 135805189939383)) (node (node (lf 117659959222418) (lf 12080021520) (lf 117659959222418) (lf 117659959222418)) (node (lf 614467) (lf 108860778528776) (lf 614467) (lf 614467)) (lf 7047258149) (lf 3244301)) (node (node (lf 3154485291) (lf 9150359765465805717532) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 101165002326036) (lf 15772246155) (lf 15772246155)) (lf 62129722712109) (lf 3408201))) (node (node (node (lf 1409392645) (lf 1335312) (lf 1409392645) (lf 1409392645)) (node (lf 6936804533563976614036) (lf 112163608428616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 135256305746036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104933028083)) (node (node (lf 7527046286980775231620) (lf 17046683715) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564843) (lf 9371864819434403758126) (lf 1564843) (lf 1564843)) (lf 14832804045) (lf 136905775554745)) (node (node (lf 1279072875734867980) (lf 1135001672419213328) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8412670170696942895236) (lf 90169349013516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3490077)) (node (node (lf 11068532865973856059428) (lf 9371864809538799108124) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912724033677) (lf 108861718052886) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091565) (lf 3375445))) (node (node (node (lf 2617319431) (lf 136347495456784) (lf 2617319431) (lf 2617319431)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (lf 65426781003847) (lf 9298276040563618513076)) (node (node (lf 1225023080250851336) (lf 1135014320561684532) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980123837) (lf 7379562420672666271798) (lf 16980123837) (lf 16980123837)) (lf 139653010940118) (lf 139104597409980)) (node (node (lf 1351717) (lf 109956397858832) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8781325797102559870990) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642343) (lf 3457325)) (node (node (lf 11142328850567594852366) (lf 131952938975276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61029271330831) (lf 1359910) (lf 61029271330831) (lf 61029271330831)) (lf 69826572574767) (lf 3375457))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (node (lf 35737953558581) (lf 136353804124246) (lf 35737953558581) (lf 35737953558581)) (lf 1108007568553951382) (lf 113039213249465437307715638)) (node (node (lf 99516339626117) (lf 131954482479182) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292335) (lf 1144050653250650190) (lf 12819292335) (lf 12819292335)) (lf 1925349) (lf 1148553160883421374)) (node (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 8781587005880947834894) (lf 128106595147913) (lf 128106595147913)) (lf 15638241481) (lf 3375425)) (node (node (lf 1974445) (lf 139649654702126) (lf 1974445) (lf 1974445)) (node (lf 62127843434513) (lf 134152767569976) (lf 62127843434513) (lf 62127843434513)) (lf 1144045712696983726) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 93089501971846011145191444) (lf 136351656640566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 129756331606096) (lf 1728595) (lf 1728595)) (lf 16577880275)) (node (node (lf 42333143965709) (lf 16107044899) (lf 42333143965709) (lf 42333143965709)) (node (lf 1116998273120780468) (lf 7896125292435443646508) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8389402717) (lf 9150697582724241866934)) (node (node (lf 3825393685) (lf 13690830864) (lf 3825393685) (lf 3825393685)) (node (lf 1663171) (lf 127552476479496) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3457297)) (node (node (lf 7181033515) (lf 9371729701549977747484) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 130851816718356) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930605) (lf 3391821))) (node (node (node (lf 4630683653) (lf 98960543219728) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 130857453863016) (lf 117112149942421) (lf 117112149942421)) (lf 139104664576181)) (node (node (lf 95667109314694) (lf 819749694678155308) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575925) (lf 8855401021365870575662) (lf 4362575925) (lf 4362575925)) (lf 14832738461) (lf 1121531563521933496)) (node (node (lf 990895282651824268) (lf 1135002771930857488) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217785703672605851654) (lf 129751768203276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7986798631) (lf 3227941)) (node (node (lf 11611234445) (lf 9371909845535072895004) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132676) (lf 127553416003606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127393965) (lf 3539285))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418967) (lf 16107044942) (lf 135801968418967) (lf 135801968418967)) (lf 12618104422856248672278) (lf 9298276040562678857908)) (node (node (lf 14161191059) (lf 954868679756505152) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 1080973869248528456) (lf 12684992669) (lf 12684992669)) (lf 193520556818524) (lf 2089087)) (node (node (lf 12148056197) (lf 1117004865827602448) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 6789149494732342476814) (lf 57729259986953) (lf 57729259986953)) (lf 13282160193960349040712) (lf 3457327)) (node (node (lf 16040452263) (lf 98967723868206) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 114361557975096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438291535) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 13087801408) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023607) (lf 136354475212896) (lf 66524816023607) (lf 66524816023607)) (lf 761939) (lf 140204444672231)) (node (node (lf 954848892909928580) (lf 1117009268907638868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (lf 1925351) (lf 3219847)) (node (node (lf 1908903) (lf 112160655638556) (lf 1908903) (lf 1908903)) (node (lf 1044949476249747652) (lf 129751902421006) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16712016073) (lf 3506497)) (node (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 114362363281476) (lf 53331750395921) (lf 53331750395921)) (lf 62129856913489) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 129757942218856) (lf 16309199059) (lf 16309199059)) (lf 64329148440629)) (node (node (lf 81000834017453136196747268) (lf 16644333688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516147) (lf 7379508373079091216430) (lf 516147) (lf 516147)) (lf 6241820701) (lf 66528440393833)) (node (node (lf 153933104447496) (lf 15033171984) (lf 153933104447496) (lf 153933104447496)) (node (lf 97926681115941660810297348) (lf 6051171644292049518604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3408153)) (node (node (lf 11745452171) (lf 8855247889082935050268) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 127553281785876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091627) (lf 3539277))) (node (node (node (lf 13221568645) (lf 112163272884240) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258023) (lf 139651399532616) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 135255768875116) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 11678113926) (lf 1080971124496269356) (lf 11678113926) (lf 11678113926)) (node (lf 4094074925) (lf 9372062977818008420398) (lf 4094074925) (lf 4094074925)) (lf 6510338127) (lf 2072701)) (node (node (lf 1835200) (lf 1135006070465789968) (lf 1835200) (lf 1835200)) (node (lf 118210990497927) (lf 6124985643284297842702) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 3211559)) (node (node (lf 12684992653) (lf 100067101294636) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 101166076067876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476) (lf 3473751))) (node (node (node (lf 10134560903) (lf 13087637548) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (lf 118211661586583) (lf 69827109511255)) (node (node (lf 3556941843) (lf 1135012670153392192) (lf 3556941843) (lf 3556941843)) (node (lf 4362592311) (lf 1080976068271784012) (lf 4362592311) (lf 4362592311)) (lf 15101321425) (lf 1720444884563509310)) (node (node (lf 1368103) (lf 139646433083408) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 101164599672846) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803303) (lf 3424565)) (node (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 127555697705016) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735727) (lf 3195235))) (node (node (node (lf 1006739467) (lf 13690830915) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 138554572243056) (lf 8120639541) (lf 8120639541)) (lf 680011) (lf 136905775440055)) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 78074452492296) (lf 175926223028284) (lf 175926223028284)) (lf 1990891) (lf 3449251)) (node (node (lf 12416491657) (lf 123155772080156) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476249747592) (lf 129751902421006) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726091) (lf 3195205)) (node (node (lf 7717969971) (lf 131953475846196) (lf 7717969971) (lf 7717969971)) (node (lf 62127843385361) (lf 114362497499206) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792527921232) (lf 3277173)))) (node (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447573) (lf 131954281152576) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 1900648) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329300565)) (node (node (lf 774704907278172292) (lf 16912769148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (lf 15101305045) (lf 1693419988264583224)) (node (node (lf 1286173) (lf 17046683664) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 81373255860236) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3375389)) (node (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 101165136543766) (lf 130306155323595) (lf 130306155323595)) (lf 130307900154029) (lf 3490127))) (node (node (node (lf 11074183301) (lf 117653516083216) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407757334) (lf 123158993305676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1098995421161226388) (lf 139104664461493)) (node (node (lf 44531361882121) (lf 1080971124630487086) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107757) (lf 7896125296833490157620) (lf 8389107757) (lf 8389107757)) (lf 8523604047) (lf 1711436585126035516)) (node (node (lf 1351843) (lf 1135007169977434128) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 6124994650483552600078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 3326247)) (node (node (lf 1433647) (lf 11543363628) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 101166210285606) (lf 44535523106831) (lf 44535523106831)) (lf 62129856929871) (lf 3391835))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (node (lf 9076626847213796245654) (lf 138552693194836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804653068439) (lf 69826975260759)) (node (node (lf 46732801187861) (lf 112163272900684) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 9371909871923351961676) (lf 8523341879) (lf 8523341879)) (lf 827459) (lf 140204243271902)) (node (node (lf 10847144912192639614982) (lf 1144050653250650128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 7674737325460087685134) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803301) (lf 3359035)) (node (node (lf 1581231) (lf 123156980039726) (lf 1581231) (lf 1581231)) (node (lf 62127843434569) (lf 1507384) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017710) (lf 3211625))) (node (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297269) (lf 139654889193596) (lf 136901614297269) (lf 136901614297269)) (lf 1810635) (lf 135805995245751)) (node (node (lf 118209782145171) (lf 1116978477548142608) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581245) (lf 82472499068936) (lf 1581245) (lf 1581245)) (lf 1990819) (lf 3383707)) (node (node (lf 1908873) (lf 139648446742556) (lf 1908873) (lf 1908873)) (node (lf 7181279307) (lf 9002686729286012026900) (lf 7181279307) (lf 7181279307)) (lf 15772246187) (lf 3162439)) (node (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461164236816) (lf 1622086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194321) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p23953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a223fec4f70bc1199601a8074867b0c3429b83670679110e33287fd0e7d10fe21f847d0885358e33c8468864f0c2c1934d6189ce17826afc03300e908d611a815e9ab70c2c01e8d5a843f09240834217843e085c1554d5d825204ca6a0cd410f05356e1d6832487570eac1d084869aab144c6aa445588aa121a683c12900720282129c6690a010936126825305551ff63b287fc8faf20243eb84e28d8716c42da86c31a0d356609480ee9aaf15d42da4d5586be15c2012c303004a0c5a6a9c5750bc135462fc85330bc1353e2fc8cc088d711ac2d84d4d827614bc11c815e9a9704ec298815e9a93203c3e484cc8a9b153439f4d47827602ac0ae41b7836e06bc1554d458eee1e026a1c68d0d1e14e41cd4d418f8a1cf269fc483075d34f60dd83ad014534ee29c86931a7313dc2f347dd8efe1f72235c4f70c8911a6234848108d532fe0328cbe98b3105423347e18c12146c2804739861631622a6c7650fc21532380c7c50e01098629f805b067d097e12f82a504c11c2639c87f90e1134de003800302050ce6001810484630c3419c422d8ce219cc083410b84620a8411641078216003c083464f8ce610ca324c0cb01d916ee32784e90c9116de2dd84e70b6d34d620084a1077134ce24c809119f2164c0d588130e8f1fcc3a34d31830e071a697c42f090d34b61f386fe848f18243234243848e090c1554d2b85ce096268ecd1d180134a606581049a4b0f9c6924d278a2e0eb42dd479b8f1e203c3cd4d25815617245b34d23980a348660085eb1805315662a81c69a3f1d943f04149827200a40d281489a3b301c34e8bce9a37032c079469181d608aa346c68d09e21a4268cc14102cf15040b34d178476207c3aec8030eb9105e20b86129a2b01e40584c2780221402197c305065d2f5e613869d17b9256e182805306611cc639887f78fd21fda49bc1f905551a6634c8bd69267256c49b86191265256e30d861d12b5344e2f287dc8f471dfc3d148199032206c3d34acf87ca2b3a688c42310221eae40187aa958f09c413c8ac6901b0b6417946f5901a1bd43e484ce9003204434f86f78dee2002687c2b50d750c5618183148eff201c3bf4d0d82720522685c05700e9342615d86ba8e5f0c0c282835106291c1e383872e9a0f06c41554d058c16121a681c6410d9102a606580ee814b029400280a899eb33d42674d01894e0c641d84cff898a1a143714cd385b2334a67ec63d0c5a140267dc6570da533e615f85930d7d33de2688cf585ee33ce3e787d10edd33c617284c30dc614e416384a30d9615d407a439b898633b21cbc39708e20e6a677c4990b1a3132676c2e50dc933ae25686ca81eb1b2436586090a2a1402078c0f1000e03d2377c015001e02c2376c0010dde1bb2674c57b07110d06031834099cf19a437184810c2533962688ce38db2338662387c68e33200c38c4341861a118429f834099bf0bac3734cdd8a260c82219c2e90dc110b62168433090d336e09b84a50265336610082aa99af07e412d49a5934a02ba66ac04101e5334e15a82f699a32f3c600869b1811269600a8104930f24944d28091130d333e1588c42999b10542434ccb8aa21cb43ef4cc98a3e010c1924cc782060054057472d90121cb2399c53719851bce3798732998b0204058433b861a0cea661c30d067932fe1868cbe98af02c400a81028f3b315c3ce4cc18aea177265fc543067932f606881029977032c0814cb981d2038c00f4cb7823e04d265ac4f70c8d32ce253843a996314fc657c30d068132b665084d099570c342a18340995305042a18166994f128420083b08f3316f42f947078ff21c1a3acc81b0f311bf637e8758994b128c16686ca8eef20243bb47b190361ec2651c7210f911d0e40787429943312c3e44c9f8f62206c40547b98fa21ee264ec6f70f69326e3ab88030e453266146856f0d65325e30d82bb0d7932562ba85b2991332242f94c938eae200c4084c918a6a15c2647c4f109ee1772646c4e509ce1772645c72710291a2e29c868a9913206440d87ea8fe317cc37cc6f90fe1319e15e8c66990f12fc2e286d298fb0ae463e4c858552075a641c143028a0aaa621c5c5188532061c2848698ff0b442d786cc98fb127430d86bc98bb0b5c62e4c7b8ed21c86407872098f3311417947118ede031437dc6fb0e212a3615a82b1151931de1098c758ed21d56407875498e70c3c188848698e307c41094c6f8822109a636c411089d31ae186853b00c60cf2634c58f0355319e24e858f0d7d31960fc819105920aaa631c49d0249318613a861b05e61aec622cc4b0ed11bfe15f858f0be61fac3f686ff0dea1e6440686bf08da311262fc6ff0f62113a62ec1f10475316e24e86bc98b3146c19347358e56179640387348bc730fc17c40b78bc613bc2f240b5816a003405b47d5904a0bcc3b8c6fd0ee11d4e37e87528dd71bac3ea84e298ab315436c4c578fe6208262ac8210e9f1fcc3a74c538b1e17ca628c1c70fd61d2e40d874a989f105421e4c4d8be61afc3f68c4b901e2032624c0550161311e40d8818988b11c41e74c4385b612fc36c8c4185ee30fe40c881b0ecd1c9e37d8726987b03144a7c721101e1c32492c94f1522023c492494f811a024c4a742fb896e134217cc2fb05220be226ac5c90be9134e26a846d09a530ee13682d705f1) (q (ReplayFast.packedGroup 6 0x1644735c3d91c5d37b613a8dec9cd3130c733c2eb0dc939962e881c69cc730fc36b4e61810e0e6272fc16b03ad397625186ca9cb7123c64b4e59830e1fa272bc2c70d95395623e84669c5338a44084e5385c60aaa728c4c519d91d4e0e38753079d37ae06a8dea9c9f1b2436587018a2a1c042da4e4d89321afa725c0cf0c1e107a724c69f1b961b5a723c5c70da9146628e85190d9939160c381aa9c87164c24c86c09c830b4c3654e3f988e37da71ec49919f138ee3b887968e8b0ac4719876905e60a6414b81ab04261d5c3a24e338e861d547194e398c4237fa71bc297042538d61be83989c6706ac14d82129c6318d43644d578a2a355a717c2db0b8a38b625f8c889c5716f436c4e298f56109a378c6f10f7d389e16d8df5897a37d2712c2db0dad388e2c686be9bef12fc6fb4dcf902e373a710c0ab16f1387e15d86210d7938763dc844e9033104432b842710321b5a6fdc4a305a2130c17486cb0dc61b942ce8dfa9bc70b446f14e1b8656118a70cc14d044d385e2e386d89c2b07e41154e1389060ed2708c517064d383e63c86bc9b83125434f8dc10d7938362c68e0b85e6382662286be9c0f12141da4e0585a2380e25186c89c0336f41c94dff8576324c35e4de38946378a6fec51b064937ee29c80f49bf31ca43d748058ee220126fbc5c50db137d632b86d69be705341144df18df217d26f7c41508c937b630e869e9bd718541154de986fa0f3a6f3c5c7191137961f88cee9bc7169c3654de18cb2371430c8dcc9bbf08842dd4ddd80c632ea644cc890db1323e29c8c8e9bb714e43444dd98a7e08c26ebc5d10db1375606c81249927324c1094dd38db21e741e74dd1892a186435e4dcf8c32316a6e6c69f1b971bdc40f4dc98cc61b5a6e3c0fb0475371616f86590dad370e0f8875e9b7f36fc1ca47538ea61e826e0c6f7102136fe3c987248f731ee44114dbd8f2a20526ddc8110dee1a8a6dcc389090d36de4098793073136d607b865104b936ce031833a82bb14c40ae42578c9619140fc82569b6303341014da59b4a0aaa6d7c05d02091ff60e3874f05391cf626186e28e0313dc325451f89e21ff222dc51f08b501be39e83430e0201ba6d6c2ab1b5718341014da98f66112a22ec45d195d010e28f80430651369e03e8ce89b4b15f40ce4da3819e107a6d0c4f709ce192a22dc043064d00860108523017e17bc22d806e9b3b0e74243454f8a4617bc1de854e9037010440d47bd87321e4c3de420b841636726cfc0630e650c5628683149b3b142c0a54d9b870616026ccc1f904b9153e2a7832e88f31eac23c4d9788f6119a19ec05b0679365602d87329b27005407943b986ca01d21d9c3b308fe0ee23e1c6270a011dee3e1877a836706cc6c8c5791ae5363e2678d8d8ec21f226c5c1f9044d36260cc85009b0f10dc1944d8589de16c26c1c57d1ae701ec0ce47098a721c226a0c63b087134ce25084da99f70ba41554cf1899204d2647cc8f0d25331e264813698d3015c6944c5d8a7632ba11ac04f0469315e167812e8e5f127c21d402b80561cba4d2ca2d01f628023d2c1f904511de601b805b00e9155621d84850761154e3d2877889bb155426e8552903710dc39c480f80b60cea404c3850109201e02b8d0b000e0412401c525065d1fee6a085088e5f0e3439747f98d6a18243594709991e1a22056c0ad0e120572361c5150d851fce6398d728fd30afc69947e580ba331a3f1c05d13491f8602e8c568fb70afc63447d986161f8234cc6970d311f46678839a8f9f12f467d414b8272052a3b9c26718b90cc6182833082bb04ec0ae415b8276056a199c30506651ca63b987288e3b1dcc38e47138ee61c4a3e2c7d10f9d1eb63e887ac8f3f1f443cf47958fa21e5238dc7d10e351bc63e286f08f071f143c147938fe61e4a3c5c7f30f151c3e3f9870e8f13200c3c4475790061d5a3e0c80f0f811d8640787608dd3203c374478f901e1e3a2b9c81b0ae51d8e40d87628eb7206c3ad47c38fd21fea3d2c7f90f491c1640487048003201c00045738fc615ca3e0c7e50ae5138e3ed84e28f7f1f6427144798f8211e23dec7c308f11d8e3de84788ec31efc23c429d8ec60a72374c7610539000637480008de31bc40004d4b8a7608c2284c0531a9509861868260829314240a44ce9861e33a266ec30b19b906760a1819c87130c3c1c44155827e0552191c30b06450ca61858328867f0c3419f4203828a080a20fc311083d316e1608c5a864b0c2c192432186160c826b6c53f1ad933fe1748cfe995301946544cc98616332263fc4ad18fd360615482a704b535fe20a84628fbb1824349415f8a4e04ec3ee815e9afb08741554d7b81da005404f4d798a76330a6adc5171ab531961738c649a2700d4685405580aa01d23eecd130aa1153e3ee854e9aef1f243d4c80f0f5135d663d82f09ae7341424380d3083d349e0dd8d269a5f10d4697431786060c5a6b8c13b02bd08d609d85270469095e16682aa82cf01840a0825702cd35be24f84da8f6b112c23c87b510061f026a4c05f195d347e6a487a8995715dc243476583660aaa381c0651955116e3818d1f0a9d115622d84548e7f1cfc27187650fb535b6186806308c20cfa672c4b919c935ae08f8d6985de04ca3f3c8090fcd1d7e40d875f0539355629b8d549acf02740774d658c12) (ReplayFast.packedGroup 6 0x385a7d8c4a7075d3ebe1fb80c89b9f036c6e74fad817617ca7d5c46d0db13ea61708a729f4f11cc3d484269f1b14cc7c64fa58b4e39027d1c3db018b02ac0624f7785d207e431f8e910cfa3dda7d0c5450305253e4a780c89f3b125c7ce4dd3897e374a7cfc49705663e7606d81249f37079409b4f998cb21a7a723c2dd1c8d1d9616484b11cfa390411082190eca04ba7cbce4102693e5606d8c6e8247023c0914f93892a1ae2631c2c11da118ae1608c6283fb106c335862b03f91fc62c187f09c7f0b7c71f4f9183f209627c1c0871f053d4e160849d1ea53e3e02b81029f1b14d43734eff89563bfa7b3cf671651373e1608c630e52373a7c5cdf918dd3e261708df49f0f06140e34f85816e2de27c1c7271c3d3e065ef8bb11eff04445894f7d83f219cc12d4f7b80ae04222a8c3430aa13de617781369eef059412d4f75897a385a78bc4ab1e2d3dae05583e1018d1cc606a8f6a8c471cc43114f73856a1af27b8c6850dcd3dbe31a8e7c9edb1a6c2fa4f6b810e0482723c6591c8d3da625f86d69ecf02e45804cdf8bb6337a526c9df149a29b2787c4930ed21e3c7874e7b924a39ea7b2cf431da13d8e63980f4829f053c1134c3d811e30f27b0c2a703793d7e2d28cea9ebb0acc7684dd7897e375a7adc56f0d693d663b682f09eaf11f424283b69eab051479a4f538d7e322c70f4e1388f6384a7a8c1950555054e16481530c7208a211bc23703853cae79580c69e9f29b43ed89c48e93163c0c381a68d07027434146fb818a1bec3a44f4d893a0b047a681249b8318646e04dbd9c7a36f47884e8581ce3a127a6cc8b18b53d2e3a387249e93100c2d486048f3f1e7c3b74f478c8a08aa070c0e101ce007a7a2c08f0f263c3a7a1cc7b05ed1a4616586909e2312642c98f10949b17245264d6189ca35827a0c15719ad3cfe07d81189acf00e46b34f3d86363c6a79dc2a9054636220fec1fd0c253ce616b82f68e371c6c3b74f379e363cb41944f3583f6007a6f8cdf10ed93cce25383191e0210e2798c6190d3d1a0e257812e845f1854117467d8d0619f2797c2ab030a06aa796cf1b000600dc65783769e571bec3b74f2987060e140ce4d89990636241554f2798f60be2792c6150d753c8e0fe82aa9e430aac64181950a013c7e4ef80ab14993c7601e83289e370de41b7805b195d3c6607b81149e2f03ac0974f158bb6140233ec67d0a013c4e05583db018d3c460488f0f87b638d277cc5931df13c360ca8d9a9e1704a41db4f0985ae31e2783c3e70be53c160b881bc8fd30ad471e87e9102e0a64781c77105ed3c0624283ae9dff0b24075809d025d39362c68e4c9dfb319c24e8c8b1d05086e10d81bc9df719b433b85009df302440d547958f2a1d2277bc1c71deb1d2c3b347138e261e826f3c2e11bcd00861ab80209d8f0d2c76340ad809a02b2770c48b084d153e1a5854e9d5b18ec7564e1785c2385a764c4ab1dc114ae2858ec8809301242954e9587ae3a5262ac4bf18a9375615c8dd49be70b246f94d3d807a34f276bc2bd0b45372616f8dc89c3f0b0476b431580620c520aec05302b9318624a8e1e88bb14ec22e4bdb856a31825ebcbd70d2e1a6c5ed4dab843a36aa6c3c51b1b0d39761638e5c9cfb12c473e45a38936168a779c49b1aea168a756c1f901d63ab26f5c2c1093a1c8462581251bd6316a778c49501b60b040924eef82c234aa6e4c4bd1b913bb633686770b313bae25e82db0cae398c76e4ee989860ba43714ee78942101426d4ee585620bc2771c4971d053b4624d8ed09dc303ac31d843c9dbf12d424884ce9dbb09e417c4237988e1b5411b875e99c3133c67086d69db711bc23682db0cae387436b4ed9856a374276bc49d024d3b562e48b789da701046978e108b5f16bc6754ed1811e049a129c2eb0bae1b8211fc66f04a508f611f829704793b3e17580b49b5703346d54d878082361a6cac36d1b293b3607d8a0e9d9715d429d85dc88d714542354ec9841a052a763c0530a9d3b160018cc29d870c641bc4ec1806214346864c278026309a75fc0dd02953a9e1ae8ea69d7b32b435f4ebb80c2041275bc5fd1d6d3ae60dd83a901493ade29e81cf1aa53ad629c85e09d6700d407747358e6a3432295c349065d02b60e0852b078202b2758c49d05821afa752c76905e124963a3876c91ff249447f4d5193ba02ac52549458a2e00dc1b58ea4924315d46a848fd928a23f404989209d5f189c3094cb58c4e1b22383ccb50b65025638380949d5b09fc1154eab80821922754c04906613a9e28b8ea5874a0c92751c6330d912a2627785b8930724844c1808f15113a862b683729a0712a41668d028b47024c09345998b32168c2804e9f8a2e145421c4e9d85a612c473e86cb0c4e3a4a74dc75d0ed53a662bd84869d2f12446ea4e95891a38d2749c5a10b2e1402748c62f0c7e140262ac18701563152747c4f109ca192a62ac2e10ba23152746c4911d053a2e2488e8319461342744c4d3018a3a1e38987d29d0b026c09741ad890a120c23341a9835a0a540d44e83857a02340934e81895618cc73e4e7f82c6097a73ec2d30d91390e24c8db71c8539062588e409cf70ac47224e798a3a055273bc56b0d6539d61758e738ce213143714cf9891a32b467c4e7188221d8a737c16104bd37b62eb8e669b971b5c6e58dec9cdb))) (q (ReplayFast.packedGroup 6 0xbe282cc015000e028a82bc0cf01dd415625886cc9e2f0b2c78b505386aa2fba827d04f17e60d245fd5051868e2c1a827c34f06aa2faa826ce3d13c9412e247848b11e52fa615a8be89e8f3d1c48150498a260c9a823c2db1f691eb63d6876e99c312e46704f5585963d541158229027e0382822c4af075d410e0478962951313945445041806e0c92790c2c91e4140fe20d867b08cd40f65fb8c01069e2c2a78ec5171e3925be048808d12dd33ee0fc8cfa9303023c4c0503b891e123452248b985620ad445c4f358596320c79a82aaa073311417c4fb5856a3ed47b94c799db20ad463c5037989638f27a3ce3d12390a7614e8f46a06b1f14269492785620ad44934f2b9e560be2819c4b5089524e613889389c87164c15f8e429f5b13f4279868e8c5318a47d650319dae31ec3f1502f85b640b63ea8df49fab12a47ea45a3812616442d14d579cfa355c720502b8a2a16d2814c4a919fa1b227dec61d1f79402630a9008a04f12c47b15025816a2dca78fcf1f2047077c09b451d8a3a191a78fc0b51e3e2dca810c281050e080a613cfff184e14026d2c01503fe369280fc4ab08752e360878b8c96ef2ccc05c8b769ecf3d9c5ad477385ae1dca613cc27003202ba363c5ad0c621b1a7f3c4bf01563f9a7bbc7d51b913b467bb87ec8d070b3c341494f811e253c768501d80c232f26e3c2df1b8d3cbe0438f2ea0370b1c751500b8b1e402a80cc2af042506260c4808903551cfe2c78bda82b704ec39f815aa02f06ec0f65015856a1afa809c66b0836118a808c6510d3d403e0f58136a01b0374637500b8c361aea7f3c5d11fcd34e62788d389ddf0a14777500981aa084a803c2690425364e0028d92a00b156c35946e998961aec103c7430dd2081c0d350039a0a19322d7c2d10b5d3c9e1398f271ba932d61688cb4a0030a1412d477384ce1dca7dec2b91f7a3f227ffc017002202ba2e1c5c30a8e17d2059c015001e02ca7fec67118b108ee134823a9ff718746374ff989ce191a220c4a7090e0e842204dc385ba370a64dcc9b1ba93f0e1608fc29fef0b6c7f54ff58402096a108c1f1042138b616d8e2c8fbb1acc3ee86b49fe72c345c6810d17593fc600a800701413fbe00a80a09bff188424a80dd1bfd3fb61578fe49b8f12f46e34f6585663d927f5c2731aea37527f4c6790d653a8e2548ea29fcf0df41ed83ce9f7b037c7de4d1781f6345a7f2c2db04ea0bd27f1c767188e37d27d0c3e707911c4638882f8828f019c0a38fa09fbf12b47ef4fe1858e1b227efc5ab1fbb18c43624f7185d23dc23e1c4ad19d61b242cd85ab0f853f6e30e82129fb317241e74fd7882210927eac6330d89168e7228f4b0b4535ee01c8d7a9f9b0b5c7724e9b9d363f327a2c58f1b21345e16f86631a2e3722383c5150e0d105e7a288128397080431484168393072c6c041c583920a640e24fd3816e2f927e8c0d902413f3e65984851a013a6e394881718f91dce74d87728c6f18dc3148f149f9b12746ea4e9b9d360bc27e5c6370d693f2615c849701be04927e3c2d705e93f1601a80ec9f87318c6458e4c9f8313943234fbf85be37da7decc9b04251c9e40a87271ba93eb631b85009f5300ec01c82269f370b6c6fb4f158bb23c527bbc74303553dae00180ee96572d9459580b916153d3e006800301453d061a183148e371c6c08d4f259a6e342a0abc157026d030606483c10181068e0d186ba82af077c0ab4dc585b612fc17a8c3f1b893a1620a8cb3863232ca741c5150b6538b63ea86d89b8f198c36d4d918b8a0f9c7164ccd882a32562538319087129ce27785b294df0b347184a6d894e3332526c4af05963a120abc157050e04da492c7211d05222632e8dc6829f107424340e78596039c0a747e385620bda3a6c6410d211d260368f6a8dab185406a8c6e8d1718ec31ac4ab0fc50a76113851d0455095e30a86b4846f24940d541c385c202ac2e884bf07b60df43a94157826e04d41658f9b02ae340c7208e7d0c6a070c1728c83016a08dc78f8a6f141609c45ab42378c5e18d428a82570af2067400c8f768387055c09a8e7d0c5e18d472085150962340c1658f9b13be07ac4448a6d14e622342e382fd046e07e412b8d910af206740978501001a070a11bca6f14e6282c138868a838705947c8825b0d0e34a20abca7113be3ef40f581350596070c1728157057e3c7c5368a4d0b1e0a740fc8691046e29643a3849510261afa14eca6d0b1e0afc0c382cb14160b740e3874d0e9e1d0c11b81ef053908de11482ab028e06140d341c394e23e6c09a82cb03d627140ab82bf13be061c5368a730b1e171c3a481c30e82202c7a78fad0d7d070e7d48c470e9608dc36a81c3141619447a047498b8e061c15f82a505c608a45058147046e1d043a447e381d6313a0abca71026a07ac79282e51f7a18547cd82bf13be061c5368a4d0b1e3c7c7df874d038e071416e8157141633fc7c887e316ee2de428a8c949f7f0b2c3a18c4b1e9e1b047d6c087092a3c5c52c4f2583d63e6c4e289df14e229b453981871f520afc2c785c71e4a202c409874b0e8e1be40e38fad1e9d3ca679482aa9f7b3e6c4e24fbb9e9606aa7d5cfab0d7d08de170874b046d2fa616d82f68d1719645f2868b17d13ee6339825c9f6f15a435a4fb5988a0bda732c2e1015639927d9c42708e6) (q (ReplayFast.packedGroup 6 0x21140058435062222340e7883b0966412c1e984d10f8e311c45488c3112a22f44544845886a102c00543118622002c21a81eb08150c4605781eb095613e4275830f061616cc1db8129062120de41b884511ea239c62a88be906f3dfc45146e1924a1f2236ec01d11350c3617286e0814f32b4845409f916e23dc462862111dd002e0538435111a002c43786dc8017429c005830d0616425a005c00b0032027c18780a70616411427c84eb0b6602be21a81df015d1b76187830b0762221c1d94373857a3e72053d0a7061a0c2c41b88b506e6029c0b98bb8814f13e427581eb0b6a20dc05381eb106e1b7245ac1eb106e1b7441b81eb06160c341b88179177213e427585b5014f002c18580191c82303c0538bf1116a2cb241bc435106e22326e9c2e10ba202ac6e948b5834a22d2415c85d015620aa45ec5c70b8a22f2834c49508220374714401d803a40d621a888c918f40d441148c3a0d21b6200ec86f003922de46188c6910f13e4275909d0b691b7627c84eb0b6a228c45b8c0e8b4741dc26944f385320a440d5401d803a10d409a424d857a168a00ec4f909e617741268435061a0074009840b1076131436e810517fe30ac5d88449110d093621a888d049a302a84ec4ad0b65408615a8e4c9f5b0ad467a4bb5855e2e9e1398fc690d30a14737424d849a42b20e7c4c9026e3eb41728e7310de00740098105039e21a484e830d003202c443e8bb5174e0f145a44fad90de13e427981df0bc1073e27c84f30ce6193c141825f039e17827b3c4cd0f261f32437c86f19e70bbc6634c7b99e60bd2639c2d10d9522ee84f8c9690df07ac437489b85ca33b437084c51f5920ee2578c72906f20dc1f783d7107509361fc882a815f217486285af015e006427c819d05a6007427e824d1ede080c431c2fd055509360f590c50b5e22340578895003213e40ce8e410b0631ec25982d3003a004c27e882b10d2226c1fc8de71152040c17284c5213a09c41559021174502be0f58e41111a4314169828105c612c42d780af0016007400c84f9033a0aac0fc901b01e604bc1d4886309d6055445d8183049a1aca45dc56f214d218e186801300160c2c03a817f06dd02be00c84f9033a0aac0fc80af112a20ac44d806710c622ec13b8bde90c70fe426987cd0e1e031c055887c815f006427c819d055607e400980af112a20ac44d83f91ece09dc4314f6797aa0ea47b350c583d6390427c84eb03ca16d22d2c5a51c81430e7e48df9084d430608e87190ed60bd285fc27305e938d61ec8e348b4f169c72b501f900a1a8a7f1c2db1fc50c461858311203d42f6169812e974319745d050bb858642e27f2c4ad14dd3ee60fc82e91f713f8e1578fe31fc9383e15a8e0e98f712c4639412598f60492461c6190c36230a5f8cbf107222cb285cc1f904f608aa85bc2b51e7142d60fc827b05c60962859cca309a542c61708ce2a15f0b6c67050ad908a0f9447350ab8f92312c6304f7d85d23df2854c3ef09a13fde15c8ff6a123128c43ac4c309b510d621a887521524244186830b02fe0dc2854c30b061a429c848836ea14f10d443a50a58982118a471c64d0d6922de85288e30b2622da852c58d0b1e22d2851c4c108c9428625190998982136a21ad0990869427e81a8814a13b03ec44348f3898a121a463c8f30c3a231a21ac30b061a10d284dc4d7090d322e645862a9c3307e41648e18a1330d0c009800b00e93ac624e8e011d61425e2b6836e9b7f023c6df509189b2424246fc7230f56109241bc83707ca237a84ac2db05e9322e6458eb0a127185406a8f4c9ea7021c7a9509189ae31ca847c6ab0c8d423627284ef0b69422e15f858f091e1afa844c0370e7137f621d8dfd087942162518fe09b5f14fc3ec495b86c2203a23cc41108f231ba012c50506aa00923fdc6ef1b5d1fde3fd895a8e771fdc39d40ad80ee02b2021c45b0802010a840c4051d7b029459846a587da163475e42478d4a091a83dc5c719c93dfe15f858f1d7938c616684a31c613b7e06d862b1b2b328c76f445f85ca1b8a21ad08517fd10be840842f06862fd40bf907a885f10bc21a817f211110d684083431ada2ec46ca8f7e885f05fc2b290810686421c0208327064a10bc21a839d162604445d8848709ae117c11684c6a1132c4c5ff834d1815421e589811317254216589834917e9420e33c8102a1031aa45ef495b8a62256a731c2db097a398c5f4507ba0f62c4a3eac7d51c4941fe242847f087141f62608dee9ed7003c7b5507b869204445ff8d6d176134fe2508d3f09b5347e24584b51a3e31ba83cc4a5025d313e24f8c4e99573a7c65585b09a2f07c468b50778be61be43e6507584ee1a7a839c2c71ebd41c617586e0a0df14dc1184d9b8b36366a836c4b5099d38a663086211c5141ae1708ce09efb09fc7be41238936048a363c2d10d8d375e1708dd69d5b0b2c756452b805a14aa74bc2b91d2d1176031845c9c9f128c7274819897a2062719c2b71c653bce15e8ef29d7b123c75e4dcb85b6372a832c2b320c941a6170885c99c712e467184cea09f413c81e8b0396060d445875067857e1af2093c2bd024d41966ba8126a0c7146c19450618972247a030c0611a51417e17682aa9e3b0eb478e505d83361602828d04f160641445874e438122390a67bc4b905b633da82dc4d319e6) (ReplayFast.packedGroup 6 0x345a786c49f2131002e003800a886b0b8c21a482b893e20aa557c27f1f71091e288824691cf0a9c47343a387462aba2cfc59f1e19081e15b82069c9f0b1c727500b856e402a3b9c2af0ee5222613888889e7f09c479f4ef9857e3be27acc4c51dd21b8a7aac4c5058e0b9477d46138402184a77dcefb19d93c0e1728e728f430b642368471079e1d4c3d082951e0531ee63d84ce9ca70bac15540958516006a014c029012a343243cc26703e24062438c87901562162431c4b91bcd03161f280c4867f218c09b84a320ee420c169909d1ca63d7c0978e7d1c823d646c386010c060cfc0bd84db002213046948f54867f13d400884db06f2130419f904f10e13d66841909d1c8242547ac90a72153180c84850a785de0784176509da12a420c7ac9077213a232617382eb11920be43b38c47114a41968328878a13b420c8538e41212a41dc7ac82e9213a0b4c25184fb09ea17844648fff05de05041478221202e04ba0a0c141177e2f945ad81c110b1429e84a907721063d6416a889704f2224445282f90ece311c6fb8878a13b39f4841509784420a3a84ad083026221aa841cd6910d6218e0a182c7028a218a83dc4a309b53f460468fd0987b0fc461e8f5ca0ef38c400d50659f36224282dc3f920f5412e2478e08991317141ec8c88919309e44644e559caa136a822c41101bd3d0e13e8f42a06f08a48498226919309b4464503589863b9a815c4c31bd93c2615a8f090d793eb6650906c9bff3eb414b8dfe9ffb197434f4d75856635d2779cb13176204345c94eef85b23bca402c69f100a0be25cdc2cb20f121fe62a8878909b12c485e472790be186c44b46c186d610fa268c6d90bda1342210c49d0e4e1b0200dc143028a006c17f88628037108443f884d0982336c00d84db082a130427d84f50022005c66184011b71006e2608011003637bc8418ae8910732cc0948d00909b217c435801b002204144268d7f110621945c1c0fb176121365bf88a509d61d9c623884d1bae21e2426c01b002204144264b7f85b62292426c88304e6051468b88591dde2192210cffd0012006c21080f309da13fc426864d10be21ac44f862116fe229416d8fac96ff05045c18011003635fc081886516fe03ec11c88830ce22e6a7d6cfad18c13ff606e885e909b21347ac8e811c8239f4169885f0946002400d80f3026204bc43f886b010e160c30a82d5055e037413982f10ed238cc0dd88529ca7002400b8de31ebe028a426c84d00360024076885f1ffa050c0a2813304d20b1c72988649ffb3ff406c8b86a053100426d4ffd851a04ca7f5c2b91fd53eb640b877109d53dee2628ffc9eb30b4c6414f5589ea050427f814504b2097c17486889bd301b408e423b83e208ea2c0c5971bd21b9423d84830d960a8c2c04de9853e0a9c365847f0b01252633e8432928f1a0474943f387b237a21eec3dd12920f8c4a343dd87ea0fcc1ee89529e87058466b49898122023c4c44f3b87f20f945274f35801a000c0504f218936023c8324d9b89760f8419683d0833306646cd4f1587ea134a5c0c11302222e02743ce87018d3bee6c486e29ddb12d4622400b802a003c0054ee98d0219ec280401985b609e46fa8c3f00313b567bd80071a15382615a8e0905ed3aae159808d1e86049a306c2ab0c1a1b2222fc4c308bd0496159812500313a7621e8eab08713a4e26286de9d2312c47208e7d1b9640aa714c2cd0d9137ee26184a30dc636243724d759aea3e7206fc49701be430a39ac023008e1cd46b84841898602da401cf1f10810fee1a583fb0f46200a6e5c2d1196a1b1c365859d0a01362629c86cb0aea03d26bfc6731dd133f602f833a997315d429d8500995b15a43564c458916133a5fec2b51ba22fc662290b6965b104425a844c95d313046bf468f8d1e33ec3444ae1807a3c74194851b0d992abe2bb807d0711002e0058f549553002c790492580163cd247bc00b2051038600580e08c53002c31447c380161f0a47ac00b1e2918de005863691df002c6c448e780163cea33ec00b0cf908fe005823e918b002c77648c380163bea45fc00b1d3922f60058e928b33002c2cc48b780163a4245ac00b197122a60058dfa9147002c67e47d180161f4207ac00b01e914060058500803f002c00f489b998613bc1c44895898a19c436f43c185b21d3c7ac43bd877a2dc41df8bfc877b0ef41e08b60911b09fc66b4887892a38a243ec037064521be6238dd690bb01d401a812e90af40dc3b44845908a215c55785c51561215e2e885c915d121165718aa90b8e2b8241dc0371a1520de272868885f70f9417d482b882a10e21d0c12f087610f401e851b07420c9219cc00706711bc609c850d00621bc240cc6571b95002e00590348dbb186424a88188c8b0fe482d400b8992002c09b44fd85b612e42478fac89f30fe426944eb855e42fa0e7c5831c81007626186de80330acc84a401385d21b92005c1cf0016007400980190162076c275889510ba3b5443e44eb905621f204fc2e3013d10d613d8cd6862312e470b430f87f20c2e170907a839f10d4437888c815f12e4854400b886a002c09a409f84f63662005c0af03d60c3c185884509f213ac2d984af076e0c4427e81cf0c8a0b14094800b0dba42e404f8c28801710d44468845107612cc00583d303be20dc42b41cf83be)))) (q (q (ReplayFast.packedGroup 6 0xe4c181825711ea22842519091197220a442788a710ee0b6c43d83db19ee224c6f1885509b6390415880910982160c44283971dd61e5c44c877114de0bc4139886099ef0b6c6d74cb991ea42441c985af10f6215442788a70562310c1698f5f112523d66b5839291d705f40bd837891cb0fc461348df8c3a037a441c303061220f424b80db11be3e7a37ec7710dfa1cc671b82f084af20a41c988f51106127439888e505b63aac475856919723d9447080db1aea3d341328256997315a41c982db06120c1c77384b30ec2215440e8e2b1e9123ae1c982b51bf12396414888319ee0e4c65c88e5184e0f6c4754cb99b9617a465c4dcb872621dc4498f5d20561c8442d876919a536fe2c1860499ef128443a88a68e6320a43988882997332e443b488391ea20a41c98309060e372c67b849f109e229c16d888310ee12646df8885097a136c2408ec90ec221843b484ea9107388c4498ee70902120c4414e238726374e16d887b1b5f37dc3ce8ce499ef33dc6d78dd29c030c0c18383f11bf716347008e4c9b7f13046df4dd39b960e4c44288a7097a374a6fcc893188621ea6e9c309060e1d843b48be89b97130c6e54daf8982372a47acdaf0726226445388f5098635ba6e5c84f1b7f129426d45558632155430a8f3320fe160c7a98d0091eb23d44404daf9b5e0e4c16d82b5157640b444c4daf910a0e4c16d8f0d0726226413c8c79110133de24a8880957709e444c439390520e4c55d8cf710d9362630a86bf0b063cca67bcc8509860c0c1838cf7093a136c2508877011e318c3928793072a0f6c43d4d4d9bf23e7267bc33f11412aee1c98abb10da228464288a719ee2204398c49f09b60b0424e8309060e12cc3b1871f0e62318c43b4cf7893a0c241838ef10e3e1d8c25f887a997332e44494ce5897e0c1418385c51f4132e6181830707e223da641c641189d2aee43683031cba160c453887b1576378c839885510ee02441ed83970f2e04c43948ed7109d2aee43d889307ce224c72e8583060a0c1c25f85c507921e6e3ac87eb0be50e4e1e98401080e320c1c9886d1cba160c43b88a710f612fc55d8c84872721ec43b8303060a0c1c4508893114e12642c685c5097e0e4c3cd83c89907320c436840110ee101c1e98303060e321424d808f072a1e4c40988a111260b047114c858262213a641c33f10d930d61698850984f0c0c1838f5d093636fa5f3c11f02652ede8398b7f9ebe0b4c0994b298f1e0e4a55dc309060e126c04787bc933f18542aa499181d6313a4a4c27918f12496250902891ef163475848f586060c2430c84951a223b6246bc0db0849234e30c8495084523261748850918b0b0c49b442b82c20a1417381c903ad10a6214846f0855230e4f080ab149d22f645e84711ba5205618383090ec115562538f4d18b6035440a8f830aa922fe2cd8144910f15a4201837881df3184443881508e61f14622403980723fbc07748bd85c20f942e88ce4815f123405746fb8122061c37d8ef8916f0ac467b41c3830e070a3cac1871e221e5477c48a385ca0b1c25688a2916b2f1c11c8bb0916307c471c476f854a3212268c76f0f8a1d9c62382db0972123c268904a91571fac3f68c4718963eaa00dc58d003522a61fc8e8a8c47188c06c80dd133d188e4c880db1575083610686230295229628a85770289002600490829147002477d489f80123d5244bc0091eb12246004894890ff002465c487180123ba2435c0091b11217e0048dca90a700247484851801237ea418c0091b5d209e00488f681c3002407048038012409a314c0090c511f0e00487c28fb3002447a4637801218da33ec0090cf91f460048f62847f002411f473f80122312393c0091185180600488be8b67002445e459980121662280c009116d13fe00488b489f7002445444f580121f62276c00911450cfe00487d081eb002407a41458012140200fc009003d013e0278d4c8287130465741418c02390209fc2cd0c9502562c783e3091e313200dc4991c11005e2608ee68013209c0f0887119e60022008c58f189900264138803012a077c41382eb067e21ac27d84ed0012050c00880171ad2229449285b30036214c448889f09da13fc323858f0e4e30d204ac803104e076419f887f104e04fc04a8141119221aa0a0c8310012050c0088017124a214c44f886b1122225c42f8b7f0e7d04fe19f887f106213b427d85b3104e13d40048143002213fc0a2813f002e05044778925025604b400d864710a22e1c5f38bb716522f8c10681a5115521464358279112d20c66b488511162234c4188efd11ad22e6170848f20b521c643f886a904f13fc27684fb09ea309c413887116e522961678c8290ff0bf417f8c8290cb17fc5b548598c363ed20a0c87f067e419443582d51ffe2294174882710e222e417b87670e96214c42c8865030e071c2de826d0281423e24782faa0cb0bac452487f90d64194413885310fe2162832c2d503c20cfc45c82f70ece311c8324d0987f23dfa649c275056a2f6c68482971925420e16387c28d9b12b4366425184a2092c1555077836e028a82ac0651af11cc624184811a021cc46594fcb8aca3f2a217c6b1085e1ad2400c48f0c36200464b4fb188023ec2827c2d320a90426003800302113a5e15f90390d7d36566ca8e969f7314448474d1784d2) (q (ReplayFast.packedGroup 6 0x226418188931bda21ec42d80b5095702ac5b9430387f21e1c4308303110212ac26f4303891e0c0c1838f17010e134c3e4878f18960e5484588771dfe21523c3c48f1175145e04288a70a2e2214781886c8a2f0bbc1c944ab9aee134a226c5d511290216042884e86b3123c7d68c96810b0d64156844d010a0e4e00c8136860b185463f408581f603dc25a88291102219c0428877072602440f28854810b12ac1628787025e0b8c18483050f12134c3e385170f6213fc81983850ca20a0412e8e6f016a0aa40424787896a021c1c988770132026c3c3878987ca21ea3c3c2e306120c1426987c70f620a04819865104ba097c0ff8163003d145e18483050f8e1ec48198651050239fa1c9c303060e12341f78392889b0ab41828309096a113464e87cb099e123c28b88a1060a0c2425a844d193a1f2c3b1c4d3099e12343b147858cae41d23b1c87710da41cc41483f91125145e1568305061212d42268c9d0f96134c267848f091a0d6442787bb0ee2145c3b1884907ca23a23b1c2d31d462aec17c451791c223c41698f5f107a0fe4476435980320d6444544e18c2a39f2194c2d309622b8442680411b0e0ca428b904e88470abc06e827321810d662118358889700dc7084423891612f41d2c309060e363a1c9cf6707290d6642783591142229c24a801906120c1444584b5115a3bb443087c70f921ec43d4844d09be03dc07d8899155e219a1acc2ad091612d418183091cfa185421187a90f92133443d83e307ae224c2d28876855b0064445425781ba1e3200cc3a5190a006424b825706060c2418387630f4e235a12bc2570726221425e88a684af0ab41d24019803221b412b88a7055b117c328833f0726221464288a1093a0ab425d887a855b0c24182881484af00644368c85074a0ab444c88812036095c24e88a084af0e4c12b830306120c14183888510e620a425e806d0ec221ec3c383e106b10ab600c8309060a1e4427084bd0cae1e1446787891196127422588d90f663274390881f055a235464388cc855b00647af8de31a0620cc15688b31fa223023c2c4e10f22095c43b87850cae12f4184830508961edc3c588a1105241cc449887307ee20b23c2c49d0f091e4624d878509c11e261c9801911a21e161848305060e12f432b87b489c30e4c44244df86060c24469439387260e9600c886c87270e4c1d28257190a20a4439849b06060c1c04783950f0a1e421c9c3a504ae0e4c1d28257107220d222dc30103050e9626088771a66095c260830309c2137c18284d917fe2fd43c48cbf074e0e741d28bc71662121c22a8c23082a115c615845b116a2eec0d2873488531eb4214478d8c3a10a21f4cf8d0ae1006612b887310f600641f088288033006443b83e9080a302a1f4c3e90d2a224c2a58303060a307c5ff8d5517e91c762608c5887d30fa4414825710e6006412b806d10f60f8443b84050e391e261818305108d1c7618183050f110fa6414889311321e34433825707d221cc182830704da01b438e8dd3114e21ec4428e73112a0bac2de885b0156031c38983cc8f1b35fc6e988a68e3b01b407d882d02361c743c643e987ee0f9c46d401984ae0e2c00c83e91096102425288748f132c2c5fb877917dd19ee118833b09ca000c19243e980321e2467f84c30716095c42584a509b60fa420a8487105e19ec2ea8ce9001a0054421467b894a130c20a848719fe00744a386e5112a19ec14f83a101d603a4071883f09ce0e2400688438206330c232483f8c8e0c94415482f9cfa390431e85970bf621c400e43e98032212c3c48cff07160fa441788a08f13095c00c8789060a2ffa3c4c2311bb220fa3c2c7891059006600c8257105221cc1f58c0a80331e1400c884304ae2374181830500da211e5898bf50ef22ffa3c2c78504ae211c42788af8c0639023c2c785105120e61ea88388f0b1e14177825706060c1c099887307d6229c16d88a1093220b43c3878d0f1e1dc41ca84eb010e3c5c43048ad86060c2463086211a211e164408493114e095c184830710e621ec25f83d5105220b43b1878491071944225484b909e095c423c873108e20a240ac8151b51211e1f58c26907f175400e482f898637b412b88731052216c1f582d9056a20bc178826d10cd20be12b876d0f1621cc416c303060a01b41ac479789ce0e221f4c4a5098239f472085150b2e21c400e85d50b66140468283a30712364c426439387d621ca092c5830c2a413a00cc25706060c1c43983e900320e4c450401984ae21cc1f48019109e17a41c5830505a621ec414840919ee229c428879b1d9e390442d8d250156354c29d8b5e8033239412b882d0f2e23dc59488e5093622b4423884b04f220bc00c8125110620fc06a8c82915b38c4417c84b1fee20ba3cbc8e50f2e095c416c3e910691e5e159849b06060c1c47b8797053e0b5445084a30d9623d417b479791ee239424d8303060e2ca44288a6f05a20b344568797072a024c41648ad85661dc43948ed7115e2e9c45648f786060c1c47b4a6f91ca126c1748851059a29ba594c8e5109129be793882e91eb1da42c18b288f370bac4284393856a12646fd425784ae101c20083d3072620a443b887b11261e6c45082b5093238023cdc39319ee229c613884f060a0c1c1698e4110a2160c175885b015617243cd83cc84af) (ReplayFast.packedGroup 6 0x1c9439187470eae06ac80c8a950c2a3812334c66710be19a21c7c915018604dc50e81b51afe1b1c56482d7071d1b1e09b80c3122a28740da86d309461b1c6bf8e310cce1c146bf88528e0b0a6416b8999150a3d747a581aa8da738c43338705115a1b4c42f89af15622b8c0558c3c90bf310c7b289a88cd326bc3348ac48e0b35fc382838f1afe38c438288538cce18cc17887690e423d744ba41b5943a245409b80c305a639042c181b50f36214c56a8adf07ce38ba429ca1d018604dc16981b50f3639042c18a6b1cd6292a0dac137018639042c18e7d0c2a3a0450e89151c6206d456a83e71c5e19bc56f41b5922a030c09b8d51016a3a041948e4109460fc40da466f90a635fc31989f3055e0bc43b4875514ae282406e88788c6709b41398ab8836b1a545ae8b6b03da10240cf885f036a0d0c2ac8521169a2dd42868ccb1d810e3e7188abf13460acc7f580d904e6125c1788adb0ed218cc3908e05071e0482334c49b1fd5175e0dd884c860709cc06e83028b03175c2c08ded08f6094c3378669116616cc7ee48b3847e41c23a2c0dd04e61d123bdc1ff04c5199e15982af1329080e36382eb05a63dbc3338e7d1c82189c318908d0fb223bc3278dab04064164426466785a639f47ef87c30c4e199a363c6c710be32d4333c7d90cde41c218ac3150ef6199a421c5c9108522b656f8c4315a922ae33487d881c7106407148a78c3a037477041ab812216440d548a18b9234c244cc60f01a6107a449c5ad0b3a0512445c61d01ba40622c4c5490b1217da443c4b701560fce2e483f28a83150434948859f9608fa20bc2c1093a163420b8e4c90f709bc4064845915617ca369c2db0da51c1616c8704906b0fd474548338b7a19441864749906629aa1c7c38f0122023c4c2438f951e02344d140c394d21d241c780c3122a20d442289c310f60784532487b8de21f8c436c767188e21b2422c9c3056a21ec3b686f92056130c73385bd14ca163c422487b85ee21ec6bf883c9103125480a487b85f209e4533487784f209cc5614873988e29ac36c84bf149521be25f8e2c90db29ac7cd8a4a908b17cc1f38a4a8e9307641c746f185b629aa1c7c0c3106a0e3c4ee86f1122a334c3b6870f10c2292c3a48a2c8de3292c669876710de29aa003c007064d0e3e41a80c3071e211200cc0190de1056e00c815a8003006400047bf80321efa3ebc0190fad138e00c84e28dd7006437546ed80321bb21c7c2ef17ce24541c789dd147a334c3b6870f12ea12644298a6710f609e463c8859010e295c78b89f290cf09e41368acc871f0e3c51e4855880e21d21c7c915016a277424c885319a638243b6870f071e35fc535879d14950e3e083887b14960e3c0558f1316d62d240368407134921160618a6510a60ad442282f690a70b644ee48458ed2312c7268a3c872b02ac2e488728187214c433839503c6030c41a8395122a40d40f489dd149629ac62a89c2872b25d41ca8a65122a3bf40ed89c2872b030c4ba8835122a0e5405a8845016e27747108a4a872b245443088551c3e1c94387839490ab24540468880872b299442a8a2c818721dc41a897503c628f448a8c630e3e1d644428c630e4a1e4c387871f0eb2023c24e839b0b7a277452580ab07b60df406183cd072a019c036832b062621b4516488593ba29ac7f38a4a910307944e1487b93ba3e8c5254877922a25d45328fc3147921ce2c683f119de17cc14a829118a121b62038ea090cf214c09948618942100443a485b8a8a1ab242ac06d1f5d214e41a8131143916a62d4809d1c25213e1b7853f1e35212e2e480ab1a59212618c88868e0b0b5c54c46d385b22ac22e7c2dd047514b62e786d30a5a0f2204bc7810e0a025a423c43f010e0c4c1ca484385b2061c77b8ee48f3b3f9c3ce8dd6812b0afc04a480184ee2002347cf230d1d1a9615d86a4907f0f9445e4835906a04da41ec2d7141120e66c486bc906b298c0f58839122a29a453581e514ca0fe42478835138612cc15f858f19da16f4626483994c620e448a883d03b629a424789dd061e299241ec1e91073298c48a84b903d629a441ac9c31a122992419ca670cb22822030c09f00c210d2417c2711bc1169e25885a6905b19bc00e482985a22142003c007083d2056164814d03f240da3ddc2db1882385a37ac2db056231046eb44d18dea325a1d2cdd119423112071c0e319650ab62688be880330ab400c849107491ede435887f08c51ed6262841509521b14365863d053e225c74c86e48f670b1c41347ad895213b436247a78c7642ea3c8c23f0dc51e3633a866b02891e263e884870ec715dc365426b83e209ac7de45178ba6160226fc2d91ec9132e06a884c891309cc6ff4193832a064c6dc4429912a390429d82d3112a1f0c300857510a5026e43888971d260bac29d85e08133026404d801e872741fc1d843098b1e3a5a183c6151959006600c82ad0726123c18483070972363a1d1d073026d0e4e00c82ad09720e4c17788a10ec61f1c3ac848910ee10a41d14489a0e620a44498ce510f510a61f788288747123418483071b1a132a042c3a31c81006600c808511150c0e157861d08520bd2042c4df109e0e942448517010a0c0c4508393113e229a3c3c4b1082a1904075843c874b0e9425b887a89bf02144424303910a229c41484c5055a))) (q (q (ReplayFast.packedGroup 6 0x3eea301c4b1113d0f5e1eb860313ad21961808b5a8cd30fe484f908a8c070f5c30182c90992102c05a8a390cd2243a301c3d7198e180c05a8a39121e291c05583e5098a2194676460387ae28e441f890e8bf7183480d903a87af17ec1f783d7122117ee30185fb110e25544978091132e2ad42c884d30f921e3c74a8aac932f12344cb492f92aa221c3018a6f125d255653588878c0617ec547888701223a240558954910f2a3c46884d30f8e1d644e38887137d2a3e46884d3150b1f246258f4694df427c71e45fb8c0623442fd89b309a61f24625904c94d723444d948678122410a2fdc603198e234405a886714d613146768c0b16e617ec0558c23123a164c4814a6b89a61f2462587c7188e219c6eb892394fe38f44e6486794d6219c4914a6b937e255672c8a529247248c67c895494d312dc25c8a549363174452749ab94ee38f44e3498d9bd625fa471c2c111c526260da8b008aff15fc1c444658b1a16444e5446388ca118a279c591012213ca301c603198e07ac164486d8816302a301c4c919e239043018cc710da33c4720892903d602d45b5848d016e25744618c13119e222a494c0b509921b0c5b586038c06102a480c9891202024c49448cf8616233a2bfc57f0555231e4d5898d0ba226c2445c9d90b8a279a436ccc7113e12c467846c391ea247a1fac27911150e8624283a087bb0fd41ee45818572231a164c6c310d906c62c081b0840713bc101421b8592086a462c2e31189298e18c8fb08497092c80e477986c21de250ec2e71e850e8623f83a0941309c47fe49f389221332401c2d31005270e16c89e2935f0b6416d89e693530b644f0487390e622524d1c2cd0a021b224ccc28f17bd21ce22685d310e509a61348c70932f33e471e859308ea36da4cac2d90fc5254e0488fa292570b842e886db0792194470d480d85622032329c9531256171c4ab415583fa18e40a2403f870e417201dc155007e00ec42640338066194a03dc0f300f621324c2c53708c5175e5eb8c1a818316bc17e8e410182175a4bac5c72161257648c89050616247a33fc67f1fe925662e48aea836b06d45d1494d95ca2acc2e88aea8bbf232c4f145318aea14cc2fc85de866714c4199489785ca225a4a5c2e319b124e630e8a5e926b13147b8411182222ea2499c415126a24cc03a4935806e00d421d493380ae016c6f748f7907e29fa309c41b0c2511960b384648c2719fc30948ef9a6e3cd447748f594aa02ac4f348f191ca119a477cfef020523b61b78377006e418a474d08717bd23966cf846291c70aec4cb48e1919e278246ec4e51b09236e146900491b302ac52448d78ff2238a46ac78d0d65234e23e87ad1bba118a468c1e5198d13fe4f389e5139e278427f89d6919f293c41f8a78919b29841858a5a919702ac52848c783e2036480348738c5221ca460c4151a8122f650c80ab13a522ee23e8f008a6b14fc29a837690e321c474940e581ca32ca45ac41508c6018c62c48738ce21ab42b48872915b0b6c16b8a1290c70fe443147d1987e334a3b1c7630fa1226e66690931d0921de2e889d290e7105426286711ef63a4c63584628d4b24cc352895890db21b41f183d7129921b64a983ed1295219e25b891090bf0644729485384f224e21fac3f907ea2b3a41eceb50dc9040608080ff003d1fc613889fe8f5b11f46cb46a592ba188449a44ff89721a9210dc2a904350e161c284fe8e0b141c76346f1881a0ec476983b48d8f186421346c387f20f941f78ad68abb0cd42ae836e8cdf1ab411086b28cd302ac5b540ef81ba03ba333c89b090d194e01a884c8c8306540de4633800a03cc42643b980b60ee2306c48b091a28ea2e5c33706e1138e37984e28a430c441fc88c6871f19f4129421d801e000c0794203847e175418641b5821a2e1a06bc01903be035a0d8c4b10405035e48a80b51aa22dca060c4b1058e395c73e85150b3a06c4361860d043a192a00cc0c3036a2dfc09980c3026e06d46f1891505a6390473e85830b2e28741c786670c2a190443b8633104e14843788a6b13863b943b387690eda311c3878a6710e60ac43a181890f1e28f452589f301220f6c25f85cb018238cc0d483971c4a01a406b8653003119063208a3d1496270c5338a5701223c3c76e4667818606d472080c3215204da1c7ca1d026e06d40618e811c6239042c18de3122a0e3c319c6f1147a292c4e189f314ae02441be83db04e6124c1cc8e3b1dc906d60da8a64852f09d47718fbd0e420a5c75241b5943a06d406186330b5e19bc53546338cd2287448a81b5026e030c26185af0c6607b43828e670bb61b1c68185bd0bb2199c3c8c7ad0fe21db2382c915143a19a40da80c3026e16bc319897503da1e6c16687050ccf21dc17c46338b5e130c7188fdf1afe199c41e89750c660bc43828ea31faa0a7c2cd87908e0b1da439089c31dc6295a369c40106320dc2363c3d3212119be5258ccf138519a650e8915018619a45358e410b061bc46c88a4a8cd3030c16981b5026e1e6c2d781ec871f39f430a82d30f3638c4740866e836b2994099838f036a2874533886d1db90e3e06182d3143a24540da81370f3639f44648e41016a354480b884d212e219c5ad41b594ca030c09b8e31143a24540da8667071e22b471886670cd20a6414b82db135e2b147ae80d904e6) (ReplayFast.packedGroup 6 0x3584326473b97b22e3c0898b108c4b18943dc8dc68213042432446c7800603b2322c44902310cc6157833105e918ce1b980db092e3e2a312c4bd1509188637587f50c49183615e88868bf71cec31245db882a23ca276c4151d39083e3c78e611099068616b82b105e206843b44207870613b20d0c0d903e21d543908121041e084c0d281a1040d06661758fdf0bb61f0c15085fb0fb206640a245fb8c4e339a2edc4ef0bb622ca2e0c59b0b5619f228cc26d0b8112c61398c7709d500ee16984b10a3200ea2eac6571b9a3e220d9c1b31b59170616d8f768b0b11a43d6887f0d9508be0f7822e8ae71054556437f85a21ed42ce8826831f0dfc2e08585031e15ca2d9c41111bd169e2c68b328a2f12f432b8c6d193e374227fc4110d8d13f625d8e70891b0b344284425893e10f206fc62101bd102e2d986ca871f1754416433198ea0852164c67d0dcd094e2a3854b06610836167885e818319c400e407b9c8216847d284b10a2e0b4c17480c1071e18ca005c07b00160f5c06b81070cc22ec20a3c50b0419030628b89a309ca109203dccc700f633c408b82cb19f607ac0e48253028e0304246425383d6002c27e88cc839309ec339864f039215f429e407b998e094c67881170016132403d82c90816169c2fd84ff13d9169e08b8cf104a6169c03d82c909a61f243d484c9081612c47f0861505a6002c4f6900d14763a8c27fca4304ee248a156d0591e9e041203dc4b105a60e3c03d425387ae002c12984ff148227b41568a1689ff030c27ec4b5059229145208f7f03ca26f2129c11700160f5c0f58a3d207612d452284fd0ce6094c4f689d7142e0aec139874c89fb252c4f644f989f2264c06e89a089f3036406d8abc884b175444841178016045c523431189720b7c33184fd08de338208bc117001633cc50b42ad84e619144874117855a045c2d3800b14820c44005860d084a13e44874311801641b43e38c470622077c4eb442580161f1c623901b1486195c6438a38855b40ec00581170b4e29045228425055a285a212c00b20da1f1c623831113ae29143e48c4b2116076c4de41178016291c212811719e213fc740860c89ff33c4212811707ae002c06b860d03d6285c27f814714863b6c330c0fb140513fe5218fe313d913f66e480fb09fd045e08b8cf1084a0b4c0058ac309fa3dbc2d3906d215e1f243e986510cae198c3d487711596051c56e8a1d06162a944ca8a9089fb2b0c16d84b900163e945418cf4884b002c5238ac3001613f452241178016291a024c41120da1f243d484250f961c643e387b1188e41ac6eb86510cc236643df80f70f062cb402481169587002c0f58a16929729141ac8a428f67406c061407b9c82168428b8fa5058a0b9444885d51b4a1ecc2d9894b033a001403d4633912217546d288270b6633646c1863303392afe07d89fe956719cc13f8e76950b03ec3318c6c847703ec32e823a932f1884806495d8c761ad211ec26d047924a613e8f90871f145c1c785a10d95002e679800a919b0f5c061486d84fa38523a6c2d918f514f675a85e10a7a10d22e7c0fb0b9d0fbe13d8d8a8017002c264813707de13240f5886c8b4f0f5c06b42038b4e04d2005c00b198d051e0fc827d0e99002e005820312ba0f5c0a38a8519e2123408385fd888e2ec2246ce7d0c7e39041618cfb0af2265c2fe8890840725746788cc7001612341eb84c9122a2a144948e4109623f8428a861507ae233472084b11fc214541018600919b145c48a84b5099e1f2c37b87c90f52246c4838a09119a242448988910baa1eca542c48d096a2a14267495d83ca242a494c2c910d9248e1408bd4919b187480646d58a721a3a279c197126d13364d784ea87db27344ca89e6861707e413e814d044e1b546f942a985520a8c115414787ae2452057c0910b2217dc0d481470191002e663800b19e20f5c06b81e5123e0fbc24684b5099a1f2462589231c82077c494400b99e207ac1f683ef001612341eb80d703ca02bc7b7901b1cfa185418581df139e1d844ed430b861e23343b089f6815f0f5c06b848d015e1f1c62387c90e862afc0ef830b13c627842798df4919f281c3b0c0dd1a3d111e07d890887db0f5c24680d70972133c0f587c7188e1d643e4891907da111c48844ff8cc63872005c00b091a12e426787c9189607ac2db89ab08ca308a185cab31391002e0ed81e912ba0fbc1eb80d7091a12e426787c7188e37240058a0d06162742005c3d701ae25740f4876107de123425c84cf0f92312c16282e30506233c4f089e509fe16340fc86b91ea2054c30a87270016027c75d84348ec3123425c84cf0f8e311c55f81db0f92312c3e38c4713c227943b089e2957f0c3c7c48a7492bb123425c84cf0f92312c4ae8f4707da07a448c495d891a12e426787c918963d1c0f4848d03b625723b0ce4d052237d2223c37d0b8a321c1e484470ec12aee2fe8e40957337244e88f89141d2ad632e8a1295673e244d94ab193c617445284a8385620abc54146e18dc2134a556c4a91d3e1ed254ac59115292a6613882b703e203747ed4a95856240c414c88868837106c7574a8f938e164c53b4a6f9e0604da1ebc3d70992408a49bc2e7126d024e47c8093120527ce16d8a7c932f12c4720908d134502562e4809492ab36ec64b492f994627ca443ced70126)) (q (ReplayFast.packedGroup 6 0x2e345ea415396e62ffc1df8c0a82a3065c404412f89d213943494049998e0f0c129812f02a207ac0cd81f900163f9414482c3088a01243d38ead00c220e4328906d07e641ac4c687c88093066c0fc82e300163f9414482c3088a0f8c83683f30f8e1f246f58c470092054c4bf8f7512f1054e0fc828902a60b8c16186831ea21c9c0304049a0da1f246258301009229e484589cc809341b43e48c4b0f8e311c7ba888f138e0124833419b85862acc0e441518016331c1e18253025e3f940cd81eb053a123c83687c9189605444ba81b4853b28441888a7e836b422c0b1419b83d604bc2228107051213240cd863b026a03ac0da810b02e60e020cdc00b025e3f940cd81e500163f941f1906d0f92312c222810717060a72180ca5b2116270214eca0d211626da0cdc3e320da1f1c3d884b51422297c07d8c6d0ca20c340f285bd07b905a621a8169044d04be0f5812e82a328341888a78825f04bc0cd848f20da05440fc82c30f9209ec6f58d0318960a7422081f9091e3c5c34880870c2a419c481887f137d0546222810702a20a760058eff19e10546247906d0f92312c0a88a75211627220a8c48f20da1f24625829d02a226da14ed08b141a054607d827102a1066e097800b0992066c77f81348337340c1eb8d031e2e021c48e887f14a505461808ba2825f07ac25a812f02a2123c836829d0f8e1f246238c4b1f12066c0b1c1e513990546097800b02a21f9c83686d107e60a743e387c9188e1c843d48f8914c20dcc7ca83051399054609781510ba6122c0b183f2853b29d44ba8a7c82c7231477687c70f6212d414e80f718da19440b18434853b23140b190b482a305445308311140d054625a8eed08221f1c62387b1157229f42278a12825f002c16184b502a2123c83687c90f52312c0cd829d03f209ec6f581e503f21adc4e089c912c613fc25780d5025e33ea14ec48f20da1f1c3d884450016041c14e830b1706281a185c4b508223b7c4bd844f12d10a7625a848f20da1f1c3d887c91896066c14e87cb0e321ea434180d50616297479f8a068617123c27f8ecd17610a764e089c9112226da0cdd08b057e0e920a8c00b0586066c29e83e314be41b43e487a906160f8c83687c90f521c8452f841104f607e4172800b058611144e5837312fa12bc67d8f29025e03547708fd70c2a0c4c114815100c219f42bc8f0a825f04bc14e84f71ae514f62568e570a7a1704186419b888a002c25a810703360f8c53d8a5f142241b42088752833712b472b8bb10b0603ec50688b31409058e13e81f9059a05a40b181650452089c0cd80e084a7094c06b46d192fe25d44bc460394f2273404a8a548a0314042e885c914f114063018a5487bb0f744e544418a0225e21ebca77123a272c413897c84a7331c1e1825303d60f5a206c56b0d690f5e1eb8fe51e0611041f988d1081a25d44d890b0881b29e420689cc88830f8c345883884a7331c1e181eb04a50f7648e8a5305f62842129ccf104a6234422083dd138e272c48188b9139910364ba8669123d0fce53b897514fd0f7626483d7016e02d41f980eb1d0a0f742068b6b18261b0c2e886038b8e293a220c8d10da211044e489b704e20a1c48180b5137e02ac5ab4441898a094c1eb83f3082a3c5c0758a6d08820e0c321889687e70fcc3018a4f0cd22442301c2bf096e02541d2ca75074a296a1f9ca7714f6247452983f314bd094e30187870ba6122c12945d394b62984290891284a71e1c30186b714d2133c3e38c4704a6293c4ba8a5484a7375c53c8a7d14c21b0c12944639952118a2afc27f1fd111360fe8671089a22542e98155028a157c35643ed932a0fb46eb89be9073123c248897c8fef294c47b891c8fcf124424589728a03258c845897c87c7123c2458a5e84a33cec48c83e3122107265578f7d039209420cdc19b0a010f0e4e783c3198e07ac3f389e7001612e47f289e513c224146848a6a8fcf002c7f28f0313c227944ee848f20da1f24625908b0d9b07944d943c3998e07ac00583c311a21b32368c53d12691b364f2890513c219a44d943c39a06276c24589e313c224141fc84d3050e1f2c37b87cd0df21f1c62382c307861f9c16189e10fee1b3430a86d113ce27644458f6d190d1b464f3869f0da23f4a3fbc583111617ca3f3c9e71116338a1e1c9db095a227c06b80b519d627645b985830be60f0c27e47818d1a30aa2cac4f11f810fce055825287a3100c41c41b5970206d21e7d08713110e0657f8b01021e2bea129c3e30b9212dc62287c70f9a1d2c3ac86f907e60f442d181c50bea0f3c02985490a96094c1c087f70f020b743f388a10b2915862b08f3c91670f8c2e485a291231044227422b850e08aa227c0fb0cba113a3a9c0fb0cba317c3e3475187ca02ac1e742fb85ba0bea29ec53d0afa231217dc187096e02ac1f28d310ea61d4423887c505f5221e1a086b28cbf19744a0461f87ca02ac74382fa8b9b09c47cc404985c2123c67185cd20d6197c30a861f1c2a0354024487f87ca02ac74448518cae198c49e482d909e1ab2413c3f921663a3234dcc2b17be1a6c60f47f592b22b9a0e5c66d03951d7e15887ba8423035434141a383e20adc3b481a30eaa08420d1c7670ed21d7c62581a28dd30aec37447d996062c2a3dfc04106491ee679690628f07018c082474d8a3e) (ReplayFast.packedGroup 6 0x197a024cdb120bd00ee52d8f9b1491002e74290091999002666381df012a002c1e189e7120a12e401d89e5022e03bc4ed800912ca365446889dd1366226c41a89d48013002c04a89e7007627941e180a713c603bc4ed81170576123c4828009070a275478a87c90fa6312c3b886bd099a18544e9828d085d002e67880090016123c0f58048814f123c25c84d0801700240058095198e41cc3fb4049814e0124468883f0972133c3e987710f8e311c04a83ed143101260538009012a01244fe8117007629fc24780ef0576298452a908f0c3e1f2451b8c4b07a1029e04a891f05c2029c48e848f0ba2338a053c095022e1694004403b80160c44004c09504a2238412888d1007612e400480a7136634244f240a7812a0c3c24787f6801300ec25c88d1001600242538251014e058c36889b282c712e404a830f10c612442c189631cae0e8a053c25107f2025433e81cf0b4500ee4688095139a029c01d85d314fd029e04a8a69074900ee04a80a711a209444e6825307f200ec05a86c3016e19f47448b4b034a168a053c00904a20fe404a84b5014e14841e184d30fa61dc426689d302c6279468486cc82c70f0c04a83f909a61f4c3b884cd13a61f1c623901b13c6202c3e740a7812a029c18289fc814f02544f38009001609441fc84d30f921f4c6258771099a289405385c102c5029e1fc84d30f9a1be438787c70eb202546ca897f088a132426380a714a90026005825107f2059412988d1042212e416e83c313b626cc2458c450da222dc06e87c90f96274c3aa87190dee084c4f1800901de2792004c9b3056e00ec0048e7d04d22742109c0dd056e187454c82770426274408c869f03de0b8c1408db484230594468825300160e2c12883f9012a279c53089fd139a122c07782b70dc203742698a7f12fe1f243e9803b0eaa1dc42668a25042229f40048e7d142609a630a826884230fe426987cb0dee1c643e686f90f921ea43aa80dd056e18744538257153209dc2e18de9042a104c18a869e82cb0c14128816504220f8c18783c313ca180c4ed421184a2002c0b284b507f2084429083c313b626cc68b881f09161b4445b89d113c600ec00489d284230fe463f861505ba0f0c4ed90451a3e08444b242dd861e20fc2458a4882cb12d41fc809514c227f4301816514fe25fc270876084a302548308919120a247c70b88230f8a094426942c58202119a150d02114210716327891282bf0f9448e40c5917a242a053c4a9099203142e480a7010e12dc18c884d06f61bc209acabf0031025666381df026a0f0c04a82c703d6002c1828ceb0b0627dc45989ee826b025400584ad1fc2185445184c50b5e08140f584c902be406c09a80d700760b140838b8304a2233a0afc095001612b47f08615058e33ac2c181eb02be094426987cb0dee07144f182770d3e20cc2d141c583d6094426987cb0dee168c2de85c9061a2944328907482bf02d40f58a75123209dc4618864814f172406284b70be6021c1bd85831eae121a04ac095009207ac4fd890713ee19a446889b4812b23440f582a11e06030c25a815f091e02540e280a7136602d425589be838b07ac05a88c316e5025648c8903120a0254488415f85423c0c061869505ba24744e589e507f2134c3e686f90e1e1f1c3ac874b14a615642e48d9b11660bec06381c50bea162c034815e85bb07ac53b42a185ca0a8467f8e51098a16f4371865106b2116c15d880113c6294450782dd1391116e15082e5098a1b8c3288359204a0f962ac89e486b32474400891a854302d406b82a107ca2dcc4f283590bbd0f9622d86c911962dac1f28a508d9309dc1ac88650ab302ac529445b88b61f245b98c4b119602ac72d8a5288b70f4c26942a1923a0d6448d4165925e3f22019c2730df90026004855b051a0b8c33b81650542400422d805703fe00cc6858559020919ce4c08a86870b15a420188490632038c1b7805b013234041c28fce8c3f01b430f465f8cbe257a2e8c5d112210b760f882dd0d91193e46c89da8c6f176431b88850d610b1672082c51e060b94141864f0ce6369475b8d5712420a840c187ad80ae0412364c0ab030e1ff22c2ce73054a106c14f8671112a16143d686310d910a8612e825f054205943e140df8822037a2ccc5991c25207e25a8c45091618746bb900c9017140433e89e0901327844f2902113ad1d4615a8e0c896f12dc3a844ff892a13fa3f3c495116111fe241847e8f6f186c64947a7892e3e52335c495132d106e335841a809308140244253840a094a3b1c4bf12551d7e3db86ca852f0acc14b475388f6234a23fc47f0ec514b625f852c828f00b40a346d1920a22a44b246918122291a33ec5011115156616380091fbe33ac2cd855911a9191e28a86468c0742ac77645d38c06279a2e0ca79211629fa2bccccf149115864c388fe8a7b24044a844af8a7e352223ec6530ba2171449644418b8a17ca1f9c4e50ac10f7671f880a814f0fe405343d78cae2ad21dfcfbf14a1004615f8010874b247c454897e874725ac4bf875f12f10e064d58a408627219c4b789bc8447088c6be431189920e8a093c2bd1f76049a072c41901c90c2e64e881f0f9d052e011814a860b132409b820503be0122180c58d1c690a761a68bfa839311f470341b5975211245fb419b97be043c5c94197975a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7439287290f26205c0df84df153e2a6c63e8a970a9a3c4454041bf84ce3de40df8de309f62b4a0dfcf5d0e4a1c3c047819904ce0f040df8aa08783047c14b8a3303323de41749091091a42044fb8a9d151609d4777435985660b5c14b8a3304de0bc43b487211eba289a14bcd690b4628c47bc84a51afe130c26d83c107ca26920dfcfa315a106661338a370b863de48158a3105d60ac44868199146a163c3f48efd144e25b41f781bf0ece1da451987b10e86312c8058ed90d7e343c4f58a2b08da11bc30a8359132228042278a2c8333170c7bc902b14620bac2618c35091a1b94371896d145227ac2de85390bb22a541f38a27033228cc14b827514561e4417c45c383b226ea2d1c267146d0fbe7bc8f3905f2280413c8d7f1465099e51483ef0746275413381e114610fbe1f78a348a9b09f440a43ef84ce28c47bc8de30a9a1b3c0f083ee8a9b2edc518826784ce168c2d7854d1375168e51a82b5188628a2133c2db079a3de41338a3305b609e417c8767188e37dc51445a1856a12a22cbc2710cb2173472487ff08da3e9a298cc29183e1a5c61545218b220fc42f9426784ce0b6c29082af04e60bd43b38c471f3628a2133c049146104de718862301e228ac4b681370a4228547e487230f560ae424b9085067e1854133900d140228dc4868283067e39740248a31144e28b44ea84650cf2171c033873b0a621aca09bc13703b628522abc049019d15366678a288a4338c44f543d19d0204ca1c7c1310c450c4e2608e5481270c4c049890e809307ac0244137814a0f44590404982661adc2f48521026e378c71885a51c8239f43008e810262165c313838f03c20b4c02441b3915e14f2024c2ed036621346c9819d009106ce82c81b28a4314842d085970e4e14f43008557050a1aca29ec1eb0265148629084a31f2d148672b8e410265107e3dc8f1a87df243451489d5144e28dc0e189ba87a30f444c143c1894a21d41f28d7f020e0f021f2c5ff11290f062618ded016a24344ea8a2901562d0a0dfd035019e06160c284a510ea0f4c6bf8a0105ae275473485bd03b22a3417b876d146a28c44dd86f918a5033e25288751afe130c7188e7d1d0239043138409073e0ea4243884d019e087420f81030b09061651881bf094a21d41e98d7f140209b416b80b5146a243451482b50156172437f87a11c161c445ad83c10ffa26ec2c18087030a0b3c78243cd946a006c51341c7803624620c6c33f0265025e0558cd30eda1be438787670eb21d2c16c801b109617241f380c7038e170c1e6871100d6063404b8ea887471f446eb435983f20b2c7978f16862b312c2c79015092a28ac3a182b505b2061c72286e9010e3c5c4f5430f84f20b644f5853d10b2186c5ed896d08e211b440286a30d0617c406a8a290c8a02ac1e5430d85b6168a11ac54d046908be504822f1111080e16183ee826f080c09b408381060aaa101c30d040603be077831084cf326c2c042038a42080c187831504ce14841889073074602441ac43a3996e0adc29083a31c82160c0f183e5030e39146e187408a43058c48c429da07a0a742908b068b9703ec50244e989d220da2a9c5951ac914f674d89ea87fb067c1fe853c87a3067c2e588fd011a26721c6c38d0056154c1e845758aea2a242f345d38d5a05f435845d190ce19cc046899a8b97219c47e45c1850e089a153c2a71a4217b42f78c2c8337066c5d845ab90a6250c136893c8b470ac442b82f48b1716ac45f455984fa3862290c34b161d0a761ab829c899f133c520409b9d32026a271c60709c50b2617482c889c30a7c7b044d38cc228f2268caab0b8a2ada267c4cf154e172456c44cf8b8e171455142a7986630bc2f88c12832b3e3c1ba419189860a9c0c88195107a1cf2266c2311bb214ec00e44c985b61f52263c415083a03ca25ccf0d210a18b420a84c10946395c243839f114a1a1c574833508110976140825c896f128c71443c185360a4c1e081c6896b0a2c35943dd87ba319a256ce311d0203ca255c40120f512a613c902e891f0a64768446587e2253a209c1df07ca07ac0ef8465091e0cfc48284130262259404680b70923202c59a441383be123c482833f0946104c0f584a909b6210424889d88953123c72e81311d71124640583e71825123e22d81df13c9122e72e859b210a145416387c30f1a236a232c1e503be26ca22dc1df03ca26cc0ef84130262241477e8964885f1394539441383be07ac4f043ff972e2ecc0878be087fb240404689a687f711944de858f14890fe65478a40842f03ec50640e19b761ae203fc0e100fe085a1f6c36d006e0c9a004c00907f50f9600489de87c700241fe43d180120ffa1e1c00914b10e960048a2e874700244bb4359801228fa18ac00914150c460048916861f00244e2430d801229c2182cc250e1230aa162c68505890bee3408cde85c30c6474280cb19763e3c2e5426984d20b76175873c84d322ac7344267801227d2129c2311bb214dc359425193fe28645128a1f05be3d120abc157144500ee01d8a60822f0b5c13381168427084c4f8861913f5084e30d89388423175c30a869917ae30720e7c591142d068e3ec81a318020d4c5f941a386ae414a0b2ce7b1019058e0048f1e82af285c50c8dbd1371045e15d81a305e503be0048156814f12f440c409590a2) (q (ReplayFast.packedGroup 6 0xb6c4898eab05ee27043b38c471492375c0ee89da88e7296c52f846f856a116e6218a4888830f64220445388023402228c4c109860c12227c26716c1113636a86e4886b12643a843e3893e37f21a1c34307c50c5e1a18316865f0d0c197435b8686137204bc35b012d0d561aa809687d70fac04b43e187c2025a1efc3df012d0f561ea809687ef0fdc04b435386a6025a1a8c351012d0d3e1a78096869b0d3404b434b8696025a1a4c349012d0d1e1a38096868b0d1404b435786ae025a214c54b012d00ce1578032861f2404187441b856240ba11ac527046909be1378dc4858b131416244038d9e11f21f9c40307e50e361a8838c87fb0b0c2e0430189320c021fcc09b09990fbe22c889887db144c1f640ef896e03ba17dc4c505f50f9671880ee815f0fc405743cd855e12c20d0c26d03410f06407906f03450e9628987be832b003c363417586721922067c7b30031030600c833f0185026e338817514de030473a83a5032a40d4430809b0a3e3584067864d0ba5065653783a5094a39cc14f82a51cea03046bf84c5079a0f047518e7d1c8216140678429083618c43af8329124210740ca43cd94de13141d284a507ca136a1e0ca6f1cea03040ba86710782025c2b786ad01361d321e0ca6f098a0e9425284db068610221d2cf030265026e5378e75018213143388873093e2ba420a8d61013505d60ba80ee871f0cf46cf811182222f3a0fecc59082a23920bac4c50ce235fc0ba81fd0ea6136a0fec67102ea19bc226856f018239cc14f82a51cea131420484a11ac207f414584b50ab61ac449081450c76206c2bd83b7029e3ea46ac43799be2334a0bace73053e0a94338828b096a05d4113413f8d9604fc36243118032395c061416382c60c42172c2e512310dce2bf848686b30d6444383730d690d6602b80cb020634a41428fe88213032c2b78109051a04c47e2895d1d650426084835906e70dd411b84011b0d0d66065834100c61acc141810282131ad41418289026203c4084849f09d901b60368096865b1b7427f8619092a0a443d588110d790c566cd809682870fec1fc40658a8601940a1430f87fa2a4a172c47d0ca6172449842b98bbe246a14ec5c713590a5e26885c70fe904460888b0a8347068c1bc809684cf0cb404b4095812a245211bc377053a025a0f4c06318b9078e8288096837f2fc4810419988a611cc22841919b4e24d209bc4bd0cae3922091c2df0b2d025e04b81be82431ad40ba8228812f025c0cc896d024228d470f81231462243404681e91375048e0908a35033225b44868efd061d048604b819912da04844f58d031456036c1b989bb0b5e289c091890c8243025c0cc896d0572375406c849b0242289c2d782671375025e04b89eb074a04dc19f8a37210a185439187ab0e3e311c0cc896d1a0628ac06d8497084e11cc0ef89d503d6385c5184137946a0e9411b84c303c61ca440b819912da316c30a81371e1a20ac0f58409073a29b209bc3a50e52205c09b8237012e27ac161845f073614e4172819912da1a3c0f58a310322319c4dd4237946e1ca440b819912da28d462d8615074a078c24f823709823c3420a882b121a077c0f289d513763964243839d144d08de51a813714661c7c62383a5145a3e2422d41e3826e28cc0cc896d146a373c5154137812e27ac09b8a350e461eac0f182371462077c4ea8297061f07944dd4297833225b416087250e8e163c7228267811a243211bc2890819078e0cc896d0c2a18ec13341378186078c1448137140219e411b86b283c7025c4f541379e060e9438f8759146e04dc00b81e3144e27544868fe7145108de0b78434812f0a5c04b81eb0e52205c38f8c47033225b451a8a31145a08dc51b8f7518ce27540ed89ba846f08dc1d287230f560a5c51a8097145a19ac515871f0eb6117c1cd8d7f0ca228042e789d5051a18da14bc237012e1c8c3d583a5033225b4842901b0c2a28b4133c7a7145508de04b83a50e4628cc11b8a35067e28dc37b90850c2a1e1451642378e52205c0cc8c7d12d9025e0cc896d0e461d5c04b8a01046e28cc2c083a50c2a186c8428a34846f3c0c04b8a0103d604de38f8c47146228dc7df8a28812f0e9426081eb040a099c14186790d621acc2888097094208dc24284150916400a04bc28305c6081404b82830cf205bc35940978cf21acc35885110cfe025c2048f0c812f066404b81370c99099e102819904ce03c41d2838f146609dc1408b8684cf28cc1d281eb0e52205c0cc896d18fa12e451a4237850619e447886b2837f025c50a4199812e285409883a4831b1054655418585b2265477a88a0812f099c51b8d69031a06fc2f48f79030a28cc08f818d03320b640df827905f21d9c3b4876b0eb2312c38c86f7079a243411b8a35052e3bfc4f5830f192e11c404b8a28852f06fc51a8315137506367bc84c3037e0bbc84883d3031a28cc6b48c351cfa390417486150b062b1c17c876d0ed61be437b85f30b7a404436f418d9ef206fc2f480cf031906660cc89d4837f3de42d181bf206a28c211bca35129228aa0dfca31052e28cc0df896d121a09e40cc89d5144e0b6411b8a35093231e476e885914561db44f58f170e1e021c7d18a28846f06644ea8f791bc639044dd85830562061c0488237101906fe486835914020a5c5198199144e) (ReplayFast.packedGroup 6 0x4240b14017802e058a1acc35902c5109621281628cbf380c0b1465b924a058a060c0c102c5194e850816286270c4c0b1464f9ade058a1fcc3f902c512b62568162895712ac0b14645986a058a31dd07b02c509a6134816285bb0b740b146379052058a318c85502c5188e4308162803b00740b1461f9192058a306c79b02c5180e43a81628c031c740b145ff94c6058a2f7cb9b02c517b681581628bbf35fc0b1445f88be058a2eccae902c5175e41581628ba7313c0b145cf9a7e058a2e1d08502c5010e02181628b8341e40b145a39cba058a2cccde302c513ee27d81628b2f393c0b145859a86058a2c0cd3502c50cfe19f816287370e6c0b144c18982058a24fc49f02c5130e2618162880b10140b144018802058a26dc4db02c5136626c816289af135c0b144a5894a058a251c4a302c5128625081628aff3c340b1457985d60fa22b8d0a502c5159e0b18ee7080a16622afcd5d079d156e50b858d143d0dd600d8a3883c70dd40f1455782c612941cf909a8a9b1b4c0b144e38c763252105c1390a16138c1054349869215c22a5c66d1fe9150e1338ba48a5f122401d448f9b22123c783434380da0472098c13102c502061a1832e80f3020403c8ca6809b01346a3441d883a428a14bc2971299149e15c8b7a8a272c4c5fa8355183d0d4e1a48c9084eb0d4c13a440b8d96102c2c5840882430a0c161863b03f2048226ec5c51221122e245816f0abd09360f581df120a243c48c81e5049a240a1d9cf6b0cc907261f4834905d6324426e86de835b0ed40e483b3035a0e0c41890a287d30d241f4423b85ae08ea086c10d1645102e251840a8a232f845e48347179913fe1e9840700da3caa276cd5f10b9137e15787170e321d543b5873089bb14cc6b0857089ab12fc64443738862368a041c08306e5134606387131fcd0c5e1ce80411a5e4122017c02f0fbe1ddc3968ebf062d133679a8ff102091316085821b1be50d260bf85670a260ccc0be85671b3e3e02199cb1306662fd2027c52f009d0cce1a48bfe80a7014c199427584ea2fba25cc4551bb112de30d8954871313941c4800d19850c2624a8308896b29fc7138a7a8963321c50c44a786821c0c12d435386a60d141a68b0486a72c241a98bec893b352c6ec86e6839f26e40e78a1e8107020c243413f89e21394846813e8713139c18f8388889b1134371449b81b603744b34357983e0d5c605448d97ea302c1a98b12891719e4446448588521a8223ec2670331046e036811a88e70b2c67d446f96262ffc1a78c1e84eb2c341a48bf882a3186c13a901f05f10266200831901c60dbc0d1805b00e6026400f8d0101020542232c39d1a5d0e4e2538392880f101c807445b81a63e3a0dac1b51811110e04e813288272d945b0834b16d90f0e110821c84731304536404f809e08e422143438f460d0a186c003064d0ace2a3865b0d4107766188c150bde30e20e2cb9f179611245ee41b1879e361c0d141a181f6172c05589d0830f02ec05f8af0824f00ec50d812703ca2702093c1b114be06840c389130076286c1e1813112e6127404681270b1e07ac52d41b18342061c489803b14360f0c19f8e5d14c2160c0988973057a02343068e45024e28ec3a0846d20e6311c70b8a5a834300ec2098a1a80770f0c01d8a5d0342296c024856b14be0ad40d88a3b080a005c52b81c514c20b6c5f485191cc612f43b38769140e19446238c4b050a1abc36c86150b7a36fc68741c5807629740d08a5b078606c451d801714ae1014489902b10c229241fc80b5038a099c1f08b5e836300ec52e81a114b6012452f891303621fa44e041b18342079c52d41a1878606c42c181a1147611f42c884a318e627020d0c1b10b0617a401d8a5d07860acc1f285af1c8227c44e0897303ba06845308d7f140d0ace48983c314be0ad42378a6110c201b422d41b1922606c403682b314be0ad4186845b807629741e18d7f0136281c52b826d1f8e03ec38d42b388b600ec52e83c307ca16bc7ef89f1138209cc1598a6104d2276c0e2884314910ace159891288b7244c0d883f700da00ec52e8a3b08fa0f944f882af08ca25cc22d8a6105b613ac3b6870f0df203242f980910b8e11ca22dc03b14ba155c1e141b185de116c51d847d026600ec52e83e513e20abc1e1891307e22924621837d14c235fc04d81b1140e295c4ed81c5176a12ec3cf8fd888fb28ec4898a5f00361fa416c8473938207644ed445b8786244c430830d94c20ace16d8d91149100ee13c816505f21d9c62382b300750bde1fb84290bed0ace489816514b609e417c876d0df21da4625872107860acc51d83f11eba40844b98a5f05a639043cd858313b617cc2e48a4885670f0c26182b3016a075473342b38786130c489816514b609e417c876d0df20bbc52483e705660bac73385bd0be604cc0ec8c351382163c52f42b39226059452d8a4907ce09e417c876d0df20f0c4ed81c509aa2dac200842882cb0f0c0b28a611dba1db438782b3206a28ea159c3c302ca2984815891313b629244a982f682cb0bbc09981e102ca28ec2d282b314bd059613c816514be0c3417bc1e71381059648982db04f23c844b983c31bc6270472080910b0605940f089da8567276c1d18a4883bb07744e0857914b5077615983c303ba378c22d8a5a83bb11cc52f849d056a))) (q (q (ReplayFast.packedGroup 6 0x232c76e8eeb0eda1b7438781650192166404889be836700b42028a39080e01b429e83d30092294c3f4849917d226fc823876d0ed60b3c30a870f0e32032404385c101aa0474132840c80f7276450c82d9005a101451c840700da14f41e9807b05ea26fc158809101921c3c3b682f1036601240d842f587a6101429e802d080e01b450c89d9147201ec2cc82cf03661db43b5870f0e32032404385c101aa0bd4502826d02390bd601684070bbe06c41a141b39432294c66989d880f7031c387876d00f626fc2cc8a53056a3b7479c8a510bbe281203dc2b10df63ce4529807b140900b629e802d122224140d9891f0dea079c48141b3920a0b64202890f12220df429e840707a60c4c48d82790366247424c82b518f20bd409387690f1e312c64b8f73120e185478b80eb108d0c4e04d83f90bbe030408384470a85098e0498b30846b1afc43e40058346001411b42278982030a0dbc69f0dc103360db80cd1acd08263bb8f4083630ae413c88bc830f3b34533416784da09e4507412f8ac209e42e840bd965602ec05e8aee80430084067c7130c6100860f58021025e033c1428fb6819f101c3278133070a0084756857f019e04cc25980210ad2012420382850d66194433b884f03c2079c7968d87016a39e40b381b106c205b40c341678ca212cc1a08167030f2eec0c38209044e057c34c8e631215089e5b283bd060d08263618b71044e08245aa8b4f16b21c145a9422796762cf459b8705167108261048b65077a2b020c3c187005a288c50c8a1713721e544e941878aea16f44d7818714fe1b6c412877109d627ea0c3ce630d862dbc4e68593148d04be01080490ad20a147f486b30cee1fe47db8407026604bc1f981e703c21cfc2b388d70c0a35740968d8303f2089c155817304aa0f3a097c569080e336c369841e821b130479b408980ca32bc031826280d70ad4437402d8262242a010c021123e14f40988021080e129426d890b00921b4c061891d056a12cc484866304da1322010c1e1080e07ac0108323020d00862038021016a0c4c2038021195a04bc28d8049018615a411a817b03d605c40f3828b00d600b45dc81870a1621243268d390c0a3c74593406b961e300405e8b6c805b01240618569080e08d4010812f02f608dc656851b0d2a17a4283835b0fbe142c424864d09e234e46578605008a087478e8407165601ac3968139005a043407c8d0d01121bb2285cd871fe601ac37883db0cc101ae57e80bd168500b6035802d15f104be11a840711d5008620380210e261b4a010cd3b080e15a430281eb109e04bc02480c3046a1a9c3288107016a1a640bd82370a6a1a4c65784f7001a003c0228d3d0ce61504424828b02e233547f98021030e2c5a010c50b16e22bcc58c802116d915060f385b8846b15a40248695080e17a435987f90ca21c4c36980c30fba34ec2a085350a7e07ac3028107016a05cc5dd81e715120e2c34c8b650e2e2d5c38d8b6316a2141c11a471b80a20ef40048b6c8e2f2d045a38b450e0a2cfa34cc69902bd1c4e252853c821b2c7c0868aec8d331a64361434797fe0d1c5fa46e9947202ac4eb46999cc622f220dc127123a242c34c891a87d71a3429c868905ce34e21eac6e907aa0c1e1ec81eb02660fac1834165943228e45298a5105b60ad424c827918f20bd40b287691896325c7b989ef0c2a18d21f5c4a507a61b4a183c13114320f6418380d707d6294c2cc89bf14a209e420d43eb856a12a4528430781ae12f41ec8049122228e452983eb09321fa44df87130ece1da46238c4b1c4a3dcc32883068e270ad416d84eb19a63ce44f789d918ca2812209c33f02650f6620983d9149e104c1ec83f11221104e520890f07ce28e21ecc3d907b6246200bc0170032012425086030ad6078435980b50ca2104c0af86c31cc6031237fc49b024d1bf610b8a648de3294c50c891114721fa44df46e987aa2b641f589568dcf0f7c1fb89108dcb14cc6a746e3826203c2370c1a30802144a36ecd5112291b562e285c9131d0a5e15c829716f11b4e26084da889b130c22646cb849a23e21d2c4d7062f0c5c1d244b989420e7425c44e58d2e1b2a186c33b04621394186450f8a66143c6a9857919811b4625f882e8d9b105482b434d98162c4c1a68bfe8d97181c02740f5894603d2364c4e50aca0d22363c533069108fe11f801c859313bc27282c919751b1600e82dd0a3d19ee0d1867b046d0e2640489d286471304190ccdb09b50016190867b082a130424f848707120c943df800300090c8666e832110fa0c8c2728ec5046d0f561f083d5121d1afe260849f1265099e1338bf68af3130c13485788d7b2f1460c81c116d9199e4618918868f0d1c60f43e394320f9c50f4005893e0f8c00286668d730f7c1f089188d5f1284640418d8982063220bc97b1486105c528469f89820d241a989848d332ff4484468f85b629dc6c88a528d030cac2ec467f882a19a233ec4c1207d063624f818c8ce72c6c5b480bf15e919c643b8a18868b2ac453e416382c62fbc5f5834b17e5058e0b18bf7068e30020b1c34506a22fea03cc07902c5107620e81628817102c0b141ad835a058a337cca502c5114622881628cdb41f40b140998132058a335d0a302c5114e229816287c70f8c0b146698e5e058a11cc23902c5019603281628213) (ReplayFast.packedGroup 6 0x1304146832102f6012c00984090103130425084db004e144c22b8d9c800b1024002404b8096130414682850d560c8404083170ba6412469b80268103060403c404b850a012a03cc0271b3e0cca00fc07300e2007a03bc41500da10a435f869f161d015625184c1033e015403b86d306760f4c03c8e7d1c82355c28a85830b6a15dc243840f082a29846128a55033e247c3488a4716620df42498f4f1a2a1ef41e38b7280f301dc19d819f014a0c3c598407780aa0bbc099805985a639f472080591ab6206c2e040598982128c26d8e4105a6102401385570752115c2e08d1306650156009865280a728342ef8a7880a30b9c3bd404f94a212a452a404d8d9a19aa025c107004d0126230821e808b2ec401a8bff00a2009c004836d17ea01140a9801707b20e2c32d85cf09861b9461281790a520cbc5dd4045804e00241b680790ada0f62004c03500122ec460f8bff00a205cc05a8bbb03aa141c2a78c24801300d4013836f1762307c5b9804b02a62ffc00b852507b20e2c0408009017617c459883ad184500d6013836506ce0d84015817b004e2ec442787030d361acc12f81868057009c1b286d3094a0cec2bf836106ce00ac34a8c1f18162fd41ec85e902f62f7c0cd803916620e340f381eb025d00ae0138367183e009c1b286d3094a0cec2bf836118162fd41ec85e906b61f7c3bb872d00562cc40528039033e066c7608177177500a61ec8c0a804f013c0bd80290086009c027819b006a0ee41a34043809e05fc027802702c6016c332804302f6065a021c0271762013c0b1805b0cca010c087804506a205ec5e44045804e013c0b1805b0cca05ec1ff404397120d445cb40278052013c3bc8027009100a60bf804e804f013c4a2803717621de403a800d00b21364013823519920c9418880fb0a36308c5ff8bc71776142461487370e5a05242958b311a0e2e4a013c04f006e01d402c80550ef225141c583a7069a009c222866d00860c9c2818c2317fe2dcc5e38c1f16622eec292807702920694014872b0bca1dfc0268052804f136426b804f006e01d402c804500aa1de44a28bb106222dcc1d380fb01f22ffc5e38b310a12112409d80770e6e30ac37682f1004e2e4a1a6c4d7009e060418b819a809f013c1a1c34d091a10341ab8b12809f013c2898bb11de6206c020851300262c4c6148c1f069e01b45ff89191d4e308c2f58c2520aa10246a58bc7097211142728c2a809f004c027832b06663bcc7c0881b008241243368343080a30ac3548352809f2ffc8378445002608c434a8bb11f021aa43558c2b1852181c65f804f178d1036399906f000615fc824432f9e823514197440788aa32c2202c4491761100e6a687a687e7018c69443d582fe0d1a1e2c39d1a0a146c243842d000d0f0620c8668872318242c2438580260e7c2db434b81f6111c4db808d12d10d0e00c85c301850cb632b8517065a043c6e0433b88020cea0eec919012a077219dc4a10da501e603c8c4886471a0c099427586e209d218ac2870dc50c4e171848a861b16dc05283fb01262c920a5c50702950c1e263866a85eb19540ad42f1873a121c2328e4a853b0d4c363801c846314dc1a44227816a2d9c6068bd318221a7415c41cd88521af20b2c4f71ff105060e680b4823f0d742b840cf918e1b5414e898a818f237455485b68183100c61240978b96292a00bc0130a7a129409886d30032005c06380c1019e295200bc1310182033c00b85a5012d031e1838c0a8183030426080130e26136a060c0c103d6031c00c8013002e336c26d84c3012d031e0a08132818307ac00980170d2a04cc060880f1a960f0419d82311bb219ec302800d09e214c469e85a5061a3c5c32340c1802601266058bff0696307a00bc017023e14f200bca510092004c06384a509b6089c5288021002611140b28a5103621114010801720de37643568437101e36cc77940178026031c25286030042005c1ea8c0a802f0304009802105e205ec00b42f1802600841a641b1888a00840d8830d0ad6004c0108237036700dc39c817b0d6906c6010801302cb0f042b58162818f04cc060c13112e1025e50c8a5504f240bc15a8a5280f70f94078402d8812004e0f0853d0262101c202802d00da02d41e9807b012e22f450b89d30026288417884d11449004e2038405012e274c50b802d117a01ec03680b507a6031c38587591fce289400989ff04e22d5c0bd8af2812f01ec2038405005a01b429e83d303661ba4055809703620be4252876d0ed61c3c38c80c9023a021c04880d518ae26ca04bc405005a1ba4203806d07a601240af8499018226bc47a84bf17d2059482387670eda03247048615188e1e2c1c886d90dae0f14328885b012d030604d83f90bbe030408381a10a8506ce016840500f6101c03683d3018e1c2c38787590eda06cc17a83130026283c1368fcd1e72272415a859914f5004e261840719fe004c06085bd06290c4e016827909fd0bd676e8a7d14863f9c4f141b38e1a1e3c05a804902ca06cc1788a471e22079c4e642f181360fe422780c0836729fc04d83f90bbe03040838a1101f6150a0b2c70f0eda1c2c3ac8be9148a3f9c4f2407b880e00b403683d3143201ec52a8165018e1c3c3b68edd17d229440248a5282cb01ec52a802d080a286451c89d9080e01b429e83d30366)) (q (ReplayFast.packedGroup 6 0x16e2608bab036a016c5be405f898203dc0da8c051716016e0ca8c5c801f003c261804914f101462d78d7a809307ac001404589ae0f84260806d008a203c585404587c2099a01dc3df017e099a007c4c3123e130c52a84d707ce302a006c003098201840fc82c304f605a2001c003008a130400c84c3001a289453e8279001e01240f08a7900a2130c48f827905f21dac38c876d0df21c3c3b487550e860b9c26081611cde287412d80f713fa07bc0ff811b03b20fd43d68783139a00ec057854d148d01462618a79123e0be43b586f70eda1be438787690e8629541f3800f14fa194424288050d4218542a2816103b227340578a4708023472024c4c314fa1304083868d142603ec5d0400f898602d43618b56801b04cc00684c10032003c48582db04f204dc30a8e7d0b422472007c00d0006003c021c27917bd003e007801700260034260801900860f841ed856d142e16a42d289b91446315415f89d3065a026409340438982006400680130006011402181e1016a22f43388b668087195c0098c150b7a0c2c00b80130cae1304261868d1bb60fac69c86090c22058412c80f708fa15b468e400f898200640068657008a003c50c8a1f0b8a1142014c7091825003e00684c11dd60062006c0451236294451082db0266003453a8c431b220ad42c18e4114f500360228a2114a2003c53d83a30019003e022891b026629442cc85a51392290c0e1800d83c2278a001c0030265002611080ee8007000c26b84c103aa010a001c4c3001a011400784d70012000c260817b02fa05ac47582371a4e3b2c0148049051e01442e0829f054606e40f6842f1a92075a028c4c10986010468d821d01e632c437780510a620a5a024c17d0982130c13e85ef0d1a077405e80b503a2017c03f40299bbe17bc2dd400f89ae00240018045098239f40bd800f11d63c74426822107863a3c657400f82fa08da006c4d7000600342d2832911d5003626b80090006099402284c10032130c0bd88eb03c2079c78e80b5001e09f42dd80bd1216247c49386a5205e0032007c0b509ae000c02280bd083500360f085268013002426b8e41001a15b4302817b08ba08da006c4d70982041c1248003008a09f42dd817b02fa08dc29881e9054e29d2004c00d080211ec24183b5075e000c6ae8ef318160fb4004400d8006130c26b80290ada0784302817b046e14ec2f384e70219000e0bd84d702fa068c02480030632009a001c02902fa04cc11b800300920114260800d0a7631740f080170986179c0f38abb1e9e3c5c0b2853114f629f44f183a3144100360d181e1001a10dc779400d816a130c29882b9068a2dc2001c17d008a1304261848308f6120434684d7046e068c2038dd90a7e0034007800306323594344842509ee016c13e80ed0256090c0f081e70339016e26184c1008a08dc29f868909ee359425784e90e1204cc6ae8e7d0b6202f41538918809305f4260804901120c646d9805a80930224260848100921094694806300b50226260847b090210ec1f981e2809310dc024805b89ae08da024c4c10672041c1248241048a01143c18089002a04cc13e9077109a1652022c0450092016c05680d109ae012c76180ba815b016c02284c1015a203c4ad8365109e1aca056c05b0092011444386b5079e10dc26b81a280b7012402284c1090611ec2408537067a41bc1af8caf00420d8c21c80630d56157c0888d0107b1012602284c1009202fc02d8537067a1aac1af8caf00c6072a02dc0450092120c23d80ad080e0d04353805b1f0102b602286b3015a034601a84c1045502b635984c10456135c0d186b30092130400c81b1008a019426180bb1de6302c6ae82211c26335476586ef16e62f1c6128b31017a02b205fc4c10096094a024c0450982012483781968093011406884c1003206c426b80490a6e0d7c6578063017e120c23d83b10051072e26080190362135c241847b0abe04441d883d88093011406884d709820064241847b0d6a1ab40d18049080e12bc0078bb11de6335407d8d5d04fe02f448440d189ae1304407833d12b620b2022c4d701a2087c06884c1003201140bccbff080a30aa022c0d10d5201147c040d18266135c06881cb098215bc19c836f042e05e4831421781a2072c260856f020e0a1435a4179898205e406881cb0ade0dbc18d8107050a130463486b30ff21c9c10b864d0b36390210bc2cb02e6362a0bcc0d1039613040838339042e05e42b7823682f310040bc90630d5a092435a421781a2072c26b83708397130419c88070396135c13a41cba0921ce40cb40d189ae085c74084c1020e0ce42408021039631a43d6856f050a32cc334801501a20f641b5831d0d6609543938235059e16dc0a18c0e846b17047a880a28397130408381cb1d021204764847b046a10f426b83771f7223a211ac4c1020e0a142b7835884570a14083421f846e00246054217898207564038342834b04cc77980eb051e3e020cbc04b0d6905e61b48cdc82ef0b0c1154163820e2ec20a9c1070bfa24520a4c2e703ae04ee6628486817f357477940bd827602f459580bf15ed04ee05e8b1c825f29ec3f48a42808b011460540f9818604d4269821701f622b400d8a108177012c01080288097012c05d80f9021f0d1c41d802681f302ec025846e817702ec6d980268177) (ReplayFast.packedGroup 6 0x9a404a85330a3e05141c183330006001c24340e7800612841a383c5032d033e03f8065018205fc0d983468177342c01340958b3e08fa03fc0030026030403581c9018211bc04a807f00ca0304250844b2112039c04e8683059e13b4067821c812b03041a3407f818205f40864065812a05f4009800300d6030404a806500fe1b1c21981fd20de245401482ef0b56041c0e2406580060254060807f00d600a4177804b003a1ac405d85330c520e0c216844300c9025603f80c1012a012c3594095800600a4177806b018201fc04a810f08de32fc67e849d1a960bac009891912360734482410f901e043204ac0030bb2316445a8cc31af20b24191407f802603040358111021e15141a9807f04d200a406085af012904460608dd9068203b2087c0c1021b043c2374109829a1382079c319080233342ae820704710036001800c80d7004c03589190052247c48182b118862442035c013005203cc48c891f0b5e244448e85c500d504064888907055e21ba079c0130052247c13981d905ca02dc4838013016a00a413c89191222246c48284bf07ca1eec5b882b502bd039e6b480288183000c32d409580262464488891d120a172435c8378810303dc01340298052242c00980c1012a0b8c00789190006004c32d80808183003c48d80c1122a247c32b800f0026246426e83048183004c48c891f001e0cec2148c1f0d8e077c06040298052242c04a891f01ce0cec0a940e78026000c007829d123210a422f84a109b6039c01383411e4a1164077cd9d03c5039e48a8107088e2eba04ac00f1235020621483e9183d00a6485800f1236003c3678095026203bc04080e70b5e00a44814081802634dc20a80db1a161a7c04080f281b7100406d40f380261054685869f08dd03be00786cf01da0252073c0ef11f6039c49d40ef9222049c368891c81db0cec01340e79b9e24fa014c013001e246447c891b122224241ee84bf05be09c432c891d0052392206fc2cb0f49028669c8dda8093012448d4095812a030a01ec003007a0eac050401383d6004c09940db85c2041a06cc4a1035900be286802e81a3128c09f405f85ce017a067c14d0989033600785968187003c3c040bf801e0e4205ec5ed0af102ee2fc850e8167127c2ed40af894621aa056c49f1d3d02a60078584802f005c527408f894631ca044c60b06e501fe2b186c880f7127c21c406589420eda030c2730661017e0b082cb125209f40fc84f301ce040202dc90b00a30b6c48f404d900e009a009c003094a004c26d4049825e2882015c5c507e216346c8829119dd008627a811e801f0a340018131001e008402481071a6e00ac32d8f250006193c24f88e908ca2304324402b800600843278013001e0124083802b0811012600180210c9e009c024866d06ca3e02024c1df0042406c00780c3007702d45d8844703422dca015c1090cfe0dac474402183be000c02886b30056003c01d83ef0cb600840988049020e23bc36586750dd201340f2805b09460b1c3c4405b8cce057c2db85a6809b000c01d802b0092196c09886cb0dd201443598021045a02dc04780cf1849012600180510d6600ac01d865b0042003c098822d11de1f9405b8b7105ca033c267808f163100ae0cd800300a21acc35a803b0cb6003c09880f11ed600e411281df1a32060c0f280731d6602cc00181090092196c01081310056030c0268b1906962ec2026c1310d96199c0d0830c805700ac02640518ade00ee098803b1ed6003c65d80268077003c0138f2511d1003e001800f0cf21acc64c81fd001e19e4359816f0006003c33c86b319320c4c2b288db0d620b8c2a5864d05fe128c205863a801f000c007800d00a207ac01d405182620794052403b83ca04c401d80490b6e024c0a18b2e809304c480d807a8077066c007c03b00060144024865b0042003c2ef87ad06d607940ef80d303fe19a40b983fd016e04c4266805f00b613e42678b9880bf02dc1728c2480b702dc433849080a3000c024865b0c9e00ec02b8c990ade3d6c65888ec8093201c01dc8e9001f0ce40988175024202a2006c65b004d000e26080d70092000c240800d1232135c0988051122223e401d824d001e049c80d8c950632267c48e400f80a20034001813111f2246426b89110076003c2e2862512120a0c7ad81e50c2a18cc4814051801a003c028891b0982130c32b830480a3003448c84dd001d003626b800d181501160b690b4801b0034001813100a201141f383d9000625e402d812700be29dc2e183e50c2a41144fb405f892e000c06d841109660b0406f862b080627dc38f861505121ec427e86b10776220a02dc9790006120c240901b0bfe138c64a8a770b0627dc4718615084101461ec800d000604c452783f712e2014480d855514a50146001813112e2049c06d805113de0f945298efd172626fc64580030b06384c17e80cc80a3000c834904514a600a630a85c2801b003400784c10006130c5288657060a077c405400d8982130c00680290d1a1c24605804514ea0f6400182e3098201440fc827b118a05041de8065094e3e42028c9f7000604c4241848112f216cc74d812714ee32cc0288452805300340078a750cae30aa006c0030262003c1f385c50982130c0148c150982195c3318a0f12f600344fc80d900be016c19c86491715)))) (q (q (ReplayFast.packedGroup 6 0x1c020ccc0030859065e0098003195506560018802831f379400341898006404a0c1c189000d05d67e1800682df004c38341699b22001a0aec0131d050566732800682af1fa40034153802611aa0a4cefd000d051e0018e98819b004c06641438026354a0a0c00308cd04fe0098c8c815702ac00340918122001a09ec3f1000d032606480068277004c2ee41378026178209ac0130b6904be00985b6817302e4003406980d2001a090c01314ed047e0098a78822f004c506411180262782087c013143d040600989f681bf000c24340bd8026271a05bc01312f102b61f380068117004c05b406f80262902032c00309b5014e001813a80a3003c029805080b3001c0368027100e2c4a029c007002602b44e380530fc61da4625805914820e047b2809107ca25e44fb8e811cfa390405e812680b3004c05689c700a61f8c3b48c4b0ece311c00b8d6b12f201640458a7714f212fc71286d90ca216f40328127091212544fb90670c2a0a2c3584065800e004c00b808b14f231544f082b105de0194506851900321a2c2ec84150c0227dc6ee84250c2a045a032c003094210ac434816100de0a1402e8d8100c9014e00982db05ae014a05ec6150b061d12056c01303b2199c05a808b10163e12045c0130136177c08386fd176101460098a74801f004c028808b001e29d2045c133002601440988a1e80cb10540a4405180a204c45108065011602b40ec808c815b001c0098003142e0fc40328a25094a26e40e78091011e3a0473e8e41024e189c84688a50926121c2078a1906fa12fc3de408f82ae001a045c0510262288404781d90026001c0288131144201945128a190b8a0f8c04780591372288c2c782bf1a5a004412888451e0e11c424a82990fd61fb43f787c1188e1d643a18c4b0e32321c29687db034e1aec3288607011602e410581471e3221a2047c13100ca02360098007144a274c2e380b5117a3e12037c42b0ff621a202cc0130006129431d8e811cfa12ac720800d00b20e7c3f940658bbe026c02dc107026a2ec2028c133000e003c528897b00a2272477e82bd011a29ec19f85a314fa160c2e2848e80a3001c0078a5100a20cfc2d781db14fa290c3ce89e280a3001c001800f14a20f9c53d841700b6117c67681db0a7202d415c805116d5016e009800f03b602d405b829680a3004c200834900c900ae0098a0d140a284c501802b1421011e0098a191446289450f802b142d010e0098142805700ac003402393f214bc53d40078046242c00381310d9500a6009829d183d008e177802900460f4402181268047008c48d40439222010c177805b123e004c014802312323e6c412877109d6246c1f289068087244402184130051010e014802312360f940148e7d0c2a001c487837d0926026c48a84bb08f203744834029808e010c48e82db0051011e011891d00520b5c48485df1235010e4b080510053004c00381c7121d008e009802904f224640218bdf183e05ec2148547162605ac0b88bc71776011c6b8802300dd010e0be804280ff000c3274075982e30dc34b8c20800b004c19a85370d7e0012035c0130af61772014c2ef00d6006403a802900fe08cc13c800300260254168841509461a540478d030cbe16b414781d90c5a1d7c1728be4812b000c168841509460dfc2b984f10ebe251a03fc0030026001c177806b003200a420a8075094635a42438e410aee02b42da402980ea1adc014812680eb004c0038919121e06fc48e406b80d6004c16b891900ea01fc014865d000e03ec3b98279121e222411e8293027a07dc0ac887b0ece1dac0c786f714121a842a4862080ff004c0038279123210d448740758026001c07d865d05ae09e448c890f0ee610d4009802901f6197416b8279123201d417987670ed61d6c3d886f7111208f40cc8a090d4207dc0ae85490bf501d616b8293111201ae3ae876b187500a60018013005235a40038279123224743228e7d05d2185472089090b06201461d86510eda1b7c1ec86f90f3100a66b4891f05de09e477580190026247c003890f1232244473685c51206040448f8029121207640098919120a178c723402980260534003890f0926246402f827d0ab2241406f80d505f218543b38769188e1ea47d940078006196c003806b00520bbc05e807507f20d1c073856504d101d601482ef00d6001c03a80bd021e004c03f809506a61b1c83880e6821f004c20a86bf036d03be2508602817b01d418f806b017a0196032810c817b004c014800705de02f403540958026000c0f181ed05d6127203ac075001901fe40783d480eb001c035802905de01d46d9807f012a0b74073c01303d902f605e81ec819f004c3624095800612841f780cf00260d4c2b2826903d901fe00980751b6601ac03f883b068e0d4c2ef8ed480ff01d46d9806b012a01fc41d8346812b177c792407f802601ac36384331da901d6003806b00520bbc03f809500ae01d401b80e7002600a4003806b05de0b740f640e7802600a4035809b05de0d4c34285ab02f6144204ac013000600a4177806b000e026c03f84a1012a0d4c22c80cf81de08da04ac01300d6026c04a86c708dd025600186df00d501fe009806319860bec0f6400780d603040038065801a0d040318d790039001e0098065018201ac250807f0c06026c06780e70aca) (q (ReplayFast.packedGroup 6 0x2b40e681c50b7e19542a48a1302c2056c5e1405d88023b0a029c4a300ba014a042c19303790206040811a80f323ac5e7407780161bdc3d58427081e40440a040738e8606aa02fc0130aae0ea4305884d0b1610c4044805f1d1d018e0058429183d016e005805903ba163c4df405980261adc200831900b23574075839302de160202cc319080232cc21f88bb0c2a160c68740238676008c076400f818a003c10b4029885200a2028c61f00b5012673e8e410a2a0122025c5730f6a01262bb81348083004c20a8ccd1d0a081c07482c5212d00be20a81eb06323334742821f1aba05742c0402d825e308a015c06d023900a60098028804b05341fe402381ee046a009c695001500461c380de801f0ad40c7400d86321602005c00f05de04cc009800d00a2003c00582d314a2004453e85af0c1a272415c818513c500466218f9b199e0a5441089c90e9e07640ac89e280170034007800b00a229ec53e82b50059002e00782ef004a006467f800d0022272416780130d0602740078a7b056a2944177802500320144507816705ae42dc3b387690e961d54625800b0046049c440858303b2042410d82b913c60aac2e48f86801701440068a51015a004c0078eff13f207640f8800b057201b40e8401180a200345288a7b001e0bbc01280190026163c0088a0f02ce42dc1848769024e312c0598d0f0c2a175c1ce80ee8023163c0568685126a16f40f080110fd611c423684950eb20f243408126804b111400980630037100402c4013804a003400780511486283c01582d712f6006c0098a7b139230ec3b48755005e27e473e86151c8221e40dd84ca805f003c0288025001a283c521802b12f630ec3b686f90ece311c16b801b14f6004c4e4813d005e0efc53e402f801a014473e863f0cde160c2ce85f30b7a21c40c38162804b0034007805105de00940fc8a43005625ec0178a7b0092006c4e489c3041a27ca017c00d148600ac4bd80250596003c30f89f314fa004c4e48c6513c606b4528402b801a014400781a3152a05d416a89f3139218dc53d4025804a00340078051148627e4157802b14f613ec53e802d98862942015c00d001e014400d81d9138500960068051001e290c4e48a9502ae004c4bd8a7b05aa19144f9401380a204f400782b10fc6164404887690eda1d0c3c7870f0df206a40d583970192075c2fb81390536062c28283550a4615443ef802f0eee1cb43eb80250296185c1e6400d80a2003c086800d0056018c009802d06d620ea016c04b00260f4c016836900820d64474404b9d020ca2020c26505f21dac38c804b01ee08ac1428d370fc20a2c0b88073008203540958d1b197604540d9831d031a07543c68641008501ce17c87691896021c04b81b10206022c7a740418b820b3c097804303aa2c52009c2ef004e2ec41ae836b1f023bcc1328d8705f239f43b48c4b0026026c2ef80190cc203ec15040139b0e39f4020801305160c1a009cbb1050a004a031c079001d00ee22d85708057003c03c800f00a20434006822101f2129401d806300ae05ec359835917be09b40158107020a19dc00a80d3078201cc169847f01bd01ce359810704aa093c2528073025a020a039c4a50bde037c3cb88d6805701cc33c8f8f010a00aa031c22103c60d04359828504ca018c1e984a505de041c6ee87e10206115c00a8077010a025c2e0829f05460b3c72f80e6812f0be43b48c4b010e41640d8808b83b2085c810815e810b12944268085029d01ce04d85df020d00ee0078051021a003407c83d305de2ec401d832b06ca3bcc7c0812b04ca0be43b387690eb2312c039809b0bbe006404b84d301f612ec1be90210796284430681a080e70434006800f00a203e401d83651f022ec4177828500e63a0400985d70d4e1802039c10d001a014407c803b06ca3e041458ef3025208746c980b1162600fe5b980b9166100ee0078051021a003407c8221094a0bbc0f1807300e200ec0e58d63083a0624234866d003e19d4045817b0d6a066c6d58307095a18e40aa803f025e031c0ec82ec8117071c045813b0afa04fc720817b03a61ad40cd822311ad072e5d8801902f205ec0b686b5033602240e58677044a051c09d4225984a073469580530edd072e07d85cb0396284c2e28c248077129404d85df003205ec35a819b007604ac0448dab05d6020a0f7c1ef14fd08862b780f98dce00b407c822100960e3a110c17f066503e61a380f9006a144a03cc2ef00050036007800d05de000c060804b01f205fc03c83a511d1087e252838301bd04366b4800e81f3012c0868d6d0d6501de67480de8027004c07c4007800e004c03b400380060c82063c013018d046e08d8006842f1ba4003420b802608c2103c0030d5d0636009818c83fb004c1c441f780261ae20f7c00700261a3a0f6c01307c6001a0f5c01307b107a6009855a83cf390c00340d1802603420e7c013039d0786783800683bb0bdc00341a18342001a0ebc521000d07565bb80068107000c041406d80da001a0e8cf2b000d064e0018192839b004c40541cb8026323a0e4c00308c5071e0098cc0838b004c28041c38026355a0dfc01311b906e61ca8006836f000c3b141b5802626a20d9c0031169053e001814e83631c4400341ab8356001a0d6c79d000d069e009866683473d94003419d8026) (ReplayFast.packedGroup 6 0xb6401580ab16e500ae1ba8a52802f002c13c8005003a00340ec801708020fec01640178016076413c80050002007400682f90ed2312c00b83fb025e07ac6014017863201640578078801f002c13c80050002007400682f90eda1be424f8415001e1a1449a85d90b7a14ec0a3813703b200bc2f985f507f61514200804119a1003e0058013000202cc13c8005003a0034147800f03b2005c200838507f62f8a00bc01303b20a3c20a849f005e005c0cb83fb17a1005e06d8ccd0132091c300400f8016004c1478001082a09e4002801d001a0be43b48c4b0392005c00780db1966333433e81290c8e0362007c1fd016a07ac5aa800f1779005e0058013051e09e400282f90ed2312c00e840103fa02d45df8b5b001f057c0e0800e801b004c00082d31a060222002c00b17ce02dc13c8001093e0034169802b02020abc002806d002e047c16d84a92182035c06a84150742037a00bc00b0026022a002c00b002600340158be7016e0b4c13c80050c8a187c3068ecf051e069c5ad400580160004006802b02020abc5f380b705a6127c08f82db1fda12a43b380d7188e1d6420a80f301be0dec01980310bb207ac00b8053000a06dc137806b0222045c173808304961dba019c601006319447b480168057340c000400d80162f9c05b827900020484018806f001a3c5c77f808705f21da43b68c4b0e1e0164036807701910036005803100de04845f380b704f20004080800d05f21da43b58c4b0e320164040400d8016186c13c809d0d06035426f87b70056160c00640318016048413c8157093202f4018810103b2186c0da8e0e8063002c5f380b70242055c05e82cf093209e400080eb0062045c16b8f09216e18543b3876b0c6a1d6c37b8019029a08ba018c00117ce02dc075812102ae156405e400987a6000a000c00b17ce00240938031000200cc01f80b7024201bc02782cb1292055c0fc82db036a02f442f811e807f002c13c82f90ed21db4625870f1db225f452282cb027a00fc06a85c117be021c0d880c900ce09f4779815f012e040c0ec8f4e807f002c522827905f21dac38c8119023a03dc0338ef302522cc4048803f1396076405a40338016004c0008031024e00245118a17021e07a430c8495027a3e4c40887ab0066099405381f900be109c23b81e7137237cc0a98c2280bf002c019810f0012288c0188a17024e18640f48f9310261c3c09e800117ce25ac16580d50226170404380c88067002c0878009144600c450b81270c3207a47c988130f26204437b800117ce25ac165849501c23cc42148651006603542e0808706022862019c00b144618640f48f9310261e4c40887ab142e043c09e82cb094a1254637842701ae11dc20783990ae205040478047010e0cdc0c985c108e632ea000c013001600c409380090b76084c0008a2313d207a424a8277057603743f3906901c237044ff80d70a8a194403a808f008e06fc0ec81431269000600582790002124c02f89fb05f20374019405f801609e405840318016002402f82130716049c03180018002048424481008003002c13c82f9003a1da43b587430eaa1ea462587190dee3b64351889d13f6151c2a480dd04ae0fd41578215023a07cc0fa8f41006201a43ba877d00021bac3798d0d0b0e060a031c0130016002402f82130b76049c51189e9021e125413b84b7085210040f68c0680bf002c093800917ce018c02f897d12d602c681c8ed880c7002c13c8be712d6293408780c100c502be0568a52814f002c13c87f080c7004c0368063041641241ea8b1280bf017c060806d16250236373807783ee005a02fca4d0006015620080ba809f002c090810f17fa045a00ec00b00da09e40318b1303022f7a004c127001204cc02f804f1c8239f42c18615003a01dc04680551426280c08b813d1c5e281202ac00b04f239f430a88050cb2197406b81d900aa2732046c00b142e043c5128493027a27fc138865905be048c2e68e4901aa1ffc23a820e80ef004c73e862f1c821454166893703b20344473401d8012013c00e8a1713a62894030c1ad14310076005805f0266002413c801d04fa2f7a00ec2ed01ce1d945ef4009801604cc02f82cd009e39f430f860d1c8218540308279100a194400e81c300122f7a030c00b1c8227fc1388bdf01ce00260dd80091099017e099800b024e013c169805f04f2026c06e861d011a02bc16d80a702463fb403084230606035c3b4876b00da01a43aa871907ea04640f980f701fa01dc38a8493041102be00581270c3a037413c8a4709260be4019c4df00661dac08c87af01ee3fec03b80d68137004c08089ef05f21d9c6238f9b011227f2046c00b0026017c045c27905a6022630f899880bf004c027805f1cfa39047478da1033a224c0ca80ce80bf002c09389e90c3a037413b804f144a27a40878a17143202342e281d91372073c04881d71c661fb2027c04f0116008e044800b00be043c7208583144a28642e281e10fd61fbc62387190f9e008c06b405f8016043c73e8e4105a609dc13889e913fe187c0468a2503da286450e805f0b8a02bc609408b809e2f9c4b5404f809e04cc044c5af05a61834073404f8026002c13c85af17ce0be43b6876b0df21c6437b802300323bac4bf811f139a390473e82b30562006c2c18615009e078440286a31412))) (q (q (ReplayFast.packedGroup 5 0x80c00785c3000600144fd89b50292259a007c0130b76368416380f4801b004c006800103be05fc05084e904c20d1c01b9041064e0734046800f03320e74602400f80260234006800103be073401b817b02fe0154113400d800e33fc02640098186002c00983d70e91001e7928026800b002c05b8dcf0241000e009800b0766049c000820504ee037430e85bb170a06041408b95085202dc135811680032f9c001896b000a008c0018a17000a2f9c4b58001093e001c3c3841513d2037c0048a25001a076403089d2801b285c08789b9039e0adc50c816908820a6403987ec80130254025400797ce000c4b5800505a6014400280011a06002c00c8003144a12f450b810f027a00145f3896b13d209dc00381d913a617540928de6800f002c32b810f142e26e40e782b7000e20742584007821e1d0c0d5829909aa2862002c003000a011c009800b0006043c00080c100da001c3738027100e006c5864005800a0304001800b0052043a002c003011e28645118a17021e06e40ec89d2800704cc004800b001a09e400282f90eda1be4000801d093e000c007841501e6037c7208583009217cc0ec81cc801f0064005800500020074775827905f21dac37b82b300060b4c006876d0df21d9c3ad8d031c8239f40608bdf0136160c30a8a4714aa05ac11d85f3100a16242e485bf05ea2f1a001c0130016003413c800505f21da46258767188e00740608003003212d47759021148d000e0058001000a00740068003018209e417c876b0e3210540c6800f002e035407581290056175c1ae80210cd500ae005801300021054002801d018209e417c876b0e321da4625849f0c2a00ac304851d010a0fec68781ee805710540a0802181ee046200bc00b003a09e42e9867f0c2a0d742ec86511009003e0098415059604ac2e9867f0b2a0594010400d801609e40028001001a0be43b686f90ed2312c0078017001600040078f17010e03ac13c800505f21db4387801d0192019c779802b01c63a143c1854c8057002c000800f01d63c5c043827905f21db438780c900ce3bcc0158473005a0644059402d835e0ab2015c00b0026003c01680011e2e09e4002801d001a0be43b48c4b17be05ec0be81a500ba041c69b80b30c6a063403e8da70432028c691820d005500b6005800104f2001400682f90eda1be43b48c4b002f02b40f58eff00b6294a007c00b002609e400789990016006413c800505f21dac37b82b3003a00343b48c4b0466005c015802d0c46002c09e81fd05b229144f681510be22f6a016c00b17aa05f40b5817b02e2039c60f8bc116262ee40cf85490e6900ae20081fd016a) (ReplayFast.packedGroup 4 0x142e1821309362e42006c12f0019001e20a849f00e2007c00380110289001e19a8687020619b2002c0010006001419d813103ca024c75e40058026001c30480030002003c00285530b2a059432381310736030409b81db0086024c0528b2e800b004c0018005000e000419f85a30c7a359406084ef03ca04d2007c003000a000400380bf05c6182468181f90c8605b485a87ad18d2005420c83c101ca04c401280c7007a00360498043165d00160008007017e00340228001000e003405f8c69000900360098e8f001d001e000845f000e0024171800d0f5a07fc140816d04b50036009800d0002117c003800905c6027c6d085bb1d1e168c28a814504020972006c007001a000c03f836502f2035a006c00b0006000422f80090f5a31a420c83c1050232cc1b6836b03d63342003c003000e17641b2857e800f000c003800d0ca60d9401d8468801b004c00385bb001a00d4234400d8002015c65e8cbb02e60ff2003c0130002001c2dd809f01fe000413d82c3026205cc7598d8a800f004c00180010262168c329851506ca11a42b880ff0c163acc325800582e6080a001c013000207940bd816d02fe001c171800319ae097c7fa88070d7e00142dd8e8f0b46162c06640058422002a001c00702e600040f28131001a1afc34381270766)) (q (ReplayFast.packedGroup 3 0x4c400180c1000e0014052400780020794131400583ca0002001c06d1626000400180050b86001c004800b067604c40f280390019002e0038001000a003c1438173021500260058007000200142e180110012084c5ce8001000a00440048131000e1bfa004c013058605dc436828705520a942268008802300040988007000a00440788eb3058607ec0b982288023001c18a8000800f0014001849f000e1b040324007800601c4002801118d2032c65d85d70c260c741b080070bb1004624f806500060014000836b00f6175c20c8011026201147e24011893e002422f806501520dac307807a801f002c0008131024e) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23953 : (runProg 6 (evenMask 217) (s23953,get4 s23953 0) p23953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h44 h64 h72 h76 h79 h80 h84 h88 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s23953 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R (R Z7797 u44 44) u108 108),Z2067,Z2067⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z233 65),(R (R Z4227 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1444 84),Z5421,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2318 109),Z3042⟩,⟨⟨Z558,(R Z4767 u72 72),Z558,Z558⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z6838 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u113 Z2521 113),Z3357⟩,⟨⟨(R u84 Z1035 84),Z5091,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1885 45),(R (R Z7187 u64 64) u128 128),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R Z2731 u125 125),Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1349,(R (R Z5265 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2136,(R (R Z7824 u44 44) u108 108),Z2136,Z2136⟩,Z2965⟩,⟨⟨(R Z295 u72 72),(R (R Z4247 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1485 93),Z5550,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2357 109),(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4803 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1759,(R (R Z6916 u64 64) u128 128),Z1759,Z1759⟩,Z2575,Z3452⟩,⟨⟨Z1101,Z5158,Z1101,Z1101⟩,⟨Z1957,Z7351,Z1957,Z1957⟩,Z2771,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R (R Z5281 u15 15) u79 79),Z1389,Z1389⟩,Z2187,Z2991⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4427,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1510 29),(R Z5631 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2409 109),(R Z3183 u61 61)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z7059,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2616 113),Z3527⟩,⟨⟨Z1167,(R (R Z5215 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1987,(R (R Z7605 u44 44) u108 108),Z1987,Z1987⟩,Z2791,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4203 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R Z5297 u15 15) u79 79),Z1411,Z1411⟩,Z2235,Z3016⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨(R u29 Z1568 29),(R Z5824 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2497 49),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u84 Z967 84),(R Z4903 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1848,(R (R Z7138 u44 44) u108 108),Z1848,Z1848⟩,Z2666,Z3591⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5231 u15 15) u79 79),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2037,(R (R Z7722 u64 64) u128 128),Z2037,Z2037⟩,(R Z2836 u103 103),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1321,(R (R Z5252 u15 15) u79 79),Z1321,Z1321⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z7801 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z250,(R (R Z4234 u15 15) u79 79),Z250,Z250⟩,⟨Z1452,Z5464,Z1452,Z1452⟩,Z2329,Z3046⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6855 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2529 49),Z3385⟩,⟨⟨(R u29 Z1050 29),Z5101,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),(R (R Z7256 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2746,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1355,Z1355⟩,⟨(R Z2160 u44 44),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2975⟩,⟨⟨(R Z299 u72 72),(R (R Z4252 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2361 109),Z3087⟩,⟨⟨(R u80 Z708 80),(R Z4812 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1763,(R (R Z6991 u64 64) u128 128),Z1763,Z1763⟩,(R u49 Z2587 49),Z3458⟩,⟨⟨(R Z1118 u24 24),(R Z5166 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,(R (R Z7370 u44 44) u108 108),Z1966,Z1966⟩,Z2776,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4043 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1396,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1396,Z1396⟩,Z2209,Z2995⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4502,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1531 93),Z5674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2435,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z906 u20 20),(R Z4864 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1822,(R (R Z7067 u64 64) u128 128),Z1822,Z1822⟩,Z2639,Z3533⟩,⟨⟨(R Z1173 u24 24),(R (R Z5219 u15 15) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1998,(R (R Z7696 u64 64) u128 128),Z1998,Z1998⟩,Z2797,Z3759⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4208 u15 15) u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u12 Z1416 12),(R (R Z5301 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R Z2239 u108 108),Z3026⟩,⟨⟨Z503,(R Z4643 u103 103),Z503,Z503⟩,⟨(R u93 Z1592 93),Z5859,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2508 113),Z3317⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5061 u15 15) u79 79),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1856,Z7149,Z1856,Z1856⟩,Z2671,Z3615⟩,⟨⟨(R u88 Z1242 88),(R (R Z5236 u15 15) u79 79),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2042,(R (R Z7732 u64 64) u128 128),Z2042,Z2042⟩,Z2840,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R (R Z5256 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z7812,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z263,(R (R Z4238 u15 15) u79 79),Z263,Z263⟩,⟨(R u29 Z1468 29),Z5478,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2333 45),Z3050⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6865 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2550 113),Z3397⟩,⟨⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z7275 u44 44) u108 108),Z1943,Z1943⟩,Z2750,Z3674⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,(R (R Z5273 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2172,(R (R Z7842 u64 64) u128 128),Z2172,Z2172⟩,Z2983⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4326,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1502 29),Z5576,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2365 109),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u80 Z819 80),(R Z4825 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1789,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z1789,Z1789⟩,(R u49 Z2591 49),Z3493⟩,⟨⟨(R u88 Z1125 88),Z5189,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1972,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z1972,Z1972⟩,Z2781,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1403,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1403,Z1403⟩,(R Z2213 u44 44),Z2999⟩,⟨⟨(R u65 Z446 65),Z4531,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R Z5767 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2459 u16 16) u64 64),Z3229⟩,⟨⟨(R u84 Z924 84),(R Z4875 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1830,Z7098,Z1830,Z1830⟩,(R Z2652 u20 20),Z3542⟩,⟨⟨(R u88 Z1182 88),(R (R Z5223 u15 15) u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2002,Z7707,Z2002,Z2002⟩,Z2807,Z3763⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4214 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u12 Z1423 12),(R (R Z5305 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u45 Z2299 45),Z3031⟩,⟨⟨(R Z508 u76 76),Z4667,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6734,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2512 113),Z3325⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1866 u108 108),(R (R Z7154 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2675,Z3619⟩,⟨⟨(R u29 Z1255 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,(R (R Z7747 u64 64) u128 128),Z2046,Z2046⟩,Z2852,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1337,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1337,Z1337⟩,⟨(R u109 Z2116 109),(R (R Z7819 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2958⟩,⟨⟨Z282,(R (R Z4243 u15 15) u79 79),Z282,Z282⟩,⟨(R u29 Z1474 29),Z5526,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2337 45),Z3056⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z4780 u15 15) u72 72) u79 79),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1749,(R (R Z6894 u44 44) u108 108),Z1749,Z1749⟩,(R u113 Z2555 113),Z3434⟩,⟨⟨(R u93 Z1083 93),Z5132,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R (R Z7289 u64 64) u128 128),Z1948,Z1948⟩,Z2763,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4019 u72 72) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R Z7851 u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2987⟩,⟨⟨Z354,Z4362,Z354,Z354⟩,⟨(R u29 Z1506 29),Z5592,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2385 45),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4838 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),Z7044,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2612 113),Z3501⟩,⟨⟨(R u88 Z1136 88),(R (R Z5211 u15 15) u79 79),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1976,(R (R Z7545 u64 64) u128 128),Z1976,Z1976⟩,Z2785,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4198 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1407,(R (R Z5293 u15 15) u79 79),Z1407,Z1407⟩,Z2231,Z3006⟩,⟨⟨(R u12 Z471 12),Z4547,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1555 29),(R Z5795 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u80 Z2476 80),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z954,(R Z4886 u72 72),Z954,Z954⟩,⟨(R Z1840 u44 44),Z7122,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2662,Z3570⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2033,(R (R Z7714 u44 44) u108 108),Z2033,Z2033⟩,Z2828,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u12 Z1432 12),(R (R Z5309 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3035⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6757 u44 44) u108 108),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2516 113),Z3335⟩,⟨⟨(R u84 Z1031 84),(R (R Z5069 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1870 u108 108),(R (R Z7169 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2714 113),Z3635⟩,⟨⟨(R u93 Z1281 93),(R (R Z5244 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z7775 u64 64) u128 128),Z2050,Z2050⟩,Z2867,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,(R (R Z5249 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2068,(R (R Z7798 u44 44) u108 108),Z2068,Z2068⟩,(R u88 Z2882 88)⟩,⟨⟨(R u65 Z239 65),(R (R Z4230 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1446,Z5434,Z1446,Z1446⟩,(R u109 Z2319 109),Z3043⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R Z4769 u15 15) u72 72) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6841 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2522,Z3359⟩,⟨⟨(R u84 Z1039 84),Z5092,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),Z7224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1352,(R (R Z5266 u15 15) u79 79),Z1352,Z1352⟩,⟨(R Z2157 u44 44),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2970⟩,⟨⟨(R Z296 u72 72),(R (R Z4248 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2358 109),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4805 u72 72) u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1760,(R (R Z6925 u44 44) u108 108),Z1760,Z1760⟩,(R u49 Z2576 49),Z3454⟩,⟨⟨Z1102,Z5159,Z1102,Z1102⟩,⟨Z1960,(R (R Z7352 u64 64) u128 128),Z1960,Z1960⟩,Z2772,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4035 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R (R Z5282 u15 15) u79 79),Z1390,Z1390⟩,(R Z2188 u108 108),Z2992⟩,⟨⟨(R Z375 u16 16),Z4444,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1527 93),Z5640,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2411 109),Z3202⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4856 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R (R Z7061 u44 44) u108 108),Z1818,Z1818⟩,(R u113 Z2617 113),Z3528⟩,⟨⟨(R Z1170 u24 24),(R (R Z5216 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1993,(R (R Z7611 u64 64) u128 128),Z1993,Z1993⟩,Z2794,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4204 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R (R Z5298 u15 15) u79 79),Z1412,Z1412⟩,(R Z2236 u108 108),Z3018⟩,⟨⟨Z492,Z4608,Z492,Z492⟩,⟨(R u93 Z1580 93),(R Z5827 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2505 49),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u84 Z970 84),(R (R Z5058 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,Z7139,Z1850,Z1850⟩,(R u84 Z2667 84),Z3594⟩,⟨⟨(R u88 Z1236 88),(R (R Z5232 u15 15) u79 79),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2038,(R (R Z7726 u64 64) u128 128),Z2038,Z2038⟩,(R Z2837 u103 103),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,(R (R Z5253 u15 15) u79 79),Z1322,Z1322⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z259,(R (R Z4235 u15 15) u79 79),Z259,Z259⟩,⟨(R u84 Z1454 84),Z5469,(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u45 Z2330 45),Z3047⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R (R Z4773 u15 15) u72 72) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6856 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2531 49),Z3392⟩,⟨⟨(R u29 Z1051 29),(R Z5107 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R (R Z7265 u44 44) u108 108),Z1924,Z1924⟩,Z2747,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R (R Z5270 u15 15) u79 79),Z1356,Z1356⟩,⟨(R Z2162 u44 44),(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2976⟩,⟨⟨Z310,Z4318,Z310,Z310⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5563 u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2362 109),Z3093⟩,⟨⟨(R u80 Z709 80),(R (R Z4818 u72 72) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1765,(R (R Z7009 u44 44) u108 108),Z1765,Z1765⟩,(R u49 Z2588 49),Z3488⟩,⟨⟨(R Z1119 u24 24),(R Z5168 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,Z7373,Z1968,Z1968⟩,Z2777,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4047 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1400,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1400,Z1400⟩,(R Z2210 u44 44),Z2996⟩,⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),Z5677,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2456 u44 44) u64 64),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z907 u20 20),(R (R Z4868 u72 72) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1824,Z7091,Z1824,Z1824⟩,Z2645,Z3536⟩,⟨⟨(R u88 Z1175 88),(R (R Z5220 u15 15) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1999,(R (R Z7698 u44 44) u108 108),Z1999,Z1999⟩,Z2801,Z3760⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4210 u15 15) u79 79),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1417,(R (R Z5302 u15 15) u79 79),Z1417,Z1417⟩,(R Z2240 u108 108),Z3028⟩,⟨⟨Z504,(R Z4647 u103 103),Z504,Z504⟩,⟨(R u93 Z1594 93),Z5870,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2509 113),Z3318⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5062 u15 15) u79 79),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1857,(R (R Z7151 u64 64) u128 128),Z1857,Z1857⟩,(R u84 Z2672 84),Z3616⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5237 u15 15) u79 79),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2043,(R (R Z7734 u44 44) u108 108),Z2043,Z2043⟩,Z2841,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,(R (R Z5257 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u45 Z2089 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2942 u125 125)⟩,⟨⟨Z267,(R (R Z4239 u15 15) u79 79),Z267,Z267⟩,⟨(R u29 Z1469 29),Z5480,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2334 45),Z3051⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1712,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1712,Z1712⟩,(R u113 Z2551 113),Z3399⟩,⟨⟨(R u93 Z1076 93),Z5118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z1945,Z1945⟩,Z2754,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4007 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R (R Z5274 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2179,(R (R Z7845 u64 64) u128 128),Z2179,Z2179⟩,Z2984⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4327,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1503 29),Z5581,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2382,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4831 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1791,(R (R Z7030 u64 64) u128 128),Z1791,Z1791⟩,(R u113 Z2602 113),Z3496⟩,⟨⟨Z1131,(R (R Z5208 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1973,(R (R Z7387 u64 64) u128 128),Z1973,Z1973⟩,Z2782,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4194 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1404,Z1404⟩,(R Z2214 u44 44),Z3000⟩,⟨⟨(R u65 Z447 65),Z4538,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1536 93),Z5785,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z927,(R (R Z4879 u72 72) u103 103),Z927,Z927⟩,⟨Z1831,Z7119,Z1831,Z1831⟩,(R Z2653 u20 20),Z3543⟩,⟨⟨(R u88 Z1183 88),(R (R Z5224 u15 15) u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2030,Z7708,Z2030,Z2030⟩,Z2815,Z3764⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4215 u15 15) u79 79),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u12 Z1425 12),(R (R Z5306 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2302 45),Z3032⟩,⟨⟨(R Z509 u76 76),Z4668,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6741 u44 44) u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2513 113),Z3328⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5066 u15 15) u79 79),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1867,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z1867,Z1867⟩,(R Z2705 u61 61),Z3620⟩,⟨⟨(R u29 Z1260 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2047,(R (R Z7748 u44 44) u108 108),Z2047,Z2047⟩,(R (R Z2864 u24 24) u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,(R (R Z5261 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u109 Z2121 109),(R (R Z7820 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2959⟩,⟨⟨Z291,(R (R Z4244 u15 15) u79 79),Z291,Z291⟩,⟨(R u29 Z1477 29),(R Z5543 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2338 45),Z3061⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z4781 u15 15) u72 72) u79 79),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1750,Z6898,Z1750,Z1750⟩,(R u113 Z2556 113),Z3437⟩,⟨⟨(R u93 Z1088 93),Z5139,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1950,Z7290,Z1950,Z1950⟩,Z2768,Z3682⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4020 u72 72) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,(R (R Z5278 u15 15) u79 79),Z1383,Z1383⟩,(R Z2184 u108 108),Z2988⟩,⟨⟨Z357,Z4372,Z357,Z357⟩,⟨(R u29 Z1507 29),Z5610,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2393 45),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4842 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z7045,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2613 113),Z3503⟩,⟨⟨(R u88 Z1137 88),(R (R Z5212 u15 15) u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1978,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z1978,Z1978⟩,Z2786,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4199 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1408,(R (R Z5294 u15 15) u79 79),Z1408,Z1408⟩,Z2232,Z3007⟩,⟨⟨(R u12 Z472 12),(R Z4559 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1557 29),Z5796,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2482 u108 108) u128 128),(R Z3237 u61 61)⟩,⟨⟨(R Z958 u20 20),(R Z4887 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1841,(R (R Z7127 u64 64) u128 128),Z1841,Z1841⟩,(R u84 Z2663 84),Z3572⟩,⟨⟨(R u88 Z1229 88),(R (R Z5228 u15 15) u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2034,(R (R Z7715 u44 44) u108 108),Z2034,Z2034⟩,Z2831,Z3774⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1440,(R (R Z5310 u15 15) u79 79),Z1440,Z1440⟩,(R u109 Z2313 109),Z3037⟩,⟨⟨(R u12 Z522 12),(R Z4756 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2517 113),Z3337⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5070 u15 15) u79 79),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1871,(R (R Z7171 u64 64) u128 128),Z1871,Z1871⟩,(R u113 Z2719 113),Z3637⟩,⟨⟨(R u93 Z1286 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2051,(R (R Z7776 u44 44) u108 108),Z2051,Z2051⟩,Z2869,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1307,Z1307⟩,⟨Z2070,(R (R Z7799 u44 44) u108 108),Z2070,Z2070⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z244 u77 77),(R (R Z4231 u15 15) u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u84 Z1448 84),Z5448,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u109 Z2322 109),Z3044⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z4770 u15 15) u72 72) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6847 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2525 49),Z3373⟩,⟨⟨Z1042,Z5096,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z7245,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2737,Z3652⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,(R (R Z5267 u15 15) u79 79),Z1353,Z1353⟩,⟨(R Z2158 u44 44),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2971⟩,⟨⟨(R Z297 u72 72),(R (R Z4250 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1489 93),Z5556,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2359 109),Z3080⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4810 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1761,Z6927,Z1761,Z1761⟩,(R u49 Z2578 49),Z3455⟩,⟨⟨Z1114,Z5162,Z1114,Z1114⟩,⟨Z1962,(R (R Z7363 u44 44) u108 108),Z1962,Z1962⟩,Z2774,Z3691⟩⟩,⟨⟨⟨Z88,(R Z4036 u72 72),Z88,Z88⟩,⟨Z1392,(R (R Z5283 u15 15) u79 79),Z1392,Z1392⟩,Z2189,Z2993⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4460,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1529 93),Z5642,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2420 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z7062,Z1819,Z1819⟩,Z2628,Z3530⟩,⟨⟨(R Z1171 u24 24),(R (R Z5217 u15 15) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1996,(R (R Z7612 u44 44) u108 108),Z1996,Z1996⟩,Z2795,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4206 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R (R Z5299 u15 15) u79 79),Z1413,Z1413⟩,(R Z2237 u108 108),Z3023⟩,⟨⟨Z495,Z4619,Z495,Z495⟩,⟨(R u93 Z1583 93),(R Z5832 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2506 113),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u84 Z971 84),(R (R Z5059 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1851,(R (R Z7145 u44 44) u108 108),Z1851,Z1851⟩,(R u84 Z2669 84),Z3613⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5233 u15 15) u79 79),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2039,(R (R Z7729 u64 64) u128 128),Z2039,Z2039⟩,(R Z2838 u103 103),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z5254 u15 15) u79 79),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z7804,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z261,(R (R Z4236 u15 15) u79 79),Z261,Z261⟩,⟨(R u84 Z1457 84),Z5471,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u45 Z2331 45),Z3048⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6862 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2532 49),Z3393⟩,⟨⟨(R u29 Z1056 29),Z5111,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1937,(R (R Z7271 u64 64) u128 128),Z1937,Z1937⟩,Z2748,Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3991 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,(R (R Z5271 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2170,(R (R Z7836 u64 64) u128 128),Z2170,Z2170⟩,Z2978⟩,⟨⟨Z323,Z4319,Z323,Z323⟩,⟨Z1500,(R Z5564 u103 103),Z1500,Z1500⟩,(R u109 Z2363 109),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u80 Z711 80),(R Z4822 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1770,(R (R Z7015 u64 64) u128 128),Z1770,Z1770⟩,(R u49 Z2589 49),Z3489⟩,⟨⟨(R Z1121 u24 24),(R Z5171 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,(R (R Z7376 u64 64) u128 128),Z1969,Z1969⟩,Z2778,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4122 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1401,Z1401⟩,(R Z2211 u44 44),Z2997⟩,⟨⟨(R u65 Z440 65),(R Z4523 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),Z5695,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2457 u16 16) u44 44),(R Z3209 u125 125)⟩,⟨⟨(R u84 Z920 84),(R Z4872 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1825,(R (R Z7094 u64 64) u128 128),Z1825,Z1825⟩,(R Z2650 u20 20),Z3538⟩,⟨⟨(R u88 Z1177 88),(R (R Z5221 u15 15) u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2000,(R (R Z7704 u64 64) u128 128),Z2000,Z2000⟩,Z2802,Z3761⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4211 u15 15) u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u12 Z1419 12),(R (R Z5303 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2297 45),Z3029⟩,⟨⟨(R Z506 u76 76),Z4659,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1604 u79 79),(R (R Z6724 u44 44) u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u113 Z2510 113),Z3319⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5063 u15 15) u79 79),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1860,(R (R Z7152 u44 44) u108 108),Z1860,Z1860⟩,(R u84 Z2673 84),Z3617⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5238 u15 15) u79 79),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2044,(R (R Z7740 u64 64) u128 128),Z2044,Z2044⟩,Z2843,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1333,(R (R Z5258 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u109 Z2110 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2946⟩,⟨⟨Z270,(R (R Z4240 u15 15) u79 79),Z270,Z270⟩,⟨(R u29 Z1470 29),Z5498,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2335 45),Z3052⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4778 u15 15) u72 72) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1735,(R (R Z6877 u64 64) u128 128),Z1735,Z1735⟩,(R u113 Z2553 113),Z3424⟩,⟨⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z7280,Z1946,Z1946⟩,Z2759,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1368,(R (R Z5275 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2180,(R (R Z7847 u64 64) u128 128),Z2180,Z2180⟩,Z2985⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4336,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1504 29),Z5582,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2383 45),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4835 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1799,(R (R Z7033 u64 64) u128 128),Z1799,Z1799⟩,(R u113 Z2603 113),Z3498⟩,⟨⟨(R u88 Z1134 88),(R (R Z5209 u15 15) u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1974,(R (R Z7394 u64 64) u128 128),Z1974,Z1974⟩,Z2783,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4195 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1405,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1405,Z1405⟩,Z2229,Z3002⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨Z1553,(R Z5790 u103 103),Z1553,Z1553⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z934,(R (R Z4881 u72 72) u103 103),Z934,Z934⟩,⟨Z1834,Z7120,Z1834,Z1834⟩,(R Z2654 u20 20),Z3564⟩,⟨⟨(R u88 Z1184 88),(R (R Z5225 u15 15) u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2031,(R (R Z7711 u64 64) u128 128),Z2031,Z2031⟩,Z2818,Z3765⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4216 u15 15) u79 79),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1426,(R (R Z5307 u15 15) u79 79),Z1426,Z1426⟩,(R u45 Z2303 45),Z3033⟩,⟨⟨(R Z511 u76 76),Z4720,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6745,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2514 113),Z3331⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5067 u15 15) u79 79),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1868 u108 108),(R (R Z7162 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2708 113),Z3632⟩,⟨⟨(R u29 Z1261 29),(R (R Z5242 u15 15) u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2048,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z2048,Z2048⟩,(R (R Z2865 u24 24) u64 64),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1343,(R (R Z5262 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R Z7821 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2962⟩,⟨⟨Z293,(R (R Z4245 u15 15) u79 79),Z293,Z293⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5547,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2339 45),Z3067⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4782 u15 15) u72 72) u79 79),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1752,(R (R Z6900 u64 64) u128 128),Z1752,Z1752⟩,(R u113 Z2557 113),Z3439⟩,⟨⟨Z1091,Z5148,Z1091,Z1091⟩,⟨Z1951,(R (R Z7291 u64 64) u128 128),Z1951,Z1951⟩,Z2769,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4023 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,(R (R Z5279 u15 15) u79 79),Z1384,Z1384⟩,(R Z2185 u108 108),Z2989⟩,⟨⟨Z360,(R Z4392 u103 103),Z360,Z360⟩,⟨(R u29 Z1508 29),Z5618,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2394 45),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4846 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),Z7047,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2614 113),Z3505⟩,⟨⟨Z1146,(R (R Z5213 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1983,Z7580,Z1983,Z1983⟩,Z2787,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4200 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,(R (R Z5295 u15 15) u79 79),Z1409,Z1409⟩,Z2233,Z3009⟩,⟨⟨(R u12 Z475 12),Z4575,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1564 29),Z5799,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2490 49),Z3254⟩,⟨⟨(R Z959 u20 20),(R Z4901 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1845,(R (R Z7136 u64 64) u128 128),Z1845,Z1845⟩,(R u84 Z2664 84),Z3575⟩,⟨⟨(R u88 Z1231 88),(R (R Z5229 u15 15) u79 79),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2035,(R (R Z7716 u44 44) u108 108),Z2035,Z2035⟩,(R Z2834 u103 103),Z3793⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1441 84),(R (R Z5311 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2314 109),Z3038⟩,⟨⟨(R Z538 u15 15),(R Z4758 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6772 u44 44) u108 108),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2518 113),Z3339⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5071 u15 15) u79 79),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u45 Z1873 45),Z7180,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2720 113),Z3641⟩,⟨⟨(R u93 Z1287 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2052,(R (R Z7778 u44 44) u108 108),Z2052,Z2052⟩,(R u88 Z2870 88),Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R (R Z5251 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2073,(R (R Z7800 u44 44) u108 108),Z2073,Z2073⟩,(R u49 Z2895 49)⟩,⟨⟨Z247,(R (R Z4232 u15 15) u79 79),Z247,Z247⟩,⟨(R u84 Z1450 84),Z5455,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3045⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z4771 u15 15) u72 72) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6849 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2526 49),Z3375⟩,⟨⟨(R u29 Z1044 29),Z5099,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z7247 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2738,Z3653⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1354,(R (R Z5268 u15 15) u79 79),Z1354,Z1354⟩,⟨(R Z2159 u44 44),(R (R Z7830 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2973⟩,⟨⟨Z298,(R (R Z4251 u15 15) u79 79),Z298,Z298⟩,⟨(R u93 Z1490 93),Z5558,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2360 109),Z3082⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4811 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1762,(R (R Z6952 u44 44) u108 108),Z1762,Z1762⟩,(R u49 Z2579 49),Z3456⟩,⟨⟨(R Z1117 u24 24),Z5164,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1963,(R (R Z7369 u64 64) u128 128),Z1963,Z1963⟩,Z2775,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4039 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1393,(R (R Z5284 u15 15) u79 79),Z1393,Z1393⟩,Z2203,Z2994⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4464,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1530 93),Z5653,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2433 u79 79) u103 103),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z883,(R (R Z4860 u72 72) u103 103),Z883,Z883⟩,⟨Z1821,Z7064,Z1821,Z1821⟩,Z2633,Z3531⟩,⟨⟨(R Z1172 u24 24),(R (R Z5218 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1997,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1997,Z1997⟩,Z2796,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4207 u15 15) u79 79),Z141,Z141⟩,⟨Z1414,(R (R Z5300 u15 15) u79 79),Z1414,Z1414⟩,(R Z2238 u108 108),Z3025⟩,⟨⟨Z502,(R Z4636 u103 103),Z502,Z502⟩,⟨(R u93 Z1590 93),(R Z5836 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2507 113),(R Z3263 u125 125)⟩,⟨⟨Z988,(R (R Z5060 u15 15) u79 79),Z988,Z988⟩,⟨Z1854,Z7148,Z1854,Z1854⟩,(R u84 Z2670 84),Z3614⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5234 u15 15) u79 79),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2040,(R (R Z7731 u64 64) u128 128),Z2040,Z2040⟩,(R Z2839 u103 103),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1328,(R (R Z5255 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2083,(R (R Z7811 u64 64) u128 128),Z2083,Z2083⟩,(R u113 Z2933 113)⟩,⟨⟨Z262,(R (R Z4237 u15 15) u79 79),Z262,Z262⟩,⟨(R Z1462 u76 76),Z5475,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u45 Z2332 45),Z3049⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6863 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3395⟩,⟨⟨(R u29 Z1057 29),Z5114,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,(R (R Z7274 u44 44) u108 108),Z1940,Z1940⟩,Z2749,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R (R Z5272 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2171,(R (R Z7839 u64 64) u128 128),Z2171,Z2171⟩,Z2979⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4323,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1501 29),Z5573,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2364 109),(R Z3100 u128 128)⟩,⟨⟨(R Z722 u77 77),(R Z4824 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1788,(R (R Z7017 u44 44) u108 108),Z1788,Z1788⟩,(R u49 Z2590 49),Z3491⟩,⟨⟨(R u88 Z1124 88),Z5182,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1971,(R (R Z7377 u44 44) u108 108),Z1971,Z1971⟩,Z2780,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4123 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1402,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1402,Z1402⟩,(R Z2212 u44 44),Z2998⟩,⟨⟨(R u65 Z441 65),Z4527,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1534 93),(R Z5764 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3211⟩,⟨⟨(R u84 Z923 84),(R Z4873 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1828,Z7096,Z1828,Z1828⟩,(R Z2651 u20 20),Z3540⟩,⟨⟨(R u88 Z1181 88),(R (R Z5222 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2001,(R (R Z7705 u44 44) u108 108),Z2001,Z2001⟩,Z2804,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4212 u15 15) u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1420,(R (R Z5304 u15 15) u79 79),Z1420,Z1420⟩,(R u45 Z2298 45),Z3030⟩,⟨⟨(R Z507 u76 76),Z4664,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1606,(R (R Z6730 u64 64) u128 128),Z1606,Z1606⟩,(R u113 Z2511 113),Z3320⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5064 u15 15) u79 79),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1865 u108 108),(R (R Z7153 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u84 Z2674 84),Z3618⟩,⟨⟨Z1254,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1254,Z1254⟩,⟨Z2045,(R (R Z7741 u44 44) u108 108),Z2045,Z2045⟩,Z2846,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1336,(R (R Z5259 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u109 Z2115 109),(R (R Z7818 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2956⟩,⟨⟨Z272,(R (R Z4242 u15 15) u79 79),Z272,Z272⟩,⟨(R u29 Z1473 29),Z5511,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2336 45),Z3054⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R Z4779 u15 15) u72 72) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1736,Z6887,Z1736,Z1736⟩,(R u113 Z2554 113),Z3433⟩,⟨⟨(R u93 Z1082 93),Z5123,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,(R (R Z7282 u64 64) u128 128),Z1947,Z1947⟩,Z2762,Z3679⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,(R (R Z5276 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2182,(R (R Z7848 u64 64) u128 128),Z2182,Z2182⟩,Z2986⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4356,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1505 29),Z5585,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2384 45),Z3158⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4836 u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1800,Z7040,Z1800,Z1800⟩,(R u113 Z2604 113),Z3500⟩,⟨⟨(R u88 Z1135 88),(R (R Z5210 u15 15) u79 79),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1975,(R (R Z7521 u64 64) u128 128),Z1975,Z1975⟩,Z2784,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4196 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1406,(R (R Z5292 u15 15) u79 79),Z1406,Z1406⟩,Z2230,Z3005⟩,⟨⟨(R u12 Z462 12),Z4546,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1554 29),(R Z5792 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u80 Z2470 80),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z936,(R (R Z4882 u72 72) u103 103),Z936,Z936⟩,⟨Z1837,(R (R Z7121 u44 44) u108 108),Z1837,Z1837⟩,Z2659,Z3566⟩,⟨⟨Z1200,(R (R Z5226 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2032,(R (R Z7712 u44 44) u108 108),Z2032,Z2032⟩,Z2822,Z3767⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4219 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u12 Z1429 12),(R (R Z5308 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u45 Z2306 45),Z3034⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2515 113),Z3333⟩,⟨⟨(R u84 Z1029 84),(R (R Z5068 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1869 u108 108),(R (R Z7166 u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2713 113),Z3633⟩,⟨⟨(R u29 Z1267 29),(R (R Z5243 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2049,(R (R Z7769 u44 44) u108 108),Z2049,Z2049⟩,(R (R Z2866 u24 24) u64 64),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1345,(R (R Z5264 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2133,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2133,Z2133⟩,Z2963⟩,⟨⟨(R Z294 u72 72),(R (R Z4246 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1484 93),Z5549,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2356 109),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z671,(R (R (R Z4783 u15 15) u72 72) u79 79),Z671,Z671⟩,⟨Z1755,(R (R Z6910 u44 44) u108 108),Z1755,Z1755⟩,(R u113 Z2558 113),Z3451⟩,⟨⟨Z1095,Z5150,Z1095,Z1095⟩,⟨Z1953,(R (R Z7346 u44 44) u108 108),Z1953,Z1953⟩,Z2770,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4027 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1385,(R (R Z5280 u15 15) u79 79),Z1385,Z1385⟩,(R Z2186 u108 108),Z2990⟩,⟨⟨Z366,Z4408,Z366,Z366⟩,⟨(R u29 Z1509 29),Z5619,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2396 45),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4847 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z7055,Z1815,Z1815⟩,(R u113 Z2615 113),Z3506⟩,⟨⟨Z1148,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1148,Z1148⟩,⟨Z1984,(R (R Z7587 u64 64) u128 128),Z1984,Z1984⟩,Z2790,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4202 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R (R Z5296 u15 15) u79 79),Z1410,Z1410⟩,Z2234,Z3011⟩,⟨⟨Z478,(R Z4592 u103 103),Z478,Z478⟩,⟨(R u29 Z1566 29),Z5806,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2493 49),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z960 u20 20),(R Z4902 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,Z7137,Z1847,Z1847⟩,Z2665,Z3589⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5230 u15 15) u79 79),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2036,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z2036,Z2036⟩,Z2835,Z3794⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4226 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1443,(R (R Z5312 u15 15) u79 79),Z1443,Z1443⟩,(R u109 Z2315 109),Z3041⟩,⟨⟨Z554,(R Z4765 u72 72),Z554,Z554⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z6778 u64 64) u128 128),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u113 Z2519 113),Z3341⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5072 u15 15) u79 79),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u45 Z1879 45),Z7185,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2726 113),Z3642⟩,⟨⟨(R u93 Z1292 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2056,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2056,Z2056⟩,(R u88 Z2876 88),Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23953 ok23953)
