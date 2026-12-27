import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s19243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066161770526) (lf 57349) (lf 57349)) (node (lf 15637749897) (lf 129757942218856) (lf 15637749897) (lf 15637749897)) (lf 13758980235) (lf 1135041812513849524)) (node (node (lf 110511187370117) (lf 81372987424776) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 1098992671576195142) (lf 64324987412517) (lf 64324987412517)) (lf 135804116164807) (lf 3522833)) (node (node (lf 954862087250813074) (lf 1062926485121859596) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719541) (lf 12987084341976450695256) (lf 3359063)) (node (node (lf 122606218043535) (lf 891795195497594902) (lf 122606218043535) (lf 122606218043535)) (lf 11806492703664705601592) (lf 128108541542568) (lf 94568200896536))) (node (node (node (lf 2483134469) (lf 9298077839840896450600) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 891802892078989348) (lf 11611234445) (lf 11611234445)) (lf 8117504253868195217548) (lf 2072701)) (node (node (lf 5167751181) (lf 135249057988616) (lf 5167751181) (lf 5167751181)) (node (lf 101716973625493) (lf 1062977062656868440) (lf 101716973625493) (lf 101716973625493)) (lf 53332287234073) (lf 3309861)) (node (node (lf 100615582834823) (lf 135249460641806) (lf 100615582834823) (lf 100615582834823)) (lf 499755) (lf 1925349) (lf 3490145)) (node (node (lf 1026915284316102788) (lf 135250937036836) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 112713432342661) (lf 68726792233005) (lf 116558836432926))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 1098992669428711462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 14295916691) (lf 140753998954686)) (node (node (lf 783713206178758790) (lf 8560172030501967134728) (lf 783713206178758790) (lf 783713206178758790)) (lf 65424767508519) (lf 1826971) (lf 3424567)) (node (node (lf 1253401) (lf 134150351650836) (lf 1253401) (lf 1253401)) (lf 4362575925) (lf 15906709733) (lf 3195253)) (node (node (lf 1035923583082487942) (lf 12348751928) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1035945575462789254) (lf 909359) (lf 138550008840236))) (node (node (node (lf 13355835527) (lf 114359612325902) (lf 13355835527) (lf 13355835527)) (node (lf 12953444521) (lf 936857587298123844) (lf 12953444521) (lf 12953444521)) (lf 134704470204565) (lf 3285391)) (node (node (lf 12013723795) (lf 81373255860236) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651925158) (lf 16980353229) (lf 3195205)) (node (node (lf 828746454143238280) (lf 114359142121492) (lf 828746454143238280) (lf 828746454143238280)) (lf 4228309039) (lf 7986798631) (lf 86871619387416)) (node (node (lf 92919941079177) (lf 130855172161606) (lf 92919941079177) (lf 92919941079177)) (lf 128107132035271) (lf 1108019665060905138) (lf 138551351017536)))) (node (node (node (node (lf 1138821) (lf 138549069316126) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 135255768875116) (lf 11745468587) (lf 11745468587)) (lf 59928551661581) (lf 2023543)) (node (node (lf 900812293645844612) (lf 8707538817509052563464) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325524299813) (lf 1062958370959065158) (lf 64325524299813) (lf 64325524299813)) (lf 135804116066455) (lf 3326231)) (node (node (lf 1237015) (lf 82472901722126) (lf 1237015) (lf 1237015)) (lf 106115288719513) (lf 141302345490641) (lf 3277145)) (node (node (lf 999903581552459918) (lf 1107999867609726998) (lf 999903581552459918) (lf 999903581552459918)) (lf 12953575609) (lf 1925227) (lf 7379517368183718068248))) (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 936849888703348774) (lf 11611185293) (lf 11611185293)) (lf 7449665551) (lf 141304224719085)) (node (node (lf 112159649513604) (lf 8560027915313891016712) (lf 112159649513604) (lf 112159649513604)) (lf 134702859460773) (lf 778333) (lf 3260711)) (node (node (lf 118208171532435) (lf 936856484162600974) (lf 118208171532435) (lf 118208171532435)) (lf 1007679) (lf 1990891) (lf 3178857)) (node (node (lf 30239724216359) (lf 108862791794726) (lf 30239724216359) (lf 30239724216359)) (lf 1026937276964864197) (lf 130307900154029) (lf 109962437656616))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 8707908129171172032550) (lf 16040452267) (lf 16040452267)) (lf 1089988771796639890) (lf 8658067553)) (node (node (lf 95668115988614) (lf 8560181037701221892104) (lf 95668115988614) (lf 95668115988614)) (lf 93696104730989123407855638) (lf 1810525) (lf 3391803)) (node (node (lf 31337759301641) (lf 7305649324896429572116) (lf 31337759301641) (lf 31337759301641)) (lf 8389107765) (lf 16443613413) (lf 3277175)) (node (node (lf 31338833174565) (lf 108864805060676) (lf 31338833174565) (lf 31338833174565)) (lf 57729259987013) (lf 7449976937) (lf 112162266251316))) (node (node (node (lf 1122313) (lf 12349300792) (lf 1122313) (lf 1122313)) (node (lf 12886327468) (lf 9002902928456405270596) (lf 12886327468) (lf 12886327468)) (lf 1098995421161226388) (lf 3482023)) (node (node (lf 10182981059645284720658) (lf 127552744914956) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 9076653868811560468630) (lf 778327) (lf 3162439)) (node (node (lf 101165338640520) (lf 91269531746326) (lf 101165338640520) (lf 101165338640520)) (lf 12953575599) (lf 15638257863) (lf 98966247473176)) (node (node (lf 15637749927) (lf 1704024) (lf 15637749927) (lf 15637749927)) (lf 114912455598217) (lf 13724904574675183108148) (lf 138552156323916)))) (node (node (node (node (lf 1204363) (lf 95668786282536) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 6789149506826970382372) (lf 15772016811) (lf 15772016811)) (lf 130305886871693) (lf 16577880279)) (node (node (lf 1138699) (lf 101164197019656) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 127557308317784) (lf 101716973740197) (lf 101716973740197)) (lf 1108003719927611542) (lf 3440927)) (node (node (lf 47832447049751) (lf 101164599672846) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 140752589668572) (lf 3391835)) (node (node (lf 10773348923201055662084) (lf 91270471270436) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1153027620231151800) (lf 15906726059) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 9298077842039919706156) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 936856485773213734) (lf 130304812884133) (lf 130304812884133)) (lf 123709085556937) (lf 1153060609204256956)) (node (node (lf 1171471) (lf 8560036922513145774088) (lf 1171471) (lf 1171471)) (lf 9002857885867424759972) (lf 778315) (lf 3457325)) (node (node (lf 118209782210711) (lf 1062927584633487374) (lf 118209782210711) (lf 118209782210711)) (lf 1548459) (lf 7852597349) (lf 3342697)) (node (node (lf 10847144912192706764806) (lf 129753513033766) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1026937276964839556) (lf 139104127393965) (lf 138549740404776))) (node (node (node (lf 4764917767) (lf 117661166649416) (lf 4764917767) (lf 4764917767)) (node (lf 12819226767) (lf 891813887195267128) (lf 12819226767) (lf 12819226767)) (lf 64327403610133) (lf 17249050849)) (node (node (lf 18253725704) (lf 1071971069651173384) (lf 18253725704) (lf 18253725704)) (lf 101717107859607) (lf 6241820749) (lf 3375425)) (node (node (lf 48929945329673) (lf 7231952420594004721684) (lf 48929945329673) (lf 48929945329673)) (lf 16980123837) (lf 16443547813) (lf 3219847)) (node (node (lf 57728185999399) (lf 129755526299716) (lf 57728185999399) (lf 57728185999399)) (lf 57729259986953) (lf 202318730346600) (lf 105565330604086))) (node (node (node (lf 40134925950981) (lf 15570526312) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282405043) (lf 1071971073677705284) (lf 12282405043) (lf 12282405043)) (lf 65426915254343) (lf 3178761)) (node (node (lf 117108257235091) (lf 8707610877302113878028) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813337) (lf 1843423) (lf 3391821)) (node (node (lf 1302683) (lf 10067050518) (lf 1302683) (lf 1302683)) (lf 12819292319) (lf 16040911015) (lf 138548666662936)) (node (node (lf 12416524453) (lf 16510484598) (lf 12416524453) (lf 12416524453)) (lf 936859236700815496) (lf 139104664576181) (lf 1835104)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 7305739405685070168100) (lf 59926403964965) (lf 59926403964965)) (lf 130306155323533) (lf 16577650871)) (node (node (lf 11476787339) (lf 9127526408) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 1062977069367787624) (lf 134702322573477) (lf 134702322573477)) (lf 53332287348809) (lf 3178789)) (node (node (lf 118207768879251) (lf 9530179598) (lf 118207768879251) (lf 118207768879251)) (lf 833265998702641304) (lf 942181) (lf 3318163)) (node (node (lf 125906229469349) (lf 13959987236) (lf 125906229469349) (lf 125906229469349)) (lf 11953940565910847266820) (lf 59930564993069) (lf 92369580261406))) (node (node (node (lf 11074183301) (lf 112161863598126) (lf 11074183301) (lf 11074183301)) (node (lf 34637770711055) (lf 8781541983078813581350) (lf 34637770711055) (lf 34637770711055)) (lf 5839167571) (lf 17249001711)) (node (node (lf 3154239499) (lf 8707691939896383438856) (lf 3154239499) (lf 3154239499)) (lf 1499191) (lf 1810635) (lf 3522863)) (node (node (lf 7896026205551489900690) (lf 107762072190996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1564827) (lf 7315693605) (lf 3408241)) (node (node (lf 100617059360903) (lf 140748629475366) (lf 100617059360903) (lf 100617059360903)) (lf 118210990497927) (lf 1135037413930401964) (lf 112161729380396))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1098992670636671032) (lf 131403384938639) (lf 131403384938639)) (lf 117112149942421) (lf 141304157438144)) (node (node (lf 82814444134824463330082835) (lf 1044909887320686600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 15101305037) (lf 3506497)) (node (node (lf 84122774184073) (lf 7305793440084505690132) (lf 84122774184073) (lf 84122774184073)) (lf 1135012671898681516) (lf 7986815079) (lf 3473789)) (node (node (lf 57727112224777) (lf 13960265798) (lf 57727112224777) (lf 57727112224777)) (lf 57730333745161) (lf 16577896691) (lf 138550679928886))) (node (node (node (lf 79791760605869319544422404) (lf 16509788278) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308953267) (lf 1044942872669519940) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3375377)) (node (node (lf 117110136316053) (lf 8707754992490189996044) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 1826975) (lf 3440975)) (node (node (lf 10551960965571011592206) (lf 7305649325995941199894) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1564831) (lf 1908841) (lf 86871619387416)) (node (node (lf 128105521160357) (lf 15972810840) (lf 128105521160357) (lf 128105521160357)) (lf 1044949476249731208) (lf 139104664330421) (lf 94568603549726))))) (node (node (node (node (node (lf 155653) (lf 105563719991326) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 134155988795496) (lf 128105521160329) (lf 128105521160329)) (lf 15772246155) (lf 1103514964915290292)) (node (node (lf 110512261243017) (lf 8707529810309797806088) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538930286629) (lf 1107999870830952518) (lf 33538930286629) (lf 33538930286629)) (lf 118211661586583) (lf 3522835)) (node (node (lf 7822230218758660702340) (lf 8707908114877520871436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101717107974313) (lf 1585337444088922204) (lf 3424599)) (node (node (lf 855771350710796430) (lf 8560181045397803286550) (lf 855771350710796430) (lf 855771350710796430)) (lf 1441222253865320508) (lf 1049465172316979368) (lf 7895990173451506008088))) (node (node (node (lf 4630618117) (lf 116559507521576) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 8560181053094384680996) (lf 15906218155) (lf 15906218155)) (lf 8707854109071898132620) (lf 70926889558125)) (node (node (lf 112711552835723) (lf 140746616209416) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 8781713156148537688168) (lf 134702591025317) (lf 134702591025317)) (lf 12691792317210438565912) (lf 3326245)) (node (node (lf 118207768879239) (lf 140747018862606) (lf 118207768879239) (lf 118207768879239)) (lf 516147) (lf 1990885) (lf 3514795)) (node (node (lf 1026919682362613892) (lf 140748495257636) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 117111478853765) (lf 110016824868412175078228012) (lf 1294366))) (node (node (node (lf 1006706695) (lf 105565330604086) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1107999868683468838) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16309215443) (lf 140753462083774)) (node (node (lf 86871016292486) (lf 8707745983091911983112) (lf 86871016292486) (lf 86871016292486)) (lf 65424767508503) (lf 1728715) (lf 3178809)) (node (node (lf 13745439023113) (lf 135249863294996) (lf 13745439023113) (lf 13745439023113)) (lf 4362575917) (lf 16443580645) (lf 3277173)) (node (node (lf 1035927981128999046) (lf 127555697705016) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 126458200121478) (lf 16040943791) (lf 1425454))) (node (node (node (lf 11208417415) (lf 10403102742) (lf 11208417415) (lf 11208417415)) (node (lf 12953428137) (lf 891820484265033796) (lf 12953428137) (lf 12953428137)) (lf 1098999269653364932) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 107761535320076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653869361651925142) (lf 6510338135) (lf 3260741)) (node (node (lf 84122707067016) (lf 1044949472692207636) (lf 84122707067016) (lf 84122707067016)) (lf 4228309023) (lf 6912794663) (lf 92369177608216)) (node (node (lf 128104447402149) (lf 134153707094086) (lf 128104447402149) (lf 128104447402149)) (lf 114912455614601) (lf 2007157) (lf 1638472)))) (node (node (node (node (lf 1204357) (lf 7527046293573482151976) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 135255903092846) (lf 11611234443) (lf 11611234443)) (lf 12249124504285601153036) (lf 1684411689229664310)) (node (node (lf 7379454317793297612932) (lf 9002686722688942260232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987297813) (lf 1071965570348023878) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568553951430) (lf 3424537)) (node (node (lf 30238650343447) (lf 936831195394785294) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 141302345474257) (lf 3293529)) (node (node (lf 8191210140077751713934) (lf 1062931982679998486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 17248559295) (lf 7449976939) (lf 100065759117336))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 8560118003799113007142) (lf 15906218149) (lf 15906218149)) (lf 1504253957554880526) (lf 141304224719037)) (node (node (lf 918828891447050372) (lf 8707601867903835865096) (lf 918828891447050372) (lf 918828891447050372)) (lf 134702859460757) (lf 761939) (lf 3309863)) (node (node (lf 118209782145171) (lf 114358739468302) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558540946620442) (lf 133056612319460) (lf 3211625)) (node (node (lf 10846928735012546469894) (lf 13960003622) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 954875284611965060) (lf 139104127590605) (lf 112161460944936))) (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (node (lf 12819226791) (lf 7305793459875714990136) (lf 12819226791) (lf 12819226791)) (lf 1744981) (lf 8658067521)) (node (node (lf 783713206178758790) (lf 114358336815112) (lf 783713206178758790) (lf 783713206178758790)) (lf 101717107957927) (lf 6510321749) (lf 3506491)) (node (node (lf 48929945346057) (lf 738671708655091732) (lf 48929945346057) (lf 48929945346057)) (lf 8389107757) (lf 15906676933) (lf 3342711)) (node (node (lf 22542605918217) (lf 13960249412) (lf 22542605918217) (lf 22542605918217)) (lf 40136939708425) (lf 8657952873) (lf 116560312827956))) (node (node (node (lf 1677795335) (lf 13154607172) (lf 1677795335) (lf 1677795335)) (node (lf 12886327464) (lf 9076689904751377694788) (lf 12886327464) (lf 12886327464)) (lf 9003002017000365523092) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 129751768203276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1515577) (lf 6376054815) (lf 3211591)) (node (node (lf 101165338624136) (lf 101165136543766) (lf 101165338624136) (lf 101165338624136)) (lf 12953575583) (lf 15638257831) (lf 100065759117336)) (node (node (lf 101716168335497) (lf 15570960488) (lf 101716168335497) (lf 101716168335497)) (lf 128106595131529) (lf 112434676543674628493180980) (lf 1736788)))) (node (node (node (node (lf 80273610948740) (lf 98967321215016) (lf 80273610948740) (lf 80273610948740)) (node (lf 15771984011) (lf 7305658340891777351716) (lf 15771984011) (lf 15771984011)) (lf 121510062301381) (lf 16577880247)) (node (node (lf 1006739467) (lf 107761266884616) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 129756331606104) (lf 101716973740181) (lf 101716973740181)) (lf 1108007568553853078) (lf 3473695)) (node (node (lf 84023517546404981246148614) (lf 107761669537806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106115288604825) (lf 140752589668560) (lf 3440987)) (node (node (lf 10773348927599102173188) (lf 101166076067876) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 55531042086981) (lf 16040943787) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 936857585284857894) (lf 130303739076749) (lf 130303739076749)) (lf 14027423944) (lf 1153060609204125884)) (node (node (lf 3154370575) (lf 8707610875103090622472) (lf 3154370575) (lf 3154370575)) (lf 9002857885867424759956) (lf 104576584825608356753915930) (lf 3522861)) (node (node (lf 118209782145159) (lf 8707908115977032499214) (lf 118209782145159) (lf 118209782145159)) (lf 1548443) (lf 7047258181) (lf 3244397)) (node (node (lf 10847144912193109417990) (lf 130853024677926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1630279) (lf 1135037413930598604) (lf 98967589650476))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 8560181064089500958776) (lf 16040452239) (lf 16040452239)) (lf 64327135043605) (lf 17249050817)) (node (node (lf 18253709320) (lf 1098992667415445512) (lf 18253709320) (lf 18253709320)) (lf 135802102669463) (lf 8389369941) (lf 3408193)) (node (node (lf 48932092846101) (lf 7305739396888977145876) (lf 48932092846101) (lf 48932092846101)) (lf 12685058221) (lf 15369543845) (lf 3391869)) (node (node (lf 57727112241161) (lf 134153572876356) (lf 57727112241161) (lf 57727112241161)) (lf 57730333745221) (lf 7986913395) (lf 112162400469046))) (node (node (node (lf 2751668233) (lf 15838961772) (lf 2751668233) (lf 2751668233)) (node (lf 12148170899) (lf 1098992671441977412) (lf 12148170899) (lf 12148170899)) (lf 48934106488855) (lf 3211529)) (node (node (lf 117110136283283) (lf 936849886958518284) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558569) (lf 15101321375) (lf 3457357)) (node (node (lf 1269907) (lf 127553416003606) (lf 1269907) (lf 1269907)) (lf 1564855) (lf 16577781959) (lf 6420178589958019465240)) (node (node (lf 11342749833) (lf 17181573248) (lf 11342749833) (lf 11342749833)) (lf 8560226109437932765320) (lf 134706483601589) (lf 2064508)))) (node (node (node (node (lf 2483101701) (lf 9297978760649094119464) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 8560118002699601379364) (lf 59926403915789) (lf 59926403915789)) (lf 130306960629957) (lf 1112522164304265398)) (node (node (lf 13624270987) (lf 127552476479496) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 1108013065641574504) (lf 134702322573461) (lf 134702322573461)) (lf 53332287348761) (lf 3195173)) (node (node (lf 87421443301511) (lf 127552879132686) (lf 87421443301511) (lf 87421443301511)) (lf 864792845495894168) (lf 942183) (lf 3375457)) (node (node (lf 99517413499013) (lf 11006574628) (lf 99517413499013) (lf 99517413499013)) (lf 11953940565911115702276) (lf 8389501005) (lf 94568603549726))) (node (node (node (lf 13221666949) (lf 116559910174766) (lf 13221666949) (lf 13221666949)) (node (lf 61027123585063) (lf 114360350081062) (lf 61027123585063) (lf 61027123585063)) (lf 5704933395) (lf 17249001663)) (node (node (lf 3154370575) (lf 7305793433487435923464) (lf 3154370575) (lf 3154370575)) (lf 31339772796967) (lf 1810587) (lf 3391797)) (node (node (lf 7896026202252887867526) (lf 13959856148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1466539) (lf 7852564549) (lf 3457393)) (node (node (lf 127005875364007) (lf 107764488110136) (lf 127005875364007) (lf 127005875364007)) (lf 126458200129735) (lf 9298226494919463764140) (lf 116559775957036))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1107999869891428408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134705007206597) (lf 3187075)) (node (node (lf 10134659219) (lf 1062924286098604040) (lf 10134659219) (lf 10134659219)) (lf 135802505322663) (lf 16980386013) (lf 3522881)) (node (node (lf 101715094462613) (lf 891794095985967124) (lf 101715094462613) (lf 101715094462613)) (lf 4362592311) (lf 7047274567) (lf 3506557)) (node (node (lf 57728185999369) (lf 13288276038) (lf 57728185999369) (lf 57728185999369)) (lf 114912455614661) (lf 16443662515) (lf 112163071557696))) (node (node (node (lf 92919001325703) (lf 17181139072) (lf 92919001325703) (lf 92919001325703)) (node (lf 1089971177462849682) (lf 8707908145663846449220) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 103367511432038939215151126) (lf 3408145)) (node (node (lf 117110136283269) (lf 114358605250572) (lf 117110136283269) (lf 117110136283269)) (lf 35737953443865) (lf 1843297) (lf 3457359)) (node (node (lf 10551960982613777399830) (lf 936839992024809494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1581121) (lf 13282128667113555558440) (lf 6715371531134182948888)) (node (node (lf 128104447385737) (lf 16375513176) (lf 128104447385737) (lf 128104447385737)) (lf 1663051) (lf 134705544077493) (lf 95668115193886))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116558836432926) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8560118005452542083208) (lf 135255500439656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128656552321162) (lf 9298262528114529304756)) (node (node (lf 756688309476966532) (lf 82472499068936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339638464533) (lf 1153035867104739398) (lf 31339638464533) (lf 31339638464533)) (lf 135804116164759) (lf 3277077)) (node (node (lf 954862087049461892) (lf 9003074034455920082956) (lf 954862087049461892) (lf 954862087049461892)) (lf 101717107974297) (lf 1585337444088922200) (lf 3178841)) (node (node (lf 999886538786652302) (lf 114359276339222) (lf 999886538786652302) (lf 999886538786652302)) (lf 1441222253865320504) (lf 128108541313192) (lf 95667712540696))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 1062939679261392932) (lf 130303739125925) (lf 130303739125925)) (lf 8707854107422429315212) (lf 114852675792889672658288700)) (node (node (lf 112711552835717) (lf 6125057697579801018376) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025301) (lf 9003074085033454960744) (lf 134702591025301) (lf 134702591025301)) (lf 12691760790363645214744) (lf 3162407)) (node (node (lf 118209782161559) (lf 9445471634152094990350) (lf 118209782161559) (lf 118209782161559)) (lf 516139) (lf 1925351) (lf 3539297)) (node (node (lf 1026919682631049348) (lf 101166210285606) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125908377247941) (lf 139104127639757) (lf 138549069316126))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (node (lf 11745452199) (lf 1153035864957255718) (lf 11745452199) (lf 11745452199)) (lf 14430134419) (lf 135255903944894)) (node (node (lf 95667109314694) (lf 936857583271591944) (lf 95667109314694) (lf 95667109314694)) (lf 65424633159703) (lf 1728667) (lf 3211577)) (node (node (lf 31337759301653) (lf 140747421515796) (lf 31337759301653) (lf 31337759301653)) (lf 8389140541) (lf 15638241477) (lf 3162487)) (node (node (lf 1035927981531652230) (lf 135252279214136) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1646665) (lf 16040911023) (lf 138550143057966))) (node (node (node (lf 13355901063) (lf 11007123492) (lf 13355901063) (lf 13355901063)) (node (lf 105564794618024) (lf 8560181070686570725444) (lf 105564794618024) (lf 105564794618024)) (lf 990909030104334484) (lf 3416479)) (node (node (lf 1220629) (lf 13959790604) (lf 1220629) (lf 1220629)) (lf 9076626847213796245654) (lf 794719) (lf 3293509)) (node (node (lf 101165338640532) (lf 1062930883168370708) (lf 101165338640532) (lf 101165338640532)) (lf 4228243487) (lf 16040927463) (lf 94568200896536)) (node (node (lf 12416524455) (lf 135253218738246) (lf 12416524455) (lf 12416524455)) (lf 128106595147913) (lf 68727329169461) (lf 116561923440716)))) (node (node (node (node (lf 1138823) (lf 94569274638376) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 135256305746036) (lf 15772000427) (lf 15772000427)) (lf 114912724082885) (lf 13798700558169410289718)) (node (node (lf 900812294652502150) (lf 90169080578056) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337380) (lf 1098987168514900038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 999917328870719638) (lf 3359007)) (node (node (lf 47830836387863) (lf 90169483231246) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703145) (lf 1153045214564942032) (lf 3342681)) (node (node (lf 29140078370853) (lf 1153003976569585686) (lf 29140078370853) (lf 29140078370853)) (lf 12953559225) (lf 16040960235) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 8707691956389057855526) (lf 12684992653) (lf 12684992653)) (lf 1504262754990112782) (lf 141304224653501)) (node (node (lf 112161729912970) (lf 6789149491433807593480) (lf 112161729912970) (lf 112161729912970)) (lf 134702322458773) (lf 761931) (lf 3326247)) (node (node (lf 100615985488007) (lf 1071971070053826574) (lf 100615985488007) (lf 100615985488007)) (lf 1564861) (lf 1876069) (lf 3260777)) (node (node (lf 10847144912193109426215) (lf 11140792358) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1026932878649892996) (lf 139104127590573) (lf 116559507521576))) (node (node (node (lf 4764852231) (lf 123158187999296) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 936856486981173304) (lf 11745419407) (lf 11745419407)) (lf 64327403610181) (lf 70926889394241)) (node (node (lf 1006739465) (lf 1044949471886901256) (lf 1006739465) (lf 1006739465)) (lf 101717107957911) (lf 6510321741) (lf 3522875)) (node (node (lf 48932092846103) (lf 8560027921910960783380) (lf 48932092846103) (lf 48932092846103)) (lf 12953559221) (lf 15906676901) (lf 3449251)) (node (node (lf 57727112241189) (lf 13154058308) (lf 57727112241189) (lf 57727112241189)) (lf 57730333745223) (lf 8657936489) (lf 1474612))) (node (node (node (lf 2751537159) (lf 1704091) (lf 2751537159) (lf 2751537159)) (node (lf 12886311080) (lf 114362363347012) (lf 12886311080) (lf 12886311080)) (lf 1098999269653250196) (lf 3547567)) (node (node (lf 10182981059645284720644) (lf 135249326424076) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 35737953558581) (lf 778271) (lf 3293511)) (node (node (lf 253979) (lf 108861718052886) (lf 253979) (lf 253979)) (lf 1581247) (lf 16577847527) (lf 112160387203096)) (node (node (lf 128105521160359) (lf 15839395948) (lf 128105521160359) (lf 128105521160359)) (lf 128107132035209) (lf 13724936101521842143284) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 7527091329569755938856) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 8560036937906308562980) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 130306155323589) (lf 16577781975)) (node (node (lf 9597722763) (lf 108860778528776) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 130855843250264) (lf 134702591025331) (lf 134702591025331)) (lf 53332287348821) (lf 3490079)) (node (node (lf 87421443301523) (lf 108861181181966) (lf 87421443301523) (lf 87421443301523)) (lf 864792845495992488) (lf 140752589652176) (lf 3490139)) (node (node (lf 10773348927599370608644) (lf 107763145932836) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11953940565911115726917) (lf 1071986469458493610) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 9298113870836938735660) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 891803991590617126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15034097868) (lf 1153060608667254972)) (node (node (lf 253967) (lf 936849886690082824) (lf 253967) (lf 253967)) (lf 9002839869819446395028) (lf 1827037) (lf 3359023)) (node (node (lf 6715326495144419672198) (lf 82473304375316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564851) (lf 7047258149) (lf 3285391)) (node (node (lf 100617059377319) (lf 134151559610406) (lf 100617059377319) (lf 100617059377319)) (lf 5839069255) (lf 1135037413930598572) (lf 100067101294636))) (node (node (node (lf 9597689991) (lf 138552156323916) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 114361558040632) (lf 131403384971407) (lf 131403384971407)) (lf 102762974726248130400632852) (lf 17248821441)) (node (node (lf 1204243) (lf 1107999866670202888) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 8389369933) (lf 3440961)) (node (node (lf 48932092846089) (lf 828743701202665492) (lf 48932092846089) (lf 48932092846089)) (lf 16980091061) (lf 1892455) (lf 3416479)) (node (node (lf 31338833158153) (lf 135253084520516) (lf 31338833158153) (lf 31338833158153)) (lf 48933166948361) (lf 7852679219) (lf 116560447045686))) (node (node (node (lf 4899151881) (lf 16509747227) (lf 4899151881) (lf 4899151881)) (node (lf 16308936883) (lf 1107999870696734788) (lf 16308936883) (lf 16308936883)) (lf 65426915254295) (lf 3293449)) (node (node (lf 99516071190661) (lf 8707745985290935238668) (lf 99516071190661) (lf 99516071190661)) (lf 35737953558553) (lf 1827031) (lf 3539277)) (node (node (lf 1269899) (lf 135249997512726) (lf 1269899) (lf 1269899)) (lf 12819226783) (lf 16577781927) (lf 7084261376612771282968)) (node (node (lf 15637749925) (lf 15570108504) (lf 15637749925) (lf 15637749925)) (lf 1044945627757707400) (lf 139104664461525) (lf 6420223629252828135454)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 8707691955289546227748) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 130305886822541) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 129751499767816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 1153052360450244718) (lf 103916265447589) (lf 103916265447589)) (lf 48934106505241) (lf 3227941)) (node (node (lf 100615985504407) (lf 129751902421006) (lf 100615985504407) (lf 100615985504407)) (lf 864792845361676440) (lf 1594336947366314084) (lf 3408225)) (node (node (lf 810742502202318980) (lf 127554355527716) (lf 810742502202318980) (lf 810742502202318980)) (lf 117111747322053) (lf 8389500973) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 138550143057966) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 1044949473900167206) (lf 61026049777679) (lf 61026049777679)) (lf 14430150867) (lf 17248936159)) (node (node (lf 96217938911371) (lf 936856483759947784) (lf 96217938911371) (lf 96217938911371)) (lf 34638441930791) (lf 1827027) (lf 3424565)) (node (node (lf 7896026205551489900678) (lf 9932832788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1466523) (lf 7852564517) (lf 3482023)) (node (node (lf 819750800968704134) (lf 108863999754296) (lf 819750800968704134) (lf 819750800968704134)) (lf 117661167575174) (lf 1135037413527748780) (lf 117659287601196))) (node (node (node (lf 10134610055) (lf 738675560167014408) (lf 10134610055) (lf 10134610055)) (node (lf 11745468585) (lf 1153035866165215288) (lf 11745468585) (lf 11745468585)) (lf 121510330671253) (lf 3195139)) (node (node (lf 12013707411) (lf 8707908112678497615880) (lf 12013707411) (lf 12013707411)) (lf 135801968320663) (lf 14832804045) (lf 3547567)) (node (node (lf 101715094462601) (lf 8707754996888236507156) (lf 101715094462601) (lf 101715094462601)) (lf 4362592303) (lf 7047274535) (lf 3539325)) (node (node (lf 11342766245) (lf 127556637229126) (lf 11342766245) (lf 11342766245)) (lf 128106595147973) (lf 16577880275) (lf 116561118134336))) (node (node (node (lf 110511187370119) (lf 78074452492296) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 114362497564742) (lf 1482805) (lf 1482805)) (lf 103367511405016791359471638) (lf 3457297)) (node (node (lf 810731505810817156) (lf 1062963870664851468) (lf 810731505810817156) (lf 810731505810817156)) (lf 11511025036863824265240) (lf 12987084341976450695256) (lf 3539279)) (node (node (lf 10551960982613777399822) (lf 936849887629606934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1441187619047702584) (lf 128108474212521) (lf 7379454317788934766616)) (node (node (lf 12416524425) (lf 16509747288) (lf 12416524425) (lf 12416524425)) (lf 630859) (lf 1135041812513980628) (lf 98966650126366))))) (node (node (node (node (node (lf 1106053) (lf 117658348077086) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 140753058660456) (lf 3154485291) (lf 3154485291)) (lf 1679437) (lf 1135041811574325428)) (node (node (lf 900803497552822404) (lf 936831194992132104) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864357) (lf 1044943972181147718) (lf 64325255864357) (lf 64325255864357)) (lf 135804653068487) (lf 3277079)) (node (node (lf 954862087250813060) (lf 81373390077966) (lf 954862087250813060) (lf 954862087250813060)) (lf 106115288719529) (lf 1585337444088905816) (lf 3211609)) (node (node (lf 999903581552459926) (lf 1044949472826425366) (lf 999903581552459926) (lf 999903581552459926)) (lf 1441222253865304120) (lf 128108407095464) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 95669054717996) (lf 4630683653) (lf 4630683653)) (node (lf 12684992677) (lf 8707908128071660404772) (lf 12684992677) (lf 12684992677)) (lf 8707854109071898083468) (lf 114852675792889672121417788)) (node (node (lf 94567463469188) (lf 6789140484234552836104) (lf 94567463469188) (lf 94567463469188)) (lf 103915996881045) (lf 12691792317210438467608) (lf 3211559)) (node (node (lf 100615985488019) (lf 936849887092736014) (lf 100615985488019) (lf 100615985488019)) (lf 516123) (lf 1990887) (lf 3162467)) (node (node (lf 1368103) (lf 107763280150566) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 139104127639725) (lf 94569274638376))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (node (lf 11745452175) (lf 1062940778773020710) (lf 11745452175) (lf 11745452175)) (lf 16309182611) (lf 2105473)) (node (node (lf 95668115988618) (lf 891787498916200456) (lf 95668115988618) (lf 95668115988618)) (lf 93696104730989123407855654) (lf 999920077649821850) (lf 3277113)) (node (node (lf 48929945346069) (lf 7231862348601457147924) (lf 48929945346069) (lf 48929945346069)) (lf 4094074925) (lf 15638241445) (lf 3252619)) (node (node (lf 1384489) (lf 140749837434936) (lf 1384489) (lf 1384489)) (lf 48933166964805) (lf 131407344877742) (lf 100067638165556))) (node (node (node (lf 13356032135) (lf 11141341222) (lf 13356032135) (lf 13356032135)) (node (lf 11678351528) (lf 8707755023276515573828) (lf 11678351528) (lf 11678351528)) (lf 1098999269653364884) (lf 3449251)) (node (node (lf 46732801155093) (lf 9395961868) (lf 46732801155093) (lf 46732801155093)) (lf 9076653869361651826838) (lf 6510338079) (lf 3342661)) (node (node (lf 828746454143238280) (lf 8707908119275567382548) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575607) (lf 16577798375) (lf 95667712540696)) (node (node (lf 11342766217) (lf 140750776959046) (lf 11342766217) (lf 11342766217)) (lf 128107132035269) (lf 13724936101522781667380) (lf 1671244)))) (node (node (node (node (lf 1204359) (lf 9297933724652820332584) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 140753998184566) (lf 11745452171) (lf 11745452171)) (lf 130305886871749) (lf 13798700558169410289718)) (node (node (lf 900812294652502148) (lf 91268592222216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93091568025198314593337364) (lf 9003056051943247773766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108007568553951382) (lf 3408159)) (node (node (lf 47832447000599) (lf 91268994875406) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 123709958095056) (lf 3359067)) (node (node (lf 10773348927599370633253) (lf 8707908120375079010326) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 17248559289) (lf 15906726091) (lf 9298023787849274884120))) (node (node (node (lf 11074084997) (lf 112161729380396) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 7305793449980110340134) (lf 15906218125) (lf 15906218125)) (lf 1504262754990080014) (lf 1153060609204256988)) (node (node (lf 112161729912964) (lf 936839991085285384) (lf 112161729912964) (lf 112161729912964)) (lf 6936804533563976614036) (lf 778323) (lf 3391789)) (node (node (lf 118208171532423) (lf 1153035863346642958) (lf 118208171532423) (lf 118208171532423)) (lf 1548467) (lf 7315726437) (lf 3309929)) (node (node (lf 10847144907794660253702) (lf 127554489745446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1026937276696404100) (lf 130307497500845) (lf 1376296))) (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (node (lf 16040452263) (lf 936857586492817464) (lf 16040452263) (lf 16040452263)) (lf 48933972254741) (lf 8657838145)) (node (node (lf 18253725708) (lf 1062963870396416008) (lf 18253725708) (lf 18253725708)) (lf 105015777091751) (lf 8389402717) (lf 3350935)) (node (node (lf 31337759285257) (lf 7305658332095684329492) (lf 31337759285257) (lf 31337759285257)) (lf 12953559213) (lf 16443547845) (lf 3187075)) (node (node (lf 31338833174537) (lf 127556503011396) (lf 31338833174537) (lf 31338833174537)) (lf 48933166964745) (lf 202318730346604) (lf 138550545711156))) (node (node (node (lf 4899020807) (lf 1269848) (lf 4899020807) (lf 4899020807)) (node (lf 3691421747) (lf 1044949475913433156) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3383707)) (node (node (lf 99516071190675) (lf 140746884644876) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813353) (lf 15101321431) (lf 3342663)) (node (node (lf 221203) (lf 13959872534) (lf 221203) (lf 221203)) (lf 12819292335) (lf 16040911047) (lf 1245208)) (node (node (lf 128104447402121) (lf 16376266868) (lf 128104447402121) (lf 128104447402121)) (lf 1044949476249747652) (lf 139104664576213) (lf 1753174)))) (node (node (node (node (lf 872488965) (lf 7822239234749645635624) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8707610890496253411364) (lf 1417261) (lf 1417261)) (lf 114912724033677) (lf 16577781943)) (node (node (lf 13624254603) (lf 13959757832) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 140751448047704) (lf 99517816152213) (lf 99517816152213)) (lf 48934106603545) (lf 3522847)) (node (node (lf 100615582834835) (lf 13959806990) (lf 100615582834835) (lf 100615582834835)) (lf 864792845495992472) (lf 843877) (lf 3539291)) (node (node (lf 99517413531813) (lf 108862657576996) (lf 99517413531813) (lf 99517413531813)) (lf 11953940561512800755716) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 13221601413) (lf 138550008840236) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8560181054193896308774) (lf 1433647) (lf 1433647)) (lf 15034097864) (lf 1139544861982818492)) (node (node (lf 385039) (lf 8560117987306438590472) (lf 385039) (lf 385039)) (lf 9002857885867424645268) (lf 1810643) (lf 3506479)) (node (node (lf 7895918115861830975622) (lf 101165002326036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564843) (lf 7315693637) (lf 3375473)) (node (node (lf 127005875314855) (lf 135251071254566) (lf 127005875314855) (lf 127005875314855)) (lf 12027736550504451858438) (lf 1067481769849749676) (lf 105564659515436))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (node (lf 105015105872015) (lf 1044949475108126776) (lf 105015105872015) (lf 105015105872015)) (lf 134704470319301) (lf 141304224555201)) (node (node (lf 1543675923) (lf 1153035862943989768) (lf 1543675923) (lf 1543675923)) (lf 135801968418967) (lf 15101305045) (lf 3473729)) (node (node (lf 10330573028832560988180) (lf 8560117993903508357140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16980091053) (lf 7449944167) (lf 3441021)) (node (node (lf 57728185999397) (lf 140750642741316) (lf 57728185999397) (lf 57728185999397)) (lf 57729259970569) (lf 111830139851395719213236274) (lf 1490998))) (node (node (node (lf 4899282953) (lf 16510050422) (lf 4899282953) (lf 4899282953)) (node (lf 12282388627) (lf 1153035866970521668) (lf 12282388627) (lf 12282388627)) (lf 47834326425623) (lf 3326217)) (node (node (lf 117108257235077) (lf 891789697939456012) (lf 117108257235077) (lf 117108257235077)) (lf 35737953542185) (lf 14967038111) (lf 3359055)) (node (node (lf 1302559) (lf 140747555733526) (lf 1302559) (lf 1302559)) (lf 1564847) (lf 15503777959) (lf 7895918115857467949080)) (node (node (lf 101716168319113) (lf 15838576728) (lf 101716168319113) (lf 101716168319113)) (lf 1044949476249747592) (lf 139104664461493) (lf 92369580261406)))) (node (node (node (node (lf 1409392645) (lf 109962437656616) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 7305793448880598712356) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132676) (lf 1007731)) (node (node (lf 1155085) (lf 134149546344456) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 1153055658985128052) (lf 103916265447573) (lf 103916265447573)) (lf 53332287332377) (lf 3260709)) (node (node (lf 118208171548823) (lf 130851414065166) (lf 118208171548823) (lf 118208171548823)) (lf 516157) (lf 1892581) (lf 3473761)) (node (node (lf 1026919682631073957) (lf 134151425392676) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125907840344261) (lf 7315497005) (lf 105563719991326))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328842320922066958) (lf 1062963872409681958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 16309199059) (lf 140753999085758)) (node (node (lf 96217938911367) (lf 882780299661443080) (lf 96217938911367) (lf 96217938911367)) (lf 31339772698647) (lf 1827019) (lf 3408183)) (node (node (lf 7896026205551422750854) (lf 127553281785876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855787295240175770) (lf 6778560549) (lf 3539315)) (node (node (lf 1035927981531660455) (lf 13960151096) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 126457260597382) (lf 1957999) (lf 1409068))) (node (node (node (lf 11208351879) (lf 10403037198) (lf 11208351879) (lf 11208351879)) (node (lf 12953444525) (lf 8707908139066776682552) (lf 12953444525) (lf 12953444525)) (lf 134705007206549) (lf 3219847)) (node (node (lf 14161191059) (lf 9003074032256896827400) (lf 14161191059) (lf 14161191059)) (lf 7010591510958326464662) (lf 16980353237) (lf 3178821)) (node (node (lf 101715094446217) (lf 8781541973183208931348) (lf 101715094446217) (lf 101715094446217)) (lf 4362592287) (lf 7449927719) (lf 3383707)) (node (node (lf 101716168335525) (lf 129755660517446) (lf 101716168335525) (lf 101716168335525)) (lf 110514274869385) (lf 16577880243) (lf 1572928))) (node (node (node (lf 92919001325701) (lf 8559928836122088685576) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579237) (lf 1044949476047650886) (lf 31339638579237) (lf 31339638579237)) (lf 103367511432038939215052822) (lf 3490065)) (node (node (lf 954846693886673028) (lf 1153035863212425228) (lf 954846693886673028) (lf 954846693886673028)) (lf 11511056563710617518104) (lf 1585320401457348696) (lf 3424597)) (node (node (lf 105014031999119) (lf 936856484699471894) (lf 105014031999119) (lf 105014031999119)) (lf 11806492703664705601592) (lf 128108541542600) (lf 92369177608216)) (node (node (lf 15637881001) (lf 17180917848) (lf 15637881001) (lf 15637881001)) (lf 15772262603) (lf 1135041812513980596) (lf 9297969747952281223198))))))
set_option maxRecDepth 524288 in
private def p19243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3614afb8bf218ca56cc0db01fd2b1608f84f7031502be27c83790c8502b60568009015d25a61b88ac4923f13d430c8640922b05b41b1810b02f5218e0b68365017605f23c4c35d164d1d1e2fa85ef0a551cb61a585a10c4d1c2628183830d8f1c8439186d8830f05c40c346a386da13c432a86410ada0d4426d869b8c6a1634083466189e21982345c4d50b362ad2330c6550cbf0db4321465d88f6199c348441389c218d2083c6330c6a17642a4852a820304040058106811f00bc2a882a303ee068a046c08f000e02321bdc0570119071601d83aa800b001432f865c80df019403740c98e9a1a2a037c48915d901b61bb864480d70b440f681c2800301140238049008601bc035806d08261a8c48a896d1352010412681c50aaa15d42b88001037a0b6406442ff8a6a0642064c0c903021912000c0411662277400081dd03ca265c4de853505fd07160208b3113ba000459b81c1038a26f40ee82dd132e279429a855905ff15ec395872d0cbe198434d86c703220bfc10b837b04d11a8e0228047008601043518863121225a4126857701920f0c57384f706e2061a351c047008601043518709122e26ac3a38b068e131a8c036806b00de011c02180410e8e1e244d9856f0e120efc1ed89a68f1301042bb8b3115ce2c1c16e891b123e24842ac83bf0b8e0f6c2c6891315b224723a3c747121e094c4d94747849e093448f46a380da01bc0238043008200043a38917135609342bb8b3115ce07044f582d103ba155c4df89990a6a1a8c2bd89cb0e56197c34d819304fa0a14143893b13de036c01d846102091d1e036806b00de011c02180410e8e2bec3c48b31160e246a57dcb0d135d1e262bb824d12360f840f48afb16591d1e209806d00d601bc023804300822c043a3890f0e1203244d383db077a04c408f87888e8f01042bb8747160f2b9c2bb80c902620f0a580c06d00d601bc0238043160e1c245804b3783ca0b440e14b07849a15dc02087478e8e0efa57dcafb03851d1e1ed891912261a8c3a38b07121a102448381dd123a2cd601c8b33845615340d0445b86e618fa22bc45708b6131a598c56b03d20702597c5430b0109e613c833e965b0f84595c56907812ca613882e0964f0d141c142a98a9e00f411382a903492c9658886c4963f1d3c3944b198fce02843df4b0381b604ea57dc1250ef9219e39a86c688270114023804300820ae44338413121225a41268ae690cf0ae4036806f008e012402180410002276448a89a9049a07140de851f0a4a15542b8856b03ba27844ee89970a6a1a8c2bd8afb0e56197c34d8191042e086c58f89de882701b4035806f008e010c0208b251356219c4878b19019203140c0800901361c244d383db077e0ef428f8483075a104c2634709808226b458689af160626cc2b783c309121c242ac89b696332c9402380411356010c48789ad161a26bc036806b00de094c4d98b0316032c041ed8b190b9226c2581c041161a26bc2ab87090786147c2928573136e2c0c20384090d4626c44c8822b0b6d1c260208b0d135e14cc2378489136e2c0c20387090af52c9615c804300822b9c592824d122d2c9602082b915ce15dc0238043164a2c041ed83be964b0ae4020857703862b9c036806f0086093c12681e903ba247c48d86a312192c8e20a8434964310f42634b1f882a16da58ec3dd16152c6e2a5841b07612c6620a8432962f15ec588872a962b154c01e83ac8dcb1c643724b138e0e2c463a8869a961f176430d47098e5a198421a870909f6129a586c3e1161715a41df46a38aae14cc00087470af6028439881910cc7198c351409d82ea0272583c44f160d2c261258245067d2c1e00085330aae15ec56a839895b3102456c4af58e5a1a5e39a87088c0b0a642a885db0c0919b634b85030cda1c92346caf50d192c1633486929607156456c4b01922609344d34aff8aee0efa57ec57503852bee4e48ae7134d2be606d813495ef10c42874af58ebe1c6a579c0f101ee004a578c5290bfd2bbe26e846495db15cc1e14aeb8e06140a574c57707852b9e2bb81c48843136421884208e8f155c56c46f78ebe1bda342c7350d091cce3a3873295cb17642fe4ae38ea21b82380c57703851bee3af87008cd319a437d46af8eaa1aba381cab30e39199e333870295c31b9438c86a095bf129456ec6e10ea21c1a56dc11f02d12b660008533072e2b5e2bd8ad58dc21d443954ad38b1a16d235ec6bd0e9a1d5a2c3c5670afd16162c2851f0b0d1cee334873a95a30cec12d4acf8d4a1d3c36f4acd8802131a33fc3570b6218da335c66b0cfd062605f818895971b4c35dc7550d752aae21c847a8ea702940cd82348e7309c4337c20906a60cfa332c61d069616742e787370e7219bc33286f70ea6189c2548aaa95930c2c0b44ac781f205aa562c171023a061a561c1ff04d52b062a783ae8e4f1a6436dc74f0d49031e063800d01910dfe1bf86b98cda1b6a32dc66d0d71147632d87270a392afe0908168957b090439b86b58ebe1ad255dc0db00252ae60b88188956f10f42334ab58b9e189c39c8ab38eaa1d4a558c16d06be0e0c0be8aaf8da22ab63af868c8d2b1c8c34a4aab895a10b2554c4e50a050e1e294852502e2061c08f811d0c350e161c3831f07092a9e0b684e706be05ea283c08302d5141628384a90a09) (ReplayFast.packedGroup 6 0x309e2ae8b17965a14d458b4be180b22f82612cb1103252eb602d8bac9847101c2194c2180620fac0444be580520e640c9844b17c9307e2ae81d3035d307619586bf05912fb602381d317952f2636d8b9f171600445f64b9f8ac6014c36d8b9f035d1cfe12c873e888f111c2ef80e280a301445e44c1b84e20aba60cc5750381305e108852a982b11d4306462b8c5616f2609c4610761304629285b2981f1594606c5410b01302e1b9833e981308dc1334c07871e09b2602c4db0c5d0b36166813a973b013c5ce4c038ade0f0a600c4d708c92ffe1bc8bfd89f22ae25fdc5330af52b7656e839497f3136420f4bed857204ea5e9c53b07312f1619682e8977f08042c24bb980b22efa5d7c5450e4107be0f7805901112e0e25f850e96eb079c02c8748969b11845604b2b80b60ef23afc05b16551d56200809c8e93093c39fc57103810f062bb83c08e7b07945e9473587a22dd2345c61d0d151cb60298b828d630d2c3584723879a2f12390c5651771145e02785168e33014c5d7471781ba2d32389c61d0e591a8e351866082fb05b40be417b82da05ea0bcc16d02f106261ba81888c4b187431246278c3a189a36ec3d317d9036636e80d88d031b7434046cf8e461c8233bc6cf0ced1c2e38c870a8ddb1c6437646f38e7a1bca33ec73d0cf91a0e3aa868286571d5419546f18eaa1bc2364c75f0d911c4639a87488baf1cfc2eb44b38e2e12ca387c71309651b2638784b28d071c44259432b8d920caa06cc68301b12fde2b783ba9717014c5c54b518a722d42562c17115892fd62768862965b075c59640e382e6038a0c2c1710309062e0b8818a830705c40c14afd80c62bf25dec573177901ae031806a9663017c598491f86e6247a573c06715cd19fe270867e97e7105c1d64bf186760cdc1704bef887a122a1bdc1e706f52f6e08a8012977f079c0444b8787a62f6a5b6c55d17b206c238ac0db170d1b2e259832b0d961c525b5c04f177e2dac5b64bd187a62f425f6c02717a12fae02d8b1f8ade0efa352c55b0d4a2c7c5b04be984d619bc1364be780ae021239cc36f0e711b2e39186ca97cb09f408146ad8d9e1ab25cec1d117391ba625b848a8d4b1a9437481b1076e0ae4237813a97c70b2c19f4be183ce02125efc02301420e5a5eec0570276002c0424bdb804e2c9c56a8bd097b32cfc2bd4bd7810a00240624afd85ba2bf2344c0050dd5044e344811297ab15d40df4bd3838607041658b0897a314cc5bb4bc783ca2f1a398c0470af61cc45e54ae9849a2d3a22ec06715d1037e06f84c688b3117422c4bcf847a06ba5e6c5310af52e762ae829e8b2316445ce4b918a922e425e5c01902a201e25e4c473076d2f1e1688700978b14c45b04bc38b1e131a398c7310ced2f063708078977f035c0a381129767057c5d94481890e12025dec06509120f025ddc4dd08cd2ee61008582976f15a45dac05b077d2c061608b011691032e00880ca976700b40454b8388e62e0a5d8c5290b8d2e0e0e7856317062ebe15f8b8a8e9f1ba43a7870509492eb62b483e5077d1d2e306874b0d5911b60ac808a88d311a425b846c8d131a24367870c9757150c59d4b8397060eda5d4c5210b8d2e9e2b38580974b130c25f848a8a2f145c14fc2bf03610a4e14f8293067d2e8e2ef833e9743035c0894b31849a2cc25cfc23701892e0e5c186ec890312042634b9d848e088c04c82148e971b3c3a547458e9e1d125a4c56116912e6e2c685b697330ddc19f4b97803a0e625cac58d0b8d2c0e0ad8b02972715942e34b918bb218a42fe4b4184220cfa370cb410dc12e3e00e8b7a971b158416281b09717158c0d8406b8ad601aa5c4c37909f2061a116c72f0af508861168221067d2e1e1528102970b186c2b6866097071c643554b81897e107a5bfc52f0af52df629485fc96f714ec2268398892718b419f4491892212f42494aff80ce2bfa5bcc43d091d2dde227839896eb2d84024872f0ceb01e4173c7190ce90b96172833505cd2dce2fe82750b792dc6005800702692dbe003813696db157402781b096d71aa4343c7350d0d0ade03083be856b0adc19782b496d3135c5b3c4ef0a1d1c06033870096cb047c27b848e8c0310c4300493787ce15142bf413d827a24dc0a889c0827b053c0aa893c827304f4007813892d725ac5b2899d03aa270a5b2c1d903b6264a4b5c89b1122075c446414592d624f44e0814512e125ae4b58937029a24d24b5c153028e25aa303c0db01f9180626b850e8b7b181c29186008b7316f429085b8884f10c426c84268d63187426a80a10e5a168410e87590e7a1ac25b1c4f10a1d1ace36e86b296c3156c2bd4b5f840e09020d2c5530349116622c84c696bb02540534b5b8bb217fa5acc5d90a9e17fa5abc36f05bd2d5606d81368e631b3c3984b538a962b4a5a8c021043606425a7c09501891d3604a80aa8a2b135c26c83b08a27145425a85128d9b0cac36e86cc8d831d343604751887e17823a0c7510e812d3614980fc9697082c0094b49858206c22f5c053076d065629e81950bd62d1e34f87438e6a1d0a5a2c271067d2d0e01d80fe96831d443394b3f8db61ca259ec6e90e9e19c237fc74d0dfd2ad630e8ab4967715942c04b3995c2065259bc74f0dd12cb61428535004a064a593c53307a615ea583c04f057e06bc580c2fd0d4a)) (q (ReplayFast.packedGroup 6 0x358e1b8833e9ac308342ca4c2d806a30b268cc11109d605ea68ac2fb0709344614b82349a0708d4104826a98b3077c62c4ce39abe3582075c02501d533262728d02991f011c68c4c5b804234525e8c3d317a1078e0f18c5a98eb0dcc6714c3589d630d2000c0170001319e0e88c8e98730d4c6644bed87b22fb25bbc54518cd187e0238c74859b00a461c4027804e2dda0b7c0e1059903660b780d88baf187c2eb4ae980be2ba266fc5511a2131ae0148c6a993f014c64f434989a60d22668c35119bd2e3e1ea8b8e97a7009c5e94af982b62be2652c4db19a1315e0f88c56831305c40c44c138a9e304a617c03d185d07ee0fd8ca48783019c1e041a5807a06926b0c4f9015e353c4b4856d0c35357e1b58d049abb13342814d5b89e614426acc35501f217e41594b57836a2d5a6abc34306f9355632c80ae8cbb19740bd4d5385e60e12654c17d195203426a8c4eb021a05ea6a7c4f906f219026a6c3fd09a212ca16fc11d06e20b7a6a5c5b1082535261bc8182883700bc0f98b32881f103c20d84c69a8f006c29a873481d7114414580ea983f011c60f4be595c62c445f24c138076304a5dbc3eb176d3516014853f0731043e086810f1001350e00383be9a2307c46884d41842e0bfa69fc2bf16d92b8629f802915c134f6014853f03212b861cb8ae1032134761f38d1c8ceb313c0a786750d41313e29f8c4e9a7714cc1cb4d3787b634da69cc64915d6189a69bc415162908ce01a82329a6b00f45994d338ae2093c5ca485d83ae076c42e4d31824a059268fc159010908ce2a6823303412f2e2b685c68dc31b845e54c798aa231e2230c4611a3d160e2a381f50b051c9e3938190815300ac0544d2f84a6031a62ac06718a934b62a085828e5b0f3c3964d2b829611cc6534d1b8a9600c41f48d1a972716345c94d2982e605d401880129a4f15ac2c041ed8ad607b2578caf10b6907b60f685809a4b11bc6904bfb85ce1cbc5fd4d238076181a690c049076d347e15681049a3b152c68dc415075934660e7815500f1345e0b98175002534565a886a105ce000267ec4e719f92e8602281431741344e2b581c0986b04340bc4afb89be0d5457d45778aee019c61a4d118546067a687c0f90622059a36ac54b0a92118a360c6c10da904be094812f0025343626686fe9a1717c42fb852a9a130dc427b8131030d341e27b811f0309341627b811f030d04b61b8812d0305340e05a817d0d1a1412680c6810e4933fe26184bf091d33f60be8cfb8d1a140267ccb73055d33de4558a2703a6285a67ac4f50c8133ce0da82e499c718646714cf1824605a2677c3770c8533b61b6865519c91ac610386b099d70da41334ce9805a0222673c3510c69338632a8ce099cb0d3418783908eaf017c0de445588aa1d5a671c12505c53386278851099bf0db432983908cb713d432f42418482196c21644498bba112257cc2d100c62be206ec5df01b933761a683908d2b1a541204cdb80c606f266cc54d033d1a5634a86b699af135c65b4cd58d6a0902389c4d50e251bfe1fe840a88ab1bfc22a41b983722d5a1a4c3490bca1892669c54b075d334627886510a210a3e1a4828f0c49333e2a783ac999b15c40df41078ada041a071c44101c5332e2a681a29993065c1584cc7887a1232662c3fd0859330e07c82b2998310cc2894cbf8eb61b3c27e4cbd854a16f265dcb0508591af62b983ba851f1af41474cb9887a118a5d8cb850ada2ec265bc4ef0a21196e32d86fc996b15cc5da47598aa2067a379c7590de6102a659c039033932c62a3819e995f01941de4cad86ce0c241c84cab819e32a633e8692994f011c1e7856300f22cf41db4ca58a8e328e01781a08ebf0f943af4ca198d20a1c5924abb80ba2aea64fc563035d037606e827a81970174065813e8003000403c4c9d80c22c7a64dc01d02aa32665e08b7a992f151c2c04bd180322f2c3708bd097a7114c5e9473f80be1cfa64ac5471675324e173872f192315742bd4c8f8aba2c9a646c5271761322e00c83d516ed32261f08c6c98ef154c63b41f98a8e07e459d4c73807231ca5f2c53f17c9321e27b8ab88bb7176c13d4c358aa600f461a4c858072154415681a2990700dc1d54c818aa600f41d84c7f8b26085263ec01d00f131ee1c6833e8207036c150810298f307c415181a298ef00f41d7422d85ce08b263ac23d183d2fce2a283e717e52d3601d8b4c97e700dc5f94c3783c630da639c1f90a8e31c615081a298df019c58e4c69850e31a2636c065161531ae29f839698bb15a462e4c698a7a064a633c3e70b0531961ff859498c709c41714c61878a1612592cb2505f9317e2af81ae98bb0f8415b4c5b80c630da62ccc570e7a147c0d181a10522087c584833f059e06f262bc227053a067262ac5770381314e10f833e958709441c48ac298a301640454819857e2062627c027050a064a14fc04f053d31362a881a2984b30943954c4b896a123a624c51f077d311e28f81a0988b03e455b4c438232038a620c547034130fe25e850e987b00a429f8b77050a30ee3738663032530e629f819115c20e6261bc56b0a8e30d60e181c103461ce40d04c338aa6068a618c03107d20222617c553034130b611481a08e9f051c344c05108e61d3a00fc0d70126007c3444c2b80ae057404246898d120142614c02f0339) (q (ReplayFast.packedGroup 6 0x29e41e58a86918f0f244634e5987a20f5c5314c43888a310a5bec801070916ee2a48b7d0b75395e2a18547056139562a283ae8fcb133426587e49ca7201424a88069c8b0d5468586369b2b138420f4507862203e42834cfb8a9a328a621c27318852146722849b094221422f6c5ed13252ef66b78379177a061a3f6c4cf09961fb267cc3450fe5302e53e8a9107a2232a01bc54b006d28ae1a98cf89003200c40087f68f830d0c1a287c09437245c47280cd112d285602d802f01112846346817a916f139c67d817a91530d7c6ca46458c261912453c271181522960ac81869097212c45488a7039a076445248a99096076c0e888a4914f229c0e98a109097212c45481c903aa2292454ca2b039622da425ca1b142a073c45447958efe128440f479390ae1e5424a8792909321244254e51823e1232727c4cf099a2152726cd8d067d17f6293851f0bf9392e3bc849f10093926273835f1c8f140c346817c90030bcc4004cfd86ca33f2424c495109139163ca84990f21390e15985d91b331a046cc4e418d9e141242bc49b093e215a335c66b070935ee0068d7a9c7f003c00381049c7b137c3a386329c770db466e4ab1868a2ac271cc5c50c3519d600e867485af0c1c186827a826b038419f4011802204d2070c2d701c137e60048df89c6f05740c34e358012001c0614e33805e0212060c4f50c850046008800f018117762ee84c69c6307244cc4e2f869e3742716c3f5086d33be27a8cee81c30384715c5df04f523f621a88fc84ef045c13b4cdd861a3372714c12300aa05a2675c4f716f1336667583908eb31d6466c86309a970d14313432b840e0d1c1954ab18c962ac2360c3571a950b1e137835b07021b041634dc186ae0cfa211c4dd084a37042114e27814608d231ac67f0b6218e430a820d0e8d041e08386349c4b004400780c48c171c443054dc1873a10da164c2f10591041e2d381069aaf18645bc428d84de0a321bec26f05da0df25abcaad16ad30d605a8c3498ff0dcc6e048b186e222c25abc6d11aad09de13b8b5697e3094c134425584aa31fa578c54915e109162a381a2848709145f8423f84860c9411f45ff8a86160429385fe87030d6c1c04d1986c63462711c11504f530ce070827a959700f4619437d86fa2b2c1464e218a8617fa70fc00b001e021270ec3e3091937ae668826c8bdb37ac4e145e78bda14642f34d8f861e3342479c8f3116a03344934d6d8b8635b216fc31105bd24ae1aa8d8f0c6d23ee49588fb019a232a70dcad91c01386600680070155385e1aa85f909be18da5dcc02b177138567098bfe81f70e9c07d8aee9c27094c0574e119c0200bc1574e0f8a4e1602706c4ed1bdb02d46f64e0b8a52149430d4e09887a381e1ce8aee9c0b15242da4e0389ea1912700c2af0d0206826ffc43d09ba0e742314dfd955a37ea16fc27105bd37ee1b18d7490b715c40e1484d90b62132590c4dd1641223644d888f039a22326fcc007018931fe04c8c7e9bef138420985a5020d1a4622284c682af0d0c1c140c98d2203240ab4681855e154415940d38d02034a6b1c2711ac522b610388ac9b1f0ac42a68d8e9b13362419f46958b7e1a5209ac05d026937d627b818a85c709c41714df386d62ae26c5c4dd083d22c627b8131031522b62e08d8a914b22b445281d7116137666ec8891134a074c4e14ddd8aca37726f8c0b7019d1976275865c9bdf27a44f7844d139537b61b18ca89bd707344d24121824206e2083cd4f020e02ba6f4c3530bee16b43184de795fa35ba6f2c0b501a135e602b8d789bc702dc4904de1830e017455c4ddf967616046eec5670c892f9e2c08b3b0ace18fa5b8cb7117cd376e6ed81d5039e26426edc88f039222326eccdd903a2073c44d4dd9935e076c4474dd793ee27e42e489f49bab0a5c19f4bd780aa2f5a6e9c1d7132137461b683909b9f33345ea863e9833016460c4dcd80b2070a6e5c3c50af537261ba866e9557125c55542e382620b8a6e3cbd515ce06f4031849090b7192c42d4dc5968e17a26e1c3450c49370630c86449b7f1b441c24dbd823e05926ddc0f9056936e62e2806c9b6f10dc48b4cab9aea02d46554db58aea35ba6d9c3770a5636442e2825a9b6317e46b94337866e08d216fc1b505bd36be25b848c9b5b0d7c6ba4dab868a36a61af83830da22ab46ba40ed841e0cfa074c0ed000603a26d3c4b709861092071c0f904e6038a335c66b01a12f6e08d8bda9b4b01540444bfd86f202c45fe40e3822a038a6d1c16b02ca015c0444da182e609cc3374d91817e36426cfcab9012a35fa6cec063038125a627c89689b372ae404c8d7e9b3317f41594d97856a30bc2344d95955e05f25d4c51f175106b636d81ac9b270cec19882b09b2302f400945e184ea17826c7c2b1056600e40d04d8d84e6004a6c5cbf506ca1a5233dc6f10cf5184e30b86128cd719ac36c4d8987fe100410a4d87841e096a60bcc17067d00d601a8c409b0b017c0e14d8384ea0cfa6c0c5230a3e186a6bfc187157201740624d7d86a60a446294037806e0ec26bdc011027517762ee852a9af301546a44d7780b206f26bac0b509da05f2570c9d715c2268a6b9c39d08d135c621a89f29adf13e41bc86449adb17142954d6b852208d2309c6130a5508361068c649ad302d45584d678b8631926b2c6b90705) (ReplayFast.packedGroup 6 0x13d46ab42c786820b1a1bec34106f934fe0278d3e9b9305c46e448c1879e23026abc1251aad2dee0168b7a99730d9c75f4bb389ae32e2313c3550c4d07ae0f58bb28207056c0814e6184023a3a5adc4e11cc110462a18b5a812f104404b420d8b5208325f5c3e317d511ce32484728c6b18d436042c785da0b1a1bec35b06f934fe0e88d3e977b13e45de410786ae041a783c4f500da08442954f0589ea14ac3204f0389ea3c061a8836d1dff194c7738ebc9acb133c412444188821192254c35d095212b421682410dfa0c846b24efd8c8e385277dc4f10c853be61c789b89def191c48f4ea189763a8277ac3031de9370e2678dc29db7127c76d499189ce218a446c991111a26bc0e5899c819f02d4067450d886214325abcb571ae911e64fe847912e12c96218851282a70a145968153164922a606688a2859322a41c2426f84de0b2222dc61308b531162fc8c449deb06d45944ef381a234042814e9394f2302c74988bb918222ea778c0f9156d319627483b5085d08461088c649ddf043424d88b6955f2abc5fa4eed8a862b92775cd0101a13ba624d85009dcf1a6c3204ee58b7e1982771c4e31db514ae30a86110a55348e278865506da19020bdc4671a46118a064c0c902f532ee65d8bf48e4f0b446bb42318036072c0238727036108961128231067d3b86040807d0025324e299804703a6324c63e4edf812a00cc55d469b8ada1a6a76ec06107793b6e26585009db313bc5f74ed78ae2093c5f181be8b1f229c30d40978b1e025c2024c258aba011c29a81d500363b5c0d88ed900f20bc46128c909db314d41164ed78aba14d40ea8bd8986f0efc29284048a3714c428d8bcc8dc300e461b457783ba15da204c1f30811134e3708c8a88ab134c22a4ed580620eaa022c01b008a01e25f2c0db02b200b45f24ed385da0e02768ccb509192d662de8b5908c93b3e2a085b49d9b0f6440f4ecb80ae056404341ef805a07ba764c15f01193b1e1b68e0296df002c5b74ec585ee0e12761c47913b519d60ea86749d8313e475e4ebb86ce3aea75fc301165110764db8a0b047a2482085c10b08393af6329865e9d770c046314e6b869616747354eb980e632a2752cea513453ade0b7833e8c7f0db431f4eb58ca627ca759c4d30872039c22a437186e2061a758c35f02ad3abe27284fe9d5b0d741c14eab8ca61b02733ce670a090dfe267837e9b8719346e1437f868a39ca191c30107210a3e147875d06460dfa754ce8d12793a9e1a68ea69a0b0de46824e5189ee3942753c27106020aca720ce410eb53a9645181cb1371376e4ff89d7089e25124c9cddb13253a8e1b68ce49d4313042884e9f89de122a74ec6550a2610c468fc43309b2347c2884e9b88e225c274cc4ef0919321e1b58c869d2f157c14f460b8c161aa253cca79079e0f641ea8a649d2b13d426348c1878e0f34460439b80520e6a464c3d311911076273836308393a4e1e388c49ce30d947384e918ada2e52747c3ed0b092f8e1678be29987147c29285b6976701645d946278bf2330a239c34b0b3a133c31340238a6e008a238c47112da11d44f2447188e611c44ba4e8d9d1624e422689409d17114422789d2999f11946678466975f0fac5d74d1f89e210da5ddcc7117752dee02b8d1e964f08dc60f4ad596f62b54593440987c62852011c02308113a260a686889d0f012400c814f00f13a1636d87291ced31c601c8c70820700e40814b978a660f5c5cb4bc197822e5a741c52f0e69118601e8460881310241cb4c7d87ae31f2740cc770862320273fc05903d6022225ec4d7097939f602c802f03c2022273dc54f156d39e607f8ce5020939de29983c916c139d62a381f50456067a132c38f04c9264644681d903a62642738c0b31ce139ce1af84e70e1122b605d88ac98870d2c2ce8c429ce3139c26786491c8d39ae2738c428e830dbc32246c5816a3922361c4f306d6061a2f4c01d0a6e0e621cdc53f073511b602b802d08d9145e15f82fd0d8617a436d85168bd31b1436187410db639aa243c4870d79146e28d85e8806b07d401a4e6f845230ba01ac229006939b623785eb8ac617aa735c5e90a360a7a2f3c029089a0a1c2f38c68934b0a1c5394993932626940e588909ad7130c25c846297870d9405984e719512d1e2778cc696732ce445588b9039222ca59ccb3903aa073c50b4b39943a072c5164add95ba129254fc4dd08c50e6e59c839a94bb266454f828714b9203e2cf880e8bcf2d1c2f34b8189b22e0428644bd88c612f4288463186a218c255bc4d7156d1b561a9833b1ad516ce36a8bc30b65330e1388305198539a61ba84f917fe061c08a8d909ccf173c39d871e9ccb0ddc31f4e638ad20eea632c5a518c939862d585f50c6d32ee05d8cba9cbf194c48f44558692179422a4db180be344a6b3c0f91b61351e0ec8d4684ef0c2c13b4d398422359a67ec4d71ab507b62a181ec8d4b006c4cc405380a61a925e4c05d1791007e026801e9887133c69c4625869618925aac0ef188528460598cfc91b3018c5aa48c7801a001c053441d9422140a01bc41d006d165657e848a8427084c2ca48bf94f222fc46388d89cbb0d5431b42b1866a0cb415846c78a0a1b1c1c2427584ea1d4272dc099067d09ce005827301e6380272cc3d714d9358e0b88d628f2b25ac3ca4a799cb2)))) (q (q (ReplayFast.packedGroup 6 0x1a400c803b003e0114007806302d203fa029c055078a00642ae81d30512014c339867116222cdc03c839d13e20f6c20b841513fa27944768a0900a22d444ba8103134101e602982e70e5e074c02a83c50032304c50685311921014e02381d300aa0f1400c81f1134214d400d8079028227c41ed89fd13ca052c4ba80db08c2304c50687230e52014c36d805d1bc6307a230c03b073a2b620f8c28903e20062144c1d300aa0f144e28c251342118414488ed045227c420b80ac88c3157402a83c5003219c417386db0e5e2e745e68975141a036c2304289802e0f140efcc8f13f901160ef8c70803f006401d8877003e076c0ec89c518b2268200fc28113ca007c505858d138a0a244fe401f850227942ad8055078a006401d887713fa0a244e281e518b2268428d88ed003e25d40a58051167a011200fc0190076036c57c82d1037a364400f451b93fa351c75f842912410a2600c81551a8e26842a981dd185a2cd44768a09002e3a0a140cb1700a9078676f88ec8117071c3a44055803200ec5a68a0d0a6201541408289011622840f089a1003631a4588872b0a36334c50485c914161cc45b089e500ce2c7a28dc1e113420a0400c8b4d141a015404588a1003631a4588872b0d3e1d0c143844b0e62146a0f0c08b11420a2400c8b4d141a0a0402a8531007631dc58a844b15fe27f44f283d902aa156c34487350f2225d400b80f101f2018c476801301460692045c289003200ec02c85771342154c63b81e1034603e4045457793fa0a24140805500322d34506857700322d345068c6900422ee4476457796221cac3918720851327f414483d9079a3c344504289850215e400c8b4d136e157450680550a6200ec5e68d3f0e5e25d417382891d962282144c2eb0032207c4fe806902aa0814000879118ee23b407c822903490a0600c89c5050226840f8c1f105510a064e28577050207944db4281938a1df42bb805500322d34506853110ea21e42ae81fd1142006c02389fd19222db439587290e5e2c4436d82e705fe064c0d7807905020a241b08207029630723bec57703fa2284398c3d913f915de2bb88a100aa3b344fe45779d92006202ac019038e01544e282a9134207640e688a103d626da154c55318e101560e380190076076c0eb81d1114226844db8bbb0aa631dc07c81a2803f0334490401980aa28144a1887713fa007c45083d90032279415489c50e9e1df44d0803d18f215dc50689b70a62074c398477d80aa281400c89e5055227143a789fd003e22841ec89430a6a07643be8731136d1df602a8a05003e22840ec801913ca0aa44e2894313fa05441ec8bc703ca058c3be8b1787b627c23a7c55d0aae26dc50580670b1b07943a442a98032279402a8a0513fa007c45083d91286076c15489a1184a2c5c0a989b70aae0ae4505824f15cd0aa602a8a0513fa007c45081db003227941ec894310ee15dc4db855d17da0b9c3978b7f141234dc4f84019928627f400f88a102a2015450283d900320ecc2ad874f138a05ac0ed8e87162e19c439a89a10db62cdc29685310a5e34845068a0908de11c41548d35045607744db8b8b193e0ae42e08139141616345a985b70c5237da3a7c055140a156c4a189fd003e22840a883d9003221dc61389a1007a31e4506853108a21cd43a781d312ea26dc0318c58984f05446a3401f93fa007c4d08c2713ca0154502855b1e2214d44a18f151e2e271461586ed0e5e15ec0e689b716ea282c2e489f11a362822615c055140a156c0188051185625d278bc1d7162d3c560e381fd162e2712613c9fd003e26847888055140a250c78a81c703ce07f44db8c2713893c564fe801f134201545028f1107be207c0e68f1395fe26da788c055140a0f34786c9e513e2346c5f58a091cb71724505401f93fa0154502801f079a396a00fc9fd003e396e4f2840913e1007e4f88055140a156c2a981f3185a23b4018894307d23694044892100ae007c4ba417f818a05fc72d472195fe279202ac0551242151478688a1176e0fac39089e51e1f10a45054f0d80aa3c2e4908e77819a23b45f989f0973f15ac5bbcb7713e12b0e4908035019a23b202ac943173e001c02a806100be22844f289b7003230f44d081f5188209144fe8f09079e2b0c59e85ea973f2e7c4d089f103ea0f9c2c24ac390ee323c4e28ac31af92e7e4a18b9f166226da5cfcb9f13ca31744f84b9f9842228401289f117e623b473b8b9f079e27f25cfc1cb008e01e462d867114122e7c0048d1c9cef05444fe4c3d984222840e5801b00ba01844ba89e51a5627f2610c055040230825f0c2a10e4f0fa44f842a193fa071c1e289d5187a279404789b716ea282c15089c503ae268420d85c914110a865ba8a0b0ab60a8401689430dba1b7c59b8051085225d4490824d0e4d0a865f08c2b0282057c4ba8689089e250a047c55b038e07340e889a1138a00bc20d808f185628245068975089a014434486eb028e2b8c4a18023054223b41148c28987b0f8c4f84b8797ca2dee2ad8e77170e1ca44a18b3716f601444ba4be58a6607f40f981e7138a26844db8d3f187a319c4ba894317ca1caa784c05d00c211c275fc1510296250c76f89749d1f0a8c6264bc1803a2f0264cc01d07aa326264dc3d519353146005800702752eee0178c5083ef023c0fb8bba9aaf) (ReplayFast.packedGroup 6 0x85c60440198032006c4504019802e275400f8027138a00644db801713aa27f401a80451286014c0fc89a080a7011c29f81cb09a5011601a89fd004e271400c89b718e626840ff8053008a303c504405383fe2eaa022c1cb002e275429f8047003a28342268b8f19320b3437381410296086c331897511da064c06d803300a500d64fe8027138a00644db8047002e27540228a09006a01546398543134228340e5844d171e326416686df0296086c36d897511da3b7c035405594160114504858b002e275429b8019136e157c4fe8027138a011c00e887510f200d463989a103960154506844d171e326416686df0dce052c36d851d0cc606bc0d885d5032608ec19586bf04dd015600c89b7004e271401a8c731342072c0ff80451412005c4ea8537008e383c15281ff1c42180c225845f1782050418e838f19cd00d600c89b713fa005c4ea8045141214dc4a18c8b0dbe2cdc02384d30396268401a88ed019a24844f88c5d13ca17ac78486e30d0a009c4e281ff00aa09140048d6f0185015600b89d513fa0544227827d01d101164fe8027138a00644db801713aa01140e589a118e639d44a1827d0546113c0a88a0d17a61b8c34280e8808b27f401389c5003226dc023801713aa01144d08c731286134c29d8a0d054639d2022c019136e282c2af89fd004e2714023801713aa007443b853f09a607fc4a189f1008a23b4066892118ba16444f28d2b12ea056c02a821703221a6459b807880ab0174133826d046e09441c681af067e1aac0b786ed1cd90116117803304da1064133874d06d2361c0554027803226dc00b89d5003a011401386ab05ce077a022c0451342005c4ea83c5079627942b48582804f00644db801713aa007401380550dcd01e62f5846f1791009e01389e500f225d40328b0d13e101e602289a1003226dc0e78047002e275415f829f0356157c11b8a0b17262824011803511d9009e00c89b7002e275400e80270dde015633b81de802301740bf8010804f00644db81cf17160aec15c8c9f046e1c644ba8045134217ac237802714122e4c20e8d6f0195009e2748047002e275400e887510f214dc2f48397087213441fe80270e1e19cc3338c8f08f5009e1fe84e912ea005c4ea887510f210e41c984d10e1e199c23d8027128601e401c8005012202e455d8920808b00644db81cf008e005c4ea801d10ea21e429f804500aa19cc3388ae316221b6c59b8c6b1a8a34f40c98c6909a209fc14189f101b231744f28c9f171617ac10382bd087213a41fe86ca81b328342a18217002e275463584071a8a2cdc36d8019136e14fc43a8879124201ac5cd8a09004608642cc88ed1c322c344f28563193e17ac28e823908721b342eb4079887603646a6406b936e282c20e8c5e80ab00644db801713aa011400e81de80931a843728c2318d5011600b89d5003f0f544fe401983d2005c4ea80191286006c450804913422cc44908043003e27146308674803f01244d0801f0036228400c894300d601140f689750dc627f450680d70d0a03aa024c01b11422cc4561401f8036228400c8943029e050c4e2806b12e9006e73089f0803327c400c856b002e275402a88a100360f844fe89e508e201240358d9d138a007c64d8b2f1419006e4fe80551142005c4ea801908de0f044f283cb0ad634b4504887708e201ac0318d9d138a1b8400d801f02aa26844908c5b03c1015600c846f07da1d7c4fe846d08e1006600c89f100aa22841f681ea80ab005c4ea806b12ea0114371869703da27f450683d5029611342524045802e27540f689fd171e283200cc0190b09006e00d8720803300644f283e113e1006600c88a1138a15ac1d980451b62344c6ce81bf124225d4096814902d212443c180bb0eed0116598801b1241007e43b81d5134200e4620824504960a5c337401b8852093c505401983de0fb44f840178036281400b88a1003227946108baf1e1e248200dc055002e1c9c4504019802e22845db83df00aa281200bc01f140a01e44ba801713ca019458e40178032007c502801b134231cc4e28877007601e44ba81e3136e073c06d89fd02aa0f3c07e892100ba3b7c55d88ed0136005c0008ca70ce211bc36d8b8b057204fc0c08459008a31da07ec01b1342007c5028429141615940fa8b7680f3006400f8a0513fa006c4d08c73138a21dc03c89e50e5a26dc370805f158501e600c801f140a006c4d08c7300d204240b489fd138a05542a2803b07ba2c746378b4d075e003c4db8a0d0896073c28b805384fa03f200dc01f140a006c4f283dd18de26dc0298c3d1615014e490801f1cee281200dc01f140a006c0e381cb173e26da00dc01f140a006c4db8b311e15006e00c801f140a27f41e780530036151401d88771a56158c4ba89f117e60f9c68e840d11da0ebc50484590a722d4410d8c5b0d3208c40a086db0572033464f8921046e060400840538032007c502854500760eb4022c3e713e1007e00c8055078a014c4db828113ca156c03c8c13141a27f400f89a103b2351c391815502961ca44e28975166e018c1688d251605007e00c807900aa27f402989b7050227942ad83c50aa6007c0228c8100c627142258e8912e901e64f88055078a006420b841513fa23b450480791342076462d8141029611844ba407980aa0e7c1ce8053136e)) (q (ReplayFast.packedGroup 6 0x107620e8012873f16bc1cf8da688773bac282418b86ea062a0bfc0e702fd10a61d28a9e883b2d2c3aa441986823b4a1eec12307b91056091848d00b6058a205c4f706ea2ae40c381291b2110266668bd51d8d0f7608c80128787192440443c196960cfa1c9c0131dc233c21bfccb516f10dee273866d13210b2605a82c8864b1e4c4ff421d86861334050859f064a3574258840b0dea1ae4359821c864b0d0c38e87250d5e1ae410ec21d064a055a10ec0a10b3e08721a5c4d90a12131a19cc057027d0cae018816a85e30bc413d43218892131a18fcaa90d1a37ea17fc4cf0a061c0c38942f593260bd46ec4227843e089c19f42f58a8e377a178c5270a52171c6b742e7816e17042cd868b0b9e0c8418f8abc85c70f9c23142d98b8202dc33241918c9e17040c842d59b421ce409d42d198a2393202ac34b00a90b3e2728c42859b360c2c742cb80a202dc15ec71b0d6a08fa15dc0b306ca3ae215cc37902e20d44760865319c609545d18d4e817713b42e080bb17ea2c1466242a589e608c2151c0c712450a762b9829c825f14ac09742a18a9e0ea214fc4df0e8e18ba14ec3c300de0a460308d48851f137c319862f065e16ac2d2861308b61d446b6428b86a2194c319428988861782141c2f906be2d5a140c6390d3509fe3268345099e0a3c6e1426f850a2702097c12f19d509961bc861905c50946272842a8497137c780423b89f203aa11cc2c516d508c626d86570a2108b66ee857e844b2ffc64e8bbc84332bcc00983a708c908562fc867e83f30eec1de851f000e0eb20f8c3ad176507be2468573056d07b61d583a9000e31220f5c1310c3233aa0f1c1ff03fa0fe20f0c271060a31d20efc4d90a19070626c8af6837f186424841b1857e28d20cfc34d1689067631c825a832302dc1ae84e509521c24554832119aa1c6a0c5cd9103150606325878882ff127c1a484550eb612bc3678eda82df398444c412d825a0bc417a8840825b1e1c176878c812300a4048410386ba1c2207ec65913e503ae1b6835109c23bfa074c20f0139036601c824481a70cd456840c38516030a065c5d31829030e6e28192817308940d040919a8a14fc61d408f809e2e3201ec03d1d1d022e15888a5056901e667b80791492072c46e407983b20734459406b955e1e22033c5c1017612a4724405f867213043214055899e167455a40538c9a0dfa028c4cf1551012627680b5156101162678cbf0691010e1a988a6806b0ddc77d402786ea3702011c923115223ba00fc7010b29007627086368037066c6c6401985b20b5419f40178026083c5a58c470381000600c8a05002e275400083d313f900060118001002e00641fa801a8003005c4ea80231142007400f8019140a27f400085550aba155c3a789b7141627141278067038234cc0aa8ae7078607745048d09134234bc490804318fa00d43394001802e275400f8019140a14cc5ec89fd0032281400f801713aa008c450801d15aa2834013892100c2011402488ed000205040aa814b02a227144ba8943054a2f1c4db8c1f046e031400486068093008c4508019140a2ba45a78b27136d011600b89d5003e00645fd8a04804f27f400c8a05003e005c4ea80231142007456a8a0d0a66009c5cb844b045a008c450801f0032281400b89d500862f444a180cd18fa23b40a08155029600cc4e2871512e9009e00f8019140a005c4ea853315ad008e00c8a05002e275400f801b13e20f8c4fe8b8713c9007e00f8a09004601144504023804e26dc0e38019140a21dc0ed81d9138a008c4d04045803600645f08a04804f006450281d3039a228420d89a0803f006c00b8019140a007c4db81d3004d007e00d80170032281400f89a103b2009e15088a0803f071c00c8a05003e1d2472d401f838e00645028877001a001c02f805900ce248445089e503b6271462b801f043e3b5c787401f98ae06740d082910a3e148458481bf042a2f8a00dc01b1142007c43b81c7003228140ed89c503a626dc0ec89a1004628242e685c9141e282c045824f199a001c13282cb059e315c62940238a9a08ac599819f0012001c14e82910e7a2c24292821517c606f200fc9f10046005c4ea8019140a14cc5b0857b003e2792011c01b1142005c4ea8019140a00743958ae3184634ea00fc019140a1574789401b8046007c4f2801b136e079c4fe8019140a005c5bd89d4804727f400d89b70032281401189a103ae27140f58943003e27942ad801713aa1b7436f8b3700a225d40ae837a8047006c73e89b6803f3c4c00dc01b13420064502801f038e005c4ea8a1513ca023c4fe401f8036268400f841b1411007e00d89a1005e005c4ea89f103e610246d289e50112248400f8ae3004623b411488c6803f1a9c05b8c9e8037006450281cd00361cac00f401b8036279400b89d50052006450281cd15c62c4469d82ff080e085c01387290db601145048cc313e2069c5f582b71242012c0354045803228140e6801713aa00a401acb1105fe2b8c2cf8d3a804f0064502801f802e27542998c908037006450281cd002e275400d8be513f9006e00b89d50052006450281cd00d221d443c89f1003617ac00f86a7193e08dc13380491a81007e27480290a662b8c5888d3b1a8a0bfc1fe84d108722f7c06984b2803700a40e686eb0dde2c4435682ff193e) (q (ReplayFast.packedGroup 6 0xcfc4898e09120e2dcc29b8e8b15b90136042801b069e0dac1c8801b010a0754360862f002a321c6fc812b1abe0e2c039836b09ee05c41a784fb1b3e35fc0c38d090136004418c8b210e2e0a5444b86d50266220444f8b2308a6224a00ac393003618bc04281d50d820d3c052839f018e0054040807d01462d5408c8dd102820f14184815f13e627fc4bb8d771c1225141f183e91df216f474589e70ac61a2200ac39f018e02941c9801b0c5e0754042846f1c3e38bc1e28407071227cc49183e307d239844f389d7140e0134299855b076e1bac5718395072e112c6ed80151cf10e7e0528221803618bc6af8bd7190d02961c983c5003618bc04281d5069e08846af80c7073e008c0b48229045e0294259439f880e085c18489f30046371c114841707e508861c9801b010a075433180c71c5e1b041c4887b0046029411087171c121fb41cf89fe8cc70e4c1e2801b0c5e02140ea8407069e13ec1b58c8713e60e441b584f702e20d3c10b8d9f030e34243ab801106321b546be8b2307e73a945704393803618bc04281d50d8213ec21b83f3037a0e4c6af80c7078602cc48b4393811a0e4c44b43f389f610dc04289f287430e841f941d5803602140ea865a8af702dc05a87fa881313946624393871601d43248852871719243cb431786da3c1215dc36704f105ee0bd83c283ab006c131808509f610d427a836d0c8207547488521167627cc4f585cd13d900fe0ae815b007e0f720eacbcb19e905ee273817b057606f6324883c82f71e1473887968267192442c412b8c922092042c01b04be0212078c25905c9021600d812b1abe031c04281d509f610d43298d5f0c8e0e3c07887ed15521c6c556831681e3382407b80f107260034051412b83aa0214317801b09f60e3c1c586630256031c5eb84f71bc234240de82f4825710d41c5838f190e05ec27a861918fe04cc3a48007025504ce30c84f505ea0b94099857a82f710d41c5838f09ea102417a83e307da2dc40bd82290b4d15ee1f68e330b4d05be4e089ad0af6073c0b7446398aa371c0dfc125037d0e7e725837b08c505ee248848d073e05ea336c77f093e208a0eac62f0036075406384f706d6357c5eb8d090eae0e3c17a8897137e27a40aa877e8c9b05244c241d58c5e006c331838f137e075432684f518fe3b1c6bb86150c6e325c2ca464d96ea19320eaca1b112e08a40ea46638c5e1eba25ac4b7096a123232bc4f518fd19362ca8c950c6f26ac71889be8c6b15145d3412b98aa371c0958490810b18bc00d84fb071e0e2c2c28437137e27ac31a80c71bf213dc6af8de1010a225c31b89e88c6b13ec00d84370c5e16144f5838f0c8e321c326863513d626fc2ca81d71cfa2662326c38f137e191c44b81db0c6b194c6b286348c6f076c766463590220dec3fb462f84c6006a2f6c43d0bd2178404345eb841602722f4c031005a11922f0c05700b6331a2edc4cf0fe5175e57f8cb505c917565ac84668b5b05ac60983f48b4f17b42d381d11ba5169e4ce81c9135d16664cc859903ae072451e459994ae0734514459593d626fc0e889aa8b1f147c608458d937e225c0e789aa83ab07544cc45839d5227ec22989cc8af727d40e889ac8aef0f641e988bc8ad71b0426fc64f09bd006e3ef864f0035137e324884e8037006c3ef44a589f635c222fc4f7023e062a156c4df188908d61268ea483d70d4c3a9412b826604ac05141b581f238220bdc639036903f62fd8428812f10f4245806516f1006e00d817b012e0854203843d089605ec13e821709f6196407e41958736268a07ec0fd1bfe0e744eb839b1c0e0ab44d14097803610f4225817b04fa085c27d845f0c4217e470b84df0b4e16b427a852b000210d443689ef098e174c04b88e5045626640108194803707ac2b5817b09f614fc1ba820902e20d4c5ff84a51b4202fc05e8d910036029411a82530b6235522b5c7e50d8a1e8c3f28aa902f61c9435c853f09f610d46e4871f0cfa2ffc05880bf017a006c4cc838501a207542b2c25d0f5d14fe0c887c2862f1f0c4c887a2841b138472241b5841a14aa0bdc7df02f606d41a08316885f35b4783431789ca09466b487a283d7149c3d141b58f3a0d7c36280b51aea12b426784cd09961a4c3e787c90f9619a421e8251076613d431a848a82f706d421e87cd09ca13dc0b88bff03d602c418b835709be131c1fd817b1ca22d941d9863508561bf433486b90e3e106455484cd0fa505ee5ff84f7087a05c4263809b03d60de45c48d7f025205ec2ed84a4862f13ec0da81eb087a1f34272853f0cb22ffc0588317015e10bc728453f8dfa19a435c871f083201443ec41b58f9a1fac2658aa90e4a1ae420c8191070a0bac17b87af0fae1f0c0da81310c320b92217c5bf076610ba293c6c50a4b132c3f5451d868235a228dc4cf0fc1145e26587dc8a1b130c6ca41ef823e13dc0f78b6481fb13ec21b80fc804f082401344d3899a1f9a18bcd09062e04b44e344d193b227ac1e483d1139600c444b44b38232048c1ee8b4b1c4d12a60b98690883b00c401d8162814710740518012894b08245cc447b89ce391a230c4fb08c111b605a8e4a88c310d44f4412d88c204b442144638f0a127c41d4461825a118222fc4fb08bd11863c582f9107d117e32c8d7088ab12dc625444386763442174c27105d1) (ReplayFast.packedGroup 6 0x276a021c0430f85006e1a78969171204541bc84f91bc22ffc0b884df1bf20cfc00d82f08087010c3e641a9853a300c6b7404380863414186820b06f233944b4830f19a2098c3f78bff0162191c1bc84f91b3e35fc04d82bd09f61f5c3f987af0b820b9c0d487e7047e108c35a85970e6e173a15ec2bd092a2114411885903520b2a15ec52509c61f5c3d784fd0b8206a415e430d8086082c15c82418f7e01543f9420b8a7e1f7a094c4730f7d010e02184f906f205c40948015041504f605b842c825313e41bc817102522ffc5c484df1afe38946fc819f013635ec10f8b2101fe0d84323876f17fe02c4120849708760884336830d02790d861bc85c68483170414a867106c2090227fc4ff0b26067a336c66d0f6211cc406404389f20de40b88b891afe09a400a80428483081c27280b716be090435b84ad0d9e3aba339cc4113250b2e2e082ca8ce31f6402a87b48cc712543f5463d86aa18f2320c0b71dd63aba2e3ccdd04cd04be1d383a5025d0ba62e3856f091509963b880550ec904c61bc88b10cae099430c813105d20c0c39f449989321f8a31ec6471bed18ce42889fe8417082c5c4462f8d9e0fca09ac17106f202bc6a78bff026a2e2210cc4dd0431186e5ca851f15a5185e2bb88ca8c270cbc5e246118016001c09f4255849e379a09ac2550269076e0ed861103ae07245244611944e074450b41db94be28740e68a2c839f18440e781d103b622ca0e7ca49039e23722bbc5770635184652f88b903a628b22fbc93d126a052c44045f5919a302c1e688c48be300ec1d6405f89761304773805e885f018c0b44429860209c472b85811a4e159c65c433d9b26096a13ac63904ea35b215cc2b917fd0a7e27083970606177c0dd8e5c851f0a7c14785a50b5617bc6b6845a83770d541bb85f703750a7e69c828f053e17d42e2845a85130cf42d285ab085e14ac2f88288867b138472e8d39041a17dc2e28f06842317d421441bb8be218446b68b29042206ec685428196b613842e185c5050235b471e8747087e1d4431e801d08d60cf4207461189c20a0410886128bbf16942d586128b6f16ac10645a181de03d400944b1816e02d43b9431d8ec204443b5419b8336004a094c12909610c6e5378a9107aa233216bc31d05ae0c6a2cac8bf14f222ea2b8c3f90ad20fc229ec7970c961e321c8c4d50721088e6c08e0b0c3617642ef8631067e088c2db40c38a7a030a19dc49b06750c8e1a683228ac719243f9454d89c63ba229bc43510d913fe5e585c70ae232e226fc4f906f2366a105cd7f0087082c0218d7a89930b545c4446188c212ce10f87ee88c3126c23044b189f20de46f08b8917fe05c41a88ec119a2095475b41b784e20dcc1818c391a16185c0db8b2888c7083c16b433b85f2114a159c33b06620aca204c10f12e10d761b28eee844301cc21d421f82161f9a10ec64f0f19042e085821d1dfa087400a821f1a1208843df42ff84a63b0210fc4fb043a10d400a80ad06ba02c417f88e5014213343db8aa9043e3b0217fc2ff0f7d0d765ff821c844313946ae87250d7208843eb42ff89ca0bfc3f9421d843a13ec00a835d0f01087600a84fb043a1fe41aec435015a0284472421d843a191c08584fb086a33bc05a8253122d0876204835d002a1fe410e880286bb102400a8463096202841ae88088963005420487f888c7194c05684628813139c26685030e3a1bc420480a10b3e3432204c01509ce1334281871b155a245437b87b50cae16fc05a840885af0dbc5a2424b8c9e1f7a110c35b02ad061e18d8801138d01562e0805482530db427a81870252321c0b883510ca6334475e864104aa184419f82d704cd042e3e181d509661f9c3b781d509ea042c12584b1052a0882085c10b002a0b6400a85b9014213ec056859f11f90886272822085b3192441b410b821620e416c810b03aa132478184cf10a912ce2648f031c9d11ce720847285b3075408582d909ca140c38d86b5016e12cc3f485c11cbe2d7c1b087d2896713ec21a80151d6a20c216cc10b002a0b64417410b821612cc26f80a1107a0d76266835c89bf12cc00a88268967042c25886b10fe512c600a87be892f1e0424f883288c723bc050879a843f1c6c2df86f70811042e10f81d509ea092c72f84cd092e118c24f8e4b02162112231c1d509f6118a24bc4cd09ca140c38d8aad0ef22fd43c244638ca610d454b421f83aa13d4329865f0b7e1334272821e88a7193c36340558c92015205cc54d01710e46325839088870a9c6ea440386a6110a1f9c4951dc5067e1b3819e8783125c75943b789be21321cfc0150fdd0e5e1b78ef482a7075c0a9439583ae32821c9c3551a1618ca1c8c59b1a950d7617f87130b4212c43794295893e1faa110c4ff1a020882115c35d02ad08860508df0843f140c38d86f717fa1022109c4030425075600a8268837b0f5c64940f189ea31fc30c80f082f715a42454133871e1652052c3670645021601883b0809b04044a0401b9c560f0200ac01b04be02140ea86c1002a06f40268069014a2f0c1e140a58442013604281d50d82006c00a81bd0c5e04ac1c9804d018e05ec1e184e701660d9465480a508c624440e7890e814b0504360812b078a101c1a7846f07120c24187885f1232371c48781cb03a6243448d822b043e2b2c6398547123a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce443d809109f6196410a879310dd043607f8091073e008c00a8139021a0c744bb410d8122043c27d802301fe0e7c00a81390cb208543c9831d12e103fe08780ff01221184323856a81ff024413e8053073e126c07f886f0e7103fe13e84fb01fe043c32c809108c2101c10b8023073e00540338139064a0e744bb844b13ae04341cd8187032e268a087c09104fa097c02940ff812209f402983771b4211841a9820900463aac10a85b1051207ac42b813901fe21bc12e82d7028903f6271850281230244230876e8123008c13e805309f60244323810f07860edc1c584e706d209840958073064637b407e410f8122191c13e805306aa104c27085a50726043c2e289f91cca159c2e589f4821f191c57d82890f2503f6324884681f71c046e68575092103062e286151d8d029628f85210b6d024613e805301f60ddc04880a503121fbc060843d0b8603f478240a593fe024613e805306ee03ec27d810f027610f414484f5014a03f432c82610342377c1c78091011a1e52048c34d087a03f405284f506ee112c13e83c5053637fc1ce85f31ada3b1c30a8c171a2e21a4438886b10ca178442e8090827706243f741379b0216d2094c71b155a1d8468c876a81f7008c13e805306ee03ec19280c11a5e248c23689fe81f703ec087c4fb004609f4029812904c21964144829f027225c43f7810f063904a6136865302521fca098c4cd0ed9029e45f859514f22304464406789f610dc4f94023826209f402980671c26008a033c13100ce11bc13e805302760d341ba8171015e353c12481368047008c09884a4804704c4033846f04fa014c11b8023038e18cc19283c508960e744eb8091134607740fa81f31372281c4518b97159e307a011c27d00a60dd40c1802304e204c413e805306ea05c439c8be9069a0c0466c402380ce11bc6bd8c5102de112c203813104fa2f74319839d13ae008c05382170329062624d876e82df04c4033846f064904ee27d821d076e18f423041378b8a0b32098c06708de09f402984fb0262098432c835509f20dd40b88ab903122e2405e82471ac60b42098cbff04fa014c126813109f610d423080bf00ce11bc1ba8171026e13241364137871e097c3b181330c6e07ec2c6413189f6019c237827d00a60dd40b881310cb20d5409b829f17fe02f405f82471c9a31445c441378cb20d540b88bff048e0b5c5c480bf017a0d541ba817105aa05bc628813b04e604da0b7c4e104e206ec49541379b1a386a098cb8900ce11bc13e805306ea05c45ff80bd017e091c1a68e4d033e3142088c4f91be5042e3d882cf0f4d019e25987ef00ce09f4029810b022206dc0c780bd017e04dc098812f044a0984046858502de3a4c09987a8825f10f40b884dd1d2a0ffc09741b784fa014c0c7827d00a602c432380fb0ede08840dac2610f5d042e033827d00a613ec08880bd017e10dc09b810b031f094c32d41379c12029409b410b84fa014c130827d00a603ec08587ae82df09646da8d84826f03cc0094111990e019a085c38f049a05ba07dc2950edd032603281a88167083c3aa40678ede09f402987ef09f6087c20580670cb20edc4ff8295014b10f407d406784fa014c144821e80a70154021805300ce02941b68647069a11bc1c5818100be1e4c3bc8cd1036e38ec1808d7d1bd2373c5f38139133626b44fa8971039a04443bd40a580860154237805300ce042c3e1877913222ab438d84e30a06133c3cb40678192191c029834d014a01543e1804300a60324033846f0272043406380b31211019e230813700ce0f0a09bc46f0272126c20440c980aa014c3e1804309360d3423787a306ca04341ae84ab0cba18240c7836704e20c040648ebb19722dbc031813702e60abc11381dd1c01063e3d1846f02720d74267818f03021fca0c7c35d0996133c086849b131a194c42c41818ca62bea033c36d069a1384329805f19ce13fc2ef863e80a701543e18043031e019c0c0877900a61e5a0c0c7751ce21e3a033c4fb076e06d403382bd0a9a1c9435c81810f4906d628d835d0f3d063e3b7826900aa11bc3e180430936118410a86c1031e191c0da836506ba35442658517155a1eb43688d14836b08342a687250d721e7c68a8798819303941b284e308de0d7408684ab01921974175860918c623645944055873e010c3e18055036a201a085c653021506d645687bc82172bec192405583aa01540da84070216191c751405580aa07543e181b50fce13d40758206836b0b2c02a87c3036a0dec72782ad0fc906d60ea805505961f0c02184f501d613ec06382f1087a137407c81b508ce0b64577843707fe115c059886085e31fb41bd42cb85960152174c8ad106d0b6621e84f501fa14ac1748ec6859707543e18043043e13d4165836d069a005427d80c70166217c5908d891b6e0a6e704829b1bfd0b2e10f84f501d6081c1788015043e13d407582cb040f00541b284e70c8e0b6432d88630166081c34a42f1899e0dea165c36509ce02cc0be8aad0e360b2c456883485973b6c3cb405583aa1f0c021801505961fe402a87a4859700540db42bd899e1e92106c4cb0f4107560ea87ee841716840b541b786da194c2e34195845206520c7c621032e071c10b84070b6227dc4cd8539031e1a7439985a30b12162c10681b713f215bc09c863908f2) (ReplayFast.packedGroup 6 0xa3c07b87d71bfa19e2085cee1157e004a07fc7bf0fd603fc01584e718861fca07fc02b09ce132c281871f0cfa0dec00580c10f9a1f0c07bc3510ca609843ac87af016a37940c6892500d208d2071c347031a038a07ac125159103be16787fe81c70bbc14640c18fbe002c01584e7018214743d940c181823ac206fc17501dd00ae01587a2817f04140b980de817b02b405e402b805602b427d84351632239205ecb1911fd01165f880ae805702f45c4811509f20de46f08bff12d20ae46af804502e2002c27d80c901de130c0158e6916ba108c30d8d6f070e04da015c43f098603dc1d384691c422bc46d3802b1b1502f6022800b09f602f405f8bfe817b09a400580bd008a13ec086829d06b20de427c80f4817b09a45c480e3053a011426e837909f205c408e811b022a382c6c080ef098617746ee80ff073a0fd45ff80bd1dc103fe07184f902e2011426e811d1b02382c08d811501de130c2ee83791bba0a7427d84371cd213443f140f5971213740b8811b022a03840778b41067e130c1078af317b60e9c23484111c0a108c20f802b805638b2078c11d1c45038e022800b09f6038a077c4dd098e100410c40e39a9e35bc1bc84f9171225a408a80ef1afe323413d80e281df353c6b784dd1cd217142e180f7074e1d1c1408d7308d618b421b850c817f02fc077843d09ee047c24681ef00c203146ff8401012a2bc421140bf887a13dc08f848d06ea2b140f78061017a02fa077c43d09ee047c2468b790ae605c459083ff0e8e37fc54f81ef081e37d4196801c81c710040b88ab91b3e02642498422817f2bcc703405584821f0a022c7eb008a357c3ef80550086132c55483410e4a1ae405f4055899601145ff811f00aa038c1c286d90d9e2aa2071c2eb01e2019a02ac00b0f660d0c2728aa90e121c941ad86b90f8e0e1417580f0808b01543ef82b901de011202ac7ef07e61c9435c805500860d0405fcead0f8501563f783f30e4a1ae438e8ab30872132c02a83490f7e10643f784e31d8a055c19383290d060fec27c81710fae1fcc3d783fd023a09dc3f380bf09c20c8205fc30b19e5019e17687d680ab002c3e640458fde138c00587cd008a1fca029c0f5010205aa005c05304fa002c02187a280a7014c2ed800b06f61f0a029c27d00161f0c02980550046189c03387bf0fbe08ac3688aad1a321f5a033c18100a709f400580430f4609f402987ed00cd014e13e800b00861e8c00587c300a602fc26585170f762abc11540bf84fa019e005805508de03bc50887c280a7363c011400b81fe008c00580bf00a613ec13086590a0e019a05fc05315f617e4273802301f2002c1888d591b760acc19a8199017e1c6c0718aad06be2a9c0be810904ea02c40b081e704b502fe01182ad0fde02fc6b384990a09038e0118053055a1fbc38d8aad1a32189c0c087d0817f134c28140538f7e03fc02987eb0686132c7394053817e09843ef400b8046002c02980bf01f22bec70b85f919f6301c15a40bf8046002c029835501c603fc29280be81df198c3f740e384e20c1408740538046038c07c80ef00a603fc273810b061e365c2f187f3099e2bac312410b89ce310c427405381de014c416810b0bb6048a029c0530f35038e07f80e302161fb405fc0bf06c61f5a091c31f1055042e01181230015038e07f87ed021603bc071884903c2008a085c023025203e4077800b0fbe0d341878e1104e2042c09587d906c63322095c4e7004603e418784cf0a021c74559812b0c4a178c6cb412b899e008c07c834d061e384413887b506c622dc0848164825304a43f94123861e0d3409141298216139c3f685010e362ab4077800b0fbe37ec011830f069a139c3f685010e3a2acc09486250bc61f5c0318ea68253008c415812384e2043e0318e108217014c3d2805308e61fe2077c7c11b5203fa060c6d1155a36b2005c0ff0046002c1878305018203bc156810b10860d8c28b80be8217008c06080ef055a149436280ff80a61e8a060c00b00a61fbc07780c101fe198a060c023061e1fbc18282eb018203fe6038afa8183138c07f80c10a2e140438d8aad1a32210a060c0c1070a1b6431787d481ff083428087250d720e143cf40ef8046002c187830500a6176c3d186c501c70c7c42140c19a322ab46df40bf816a11ea005cdeb0015018e138812101221682005c02302d603d40778ac702d2014c136834d017e042c1bb800b09ea030409181c305e9002e09f800b00c619ca05fc02304e2048404885a104e20d34340836f1c86366459482430a520aec12784c10e8102460ba8462801725ac6ec8063027e070c0058c4680a7008c05f8d7906ea014c0b88bff017a02441aa826d00fe091c726409180a6008c05f809101c601fc1364091817e35e401180bd0b4213ec029810d09f20dd471b80ff05be01fc6c0809115ca07cc15a40bf804602fc18880fe817f008c5ff80bd017e082a086c6591a9d03fe029826c81fb083c2d040e396aa117a048c0e317b6004c03d8d0e80a7008c6af8375069a09840b884f91cd20ae45ff8253048e09346b782cd0ace002c004802319ca0c3c27d810b02660bd47708436804709f4029809101fe008c12f821c804709f4029809109f6043401185370e71008e07f8091073e008c0868131025203f2086c091002a09f4029810f021a)) (q (ReplayFast.packedGroup 6 0x1614013414d919605344434183898611142f5801283032c5463b840d164105fe1da87e2825f0fdc09787e282fb019460140a7814e1f8a0b7c47f095e11f20b0c43d0b65043e087876e82af12fc2884151875a39ec1d5414b87221f9a0a3cb8900ba2ffa0a2c8251046179440941438286203c41041438b3a166c4054139827207c209ec55f179d04ee07387ea82732ecc01d8ab6826f1ba428841358aae156c2ae8a38817b113c05e41338b0215c42c2413192fa22d40a58a54825f17d460583d9079e29fa094cba91675048e25b8c3e82430dcc322411b865a0cda087c5f7021e050c0a88970821f22640a3888480d7192c035401d99a60eac560801c821b12e45c1410388aa2d9a00cc01919b503de277823081e319845d88d2281df135c28840eb9b9a10bc0e140e3913a23ac066891c819f1ee42ce87e881830fac01883ae817b0f4c56f86dc8017002c25140a98016129a052c64b0fe5028604a80a8813f18546dc409189de0702033c7a701421eaa02fc6550a2501562388ec30001014631c82130a55010e27682c88057105c64140278c2e15dc72c831a804713d4087401b8612334200ac7f1001700ac01380cf00160ddc6d080230086006c00a820906a613ec02f805502e2360c028405580be01540158027019e002c1bb8da10046010c00d839f09c6024403385db0a050246067802700560974005405f80aa00ac01380cf00160ddc6d0802300860e7c048825d014a027c02f40a584120d4c1bb81711b06097427c8da10b62029469c81eb1b6609540c5409f8e4a1ae406787d71aa61eba048c0cf004e002c02a802b073e0054048805f042a14142938e528123033c005801b004609741bb8da10086019e39286b90e362ab40678dad16f9017e269805e80a319640868e39015d010e1a983050122018c1388c1b0242066a013c0270f9900ae29f80270f86010c00d80cf01ee1e7a013c027003600ac3ef80c100a20cec3f7839f01d6038a015c02700aa0be43f5849f08a5009e067809f00a203bc05e802b09f201542d8835716b619fc2f785e304fa033c3b781910f86009c69c8d6d01e235bc3a08d4904ba182403387d701621ebc163837d039619aa015c0cf013e006c3ef834100561fbc26980cf00be1c9435c8ead020502f600d80cf0fbe027c1cf84e306821494067805f017a1c9435c8103870a0bdc2b287c281df033c02a809f073e138c1a080cf04a103ae27c8171087a2c8410883ff080214ac0978d6f174a35ac2b78746818711dc215402b819e087c00a802a80a3030c27a80510fe6015417c80cf02fe030407581710fd6137421e8b21080204bc2328a9f01ca178c13f40eb81860054028805501c71efc14187a28187014402a82f90fde126c22940518ede015406787f3099e014436287250f461ae420c89690fad01563ef801b8036097c02a80cf001600ac07180c3047603043b440c3819e002c02a80c3059e20a2071c0cf001613ec07180cf00aa002c06188291cd603ba061c0cf00161f3a02ac01b00aa030c00d825f0fe61394081409f80561dba02ac27d00aa030404f80eb0f46139c3f9810398861efa075c25f0035038e3298d71013f194c00d80cf0d8204c40158cd104c20c6202fc4e3019e140a02ac76f0036033c12f802a8037006c02180548037006c329836d00be0d4413e809f00ab015400d80cf018203ac063865306a2104c2cb84e1051613d4360814119a218cc491832519be099c1e2839d0896268c18381ff03ca07f44eb8d450272281c4dc88a30dbe25dc36d814b0c3e399a02ac0550036194c06784fb086a031c49780b70f85027e7608d4f0ada33445c48bff026a0b4c0708015161e37042c8863080ab006c32980cf0d8200ac091401b80360e7c02a401b819e006c08d80430fe605fc26780c10a9a1c6c38f86f70cfa1cec27c81710f861fac26e80e3013e0e743f1409f819e17046f881030b9e027c1fd85971b4e131a08dc129002a1fbc00d811b019e00543f7849b0a0a1c6c5568809132220f2094c133059e04a2099c80905d220f2094c7f91ce2209a08dc4cf019e046a00dc76f0266010c13e801b025104ce3e18133099e033c09480150fde138c281837b0e361c7c35a873b016e170477985d1047e074c131879882671f1406780f70f4904a6067802b0251048e06784b10545033e125836d019e191c6728022819f033c3e640e380ea128432040cf8496033c2b1823b0182038c091839f05721dba091c647019e158c11d83511a9e02bc2b6817106da11bc11140e3819e158c11d80c112d21dba067c0cf04be1e8c323856309f6033c3608435018e02d448b40cf8f46158c06781230f7e1f5c1b18dfb19561a3c58c86bb09c20a2c2f180e30369033e3d181230ac609f432381310f7e1f9c2698b190b3e1bfc33d80ce82471e8c09187c282630db402f835109c2104c14785ab0b4a0a2c301845b049209e2095c99b04de24f2094c2650ecd048e45687be80c30ef4657806103050476308841c82371e8c1ae87c2821f18e424740f786f6170425680f681bf037c10c4063860a018a081c4e5027903fe1a6842881ef13b465d40c385fe2ffa02fc33300bd009e0b880268183050423040bd8c9e040a012c025018500ae3df802b1cd61fcc060865301ee13ec21a80bc81ef030407f802b0016194c3e688ad0f86) (q (ReplayFast.packedGroup 6 0x7648f81bf024a00742eb812d8616003a00ec12515fe1864172830b0612184c0818163030e00ec6ab801d0cb100d62c280350b0d037e7488d2304d502be11680350b09021e02b8086815719546e8408789ae021c2f68c508137161401a857e80830ad42018c38806b07a401a809b03fe151c2a285430afa02ac5d48639046e010405780df032102be5268a4f040202ba06fc1c7040204b41058699058215840d6404181562ea411b80350c72151c04d899903fe15142a1857d0a3e14b40e38bb51cc60efc636821908de010409e80df0d4e1aa458887110326059c52c897d14b615842e982c50c1d04f65148a41115e25ec52181490586328206fc1ab035e158452d82bf131102ae2a3809b133207fc2a285430afa147c29681c701be2ed415b8c6d043202ac0cb81a7027a249c4968e971215069e45781c3147504f609e88d103862a520cbca3114e204f449440ab8d4e2c440c980ab0d4e2c440c98167116a070c52a4167850e27ba06fc5450afa080411d40ab934a293201ac01503d2071c2be81ff013600d42a085430a8e26642a28243032e080427885410a8630142a3809b133207fc2a2857d0a3e14b40e38219034e398c1df8c6d1766037c29e81671c7e09f415881930c861a645d486db0155069e04d85450afa08ea0cbc1c7145228fc5188a410c46179c51d419184820804457412d933208641118c69149a293c057c197116902ae11b81c7193e276411b8c05038e2ed415b8e63077e31b45d9800d000e010412e8b81015606ac47988fb057e25fc12582490fbd00d62a389990a8a150c28f852d14ee291452e802903261a6436d8035175208dc64f8a85176a07c201ac035015e2a74063813d125d026e04d857d0a8a39840f489ad111e070c4d3409b8afa026c730851f056e1514069c0d3113227340cb89da81a706440e1819b1391026e2be854501363984489887d0386246204dce610a8615f41278bff0af6012c04d81ff0a8e151428f81c7043e0efc6368169025a034c4e9889f038627ea096c9c11122070c4dd40d3834e094c06981b9043a04b210fc57d086e150c2a08bff0af6398412e8545043e08d405a87f90b3a2022129c63900022d2416085610ba6182a128c2c10001026e2be84370caa093a04ac09b012a1092127c57d1a3e10da125c44d0386222a124c64b10b1090e3308261175106762b085d3033908ee11d8a6d117a066c53042419462065c519423f89021af211dc897032e276211ac651180908c62f88459042b147c10a800d077d08ae4e181fd1135088e54088d3032e29ca07eccaf014d01b6135831506ee01b407e83f10c6a04ba07ec3b900de058c07e829283cb0794110c4ef0e02007c74c421f913a27440cb89de843b0ac419e421993321a9401488bc842f0bcc3eb42158a420e9420240cf8f7e167c06742098412225a106c899033222520f8ca9714ee070c46b41eb9136083444c41a983d6142c0f889ea82df05fc0d0816e8193032414881a8842713646ad421187fe3b3a106c1b71125064644a81911125082e53a8a83032e2352104c9eb0376272a103c311001d07ee221810483ef05b401d832a83eb1ab43864113822602a20eac4ef1641073628f8bb4818b020c007405d818e031402e86c2833b023c162874a82bb0d3c656400f833a0054007812102be05743618309039a2c940ab86611a4603c45c2825f088e02b47708d2f01d107361c7800e833b0054007812102ba0e3c0ee417989220f8c08141738cc2017c6708beb096e3a62090c00f002a3a74007838f1982005208dc455196d027e7468582801f003c0ae8b890f45010e0ba81731dc1003e08d8043002a057c007812303aa13645b1405589e20052007c01509e2046c68d8043013e2cac00a815d186210cc3f7800f09b2105c206805502423a04224826d098e0ccc68141218086005404f811b08661364288815d16561fbc02a840d082e346c1d28121098e07dc1998d0304d904861d28639098a048431d81791afa30ba0bcc26d06a6340a090c31504da3584090411b8236010c2c2411b813e010c061cb2b02d9027e021801509de05740af81cd018632dc04f803102f2346c6d28417186239fc02d85e109223a041368d03023609ac198819c813f010c2c2816d176a027c135416d82da27744fa8191139d07c64e581b713d107be47088e711d202f447141eb93fe275c0db8a0682f300c40a8416d82da06640db89c882db276c0ca89cc818712dc22a8cb51d31010e00a80430fde13ac03480c306be02d465440c389e2070465287db0fc2187426a84eb02da02d41fe8de50cf22ab437b86c9018605e2021c01502ba0bac0ee864700861f7a0eec4ef0a2614441f18dae83ab00c41d581d389ae333a0e6c4ef02463b4408141578972055a054c3c50151072e1e2839883870f543f141bb87ae1f8a0dbc3d30fc501de03b87e280e301c43f141a1893a1f8a0cfc3d10fc5066e1e787e283330f343f1419787961f8a0cac3c90fc506461e387e2829b0f643f1413d809604f2060c5450181027e27a809e8263048c70340df829a04c204bc43d012e2de408c80de80ab015474d418f83ba30b20c6c0b5016e1fd209bc4ef026d062e03388ea80eb01d43f1418998ca1f8a0aac51516cd043e0b1810e826704cc013414d829a05543264027804e0fe43f141878fc6) (ReplayFast.packedGroup 6 0x166c40d40178246088410e81b9001e11540ac8a571522166451e8a9b12c60b0422788168017005400181e10c8e008410e81b900162eb40d440158042016c03e800b8b0a05b2001c021001e05040018081005a002c00a895312a225545d681b712ad00562378015137602f44e040158b0a270a005c00f000600b40b28081003a00bc010846f028200543808489175a005c00c801f0052169c627869f0d2e27d4227800a80530a1405e81d7165a1a7c43389ad0572000200fc019139e27340a98251134d006649f893d036e24e200bc017128e25340db894a802f26544ce80bd13350056730800f010207da001c08907c60fb400189dd028211bc007802102b200541ee8125023208740448043002e298c4ac80a90e0e2c445968a1f00320744517801f1b9a35dc12684c30a3e063c074401988de298c05487050e8a0874014848b14d615640c285190a5a04d4297860d1946068c53382c116960d4c14c8233017228bc00c8257030500a657e8a2f0aba06142978b3314cd005e0a0846f001e00840ac8015024a02244ed8533017a02a4385872f18ce253c6e6885b0aaa257c0c285c903ae25745998948802b292c5288a53017a254a001c02101120fb41f180e5001e05040b28029190a052400a80031379005604483e3002a12440078165008603ec16d801703f5052609a8a650a762a3a09ac5330a6229a2001c46f135204d45328a8713062a3c02782bf089a02a4089870700062b8c0e541358aba07440c28981030e2e72014c08907da0f8c007846f028205240148a131442288c50c817b12f100a604483e3001e04d401489bc82ab0aac315402983ba00841f180e502820524014413581120f8c1f689dc80531244237863903ae14d409a818514c62a2c0aa8029072a17245468b91151105560d8898082930f8c248861901f5039610e8219049210f42f085e9052205240444021843a008412485e11861008601880210aa609bc0aa402182c2265c0108161001e26f2010c0c102c2277401080c1043a0584018800f08de050429a81d701ca368c698816507d202a4091870b003e1cbc0c9855d1b9503960eb816102b20a4c09183e91862007402c896d103226a2010c0c102c200c40a08a8701ca256c0ac82931302048c1f48c3100562b0402c88f7151a008451a40e582c200c400780e51b460fa453e4193946e253c5098b2d162602a20c2c193015105ee5ce81f501510586018805b07be0222002c0050d4e06ca006c009001a02220afca57036e29520adc195033206dc53041338ad2026a081c1ab02ea2b3201bc21d006d022e10e809b006a05ea036c43d052100de10c8160804709640f081ad035600dc045858f0136040c011806c820709640d681ab01160a8c124803702b6150409985b915b608bc12e80c71435022e12c8249006e056c0f0802702b2040c5c882491bde1faa010c021057e0e52042c15902be0874016840b030a022c7128104806f0abc2a48085006e078c12c81ab035a09241598a2b0b750ae616082fc8567106c01b42af810a00dc0f1841b0569021601b8259035606b41518084854b098c2dc42a38b1e3034041809a810b09640d682490b7a00dc0f18d310356021409182030102020c1108ccb0b4e027c411420383c2191c0d441e384b206ac124808503c2191c00780c5040606a201bc163023e078c1248259163638d412480371435078e0b58259035606b401385410b1e16040f1857e82b700ec58d406d82b6040c31c8259049207c432b831500da10740f1406d862a2c6c0f1402382b60874091830506220c3c12c84bb02be008c036429f83c20a1c1f084b4853b094c0f8831483a7087422b419594da29f40ca8a90825b0a5421e815903a50056096801481bf037c00a40ab8156005214dcee5002908861108014810f021c00a41e583ca00520d4c1a9002907760ee8014852b2d1c00a417982f2005208dc11b00290a4e74c801483a7074c00a4291980200520eac1d5002905ce0b98014851f338400a42138426005202ec05d002904c609880148123024400a428d97f200520abc15700290a2e750801483bf077c00a4137826e00520a8c151002904e609c801485130a9400a41038206005207bc0f7002905560aa80148247048c00a410d821a0052077c0ef00290a1e65b801481e303c400a405f80be0052141c34b002907060e0801485033bc400a427f9a46005213dced9002909e6592801484ef2ecc00a4275956e0052139c6c3002909be740801484db12f400a426599fa005212ccb6700290956676801484a7335c00a424f994a0052125cb63002909265b480148487180400a42418a2a005211ac427002908b635180148447198400a421f8842005210ec4ef0029086626b80148417194400a41ff89e600520f8c655002907a6218801483c3144c00a41bf8a2200520dcc50f002906be2848014835b136c00a41ab89b200520d3ce9f0029065e28f83ae83272bd46e541919c420b8a053c3f5014d061e59f8dca82cf163c606414982b23872042c54b010904f603a8ca8825b111474c40f58c8e36aa00ec0f5086e007207ac91f003a0494277850b01ea04b42eb8d31198e3a6401681e1098602fa07ac91f003a142c092816901ea0c142c28d57027a058c2778e99014e130c20e80be827b04940b18169060a355c71f8b1f0cad)))) (q (q (ReplayFast.packedGroup 6 0xec020c0a7091209fa01bc219051d00c60f081371912046a009c255002600c200fc10f018a0592009c0f9003e016410c821d050e0a0412c843d00da2d5415684150bf60e8c1ed8013034e05d401b80508063007c283803106e609c41828ac700862fa2018c21900aa06e400f850701f200c4563816500a601f4618804100f60ce2018c01f01f20164175821900aa06fc323824f0fbe0e143698ab302961fca00fc07700c601ac07c801f040e059401880571a52016c0d7840d08ae07cc6dd401f81f2058c03b807100c601ac1d38219049606bc00f807880f739a4135401f803e025a03cccaf005300a444d89f50336277203bc21900aa06fa038c06b01f201c4188858480e32b1c100803080d703e4148812300d6398403580f900da030a035c0f900da05ac0b183110b0a03f2031c43300b70864125405983d204c2013c43d0116009a027c34f0155012e17c87cc806305ac0188da2808f07fc1b84027804e07a40174041843203cc220403d887a086410e85e90bc20222015c25f0049008e2ff8b2f061e008a012c1290445005603a80770efd001e49d814f137d001644e800513be066c4fb4005800a04cc44e81bb14010016020802500562bfc02580071492011c02781c700e201e40e78c77007a0aa4737827512ce240c1dd8caf1dba2fdc35e8555131e24cc00a8a09058a035c0498004809f2bfc52481ab10e62a8454c840d009e282402c8caf0fde11d44c740598ac221cc237821d098e120c4c782c5011e1aa434387111742032c4b38b4d1549001e025804110e6398c58580071caa07542068248809700940998a7a808321cc4e881f9043a01040a88009000e0efc61b851f0752115c09c402b804a230c46e85450ad200ac6a183ac805715144398e631616001c1d781d5081a233a012c8730af200ac46188db119e009446f8b4d110601640d5840d009e2bfc50488b3009611bc10e8181098e01e42418239111101662a782a1075a002400381f9186e074a012c8cf10e600945048487009e15cc35e8041077e001c0a8404f8356103411f402591b6233c2bc88730ba600940d5840d15fe22cc025846f043a0604263807909060674444404b8fde32bc23a8888804b15e44398b15115607b42258aff00f2009444181f9043a0102015c02b13a1010611881c480570534549802b03f23b7420b8931019a2402015c14d152621cc10e8181144a07640158219087a131c2068215075a00240038c36805707b457f8a470056240410e846f10e606ac20684c70902120c504898b058a023c3548687174203344b289310076065c15b402f83d600bc0a681bb139900be4fa81c3139d00a6106814d033e276a011cac70bf900862b3827e803b00041d9821d03560704006843d0bd20a5400f827a80330fb402f400d977e003400083b302d9003600681fd0241003600c8ed50356087412c840d037e12a40188ac118ee030400e801f02ca00340098e2900f601646838639020a093c31d85a71b26209412d881d0fee01ac408400d80623b5410e81ab037e007400c8259081a00ac5608c7719a60304000800d0042066431c8dd68043007c0b281ab043a12a40df8085020a093c020899d140223a410d882d0ff203d441b401f843a0f742428102803b00c45608c770182007400083b300d212440ac811f056a008400f893f140611444fa401f833204ac3fe8e0d107d006676a800383560a3a000c21d000206ac0df81f1003100060008003010601fc1d683ab039a04b200ccd05000601ec0008d29010601fc10e801701823b5466983af0356147c12c8bb50056103425480191a5e27744f085c913bd006600980a3016609a200bc24904a610f4219840d050500565248933047a2a8a005c08302d9000600180150016020c0b6808300f62c7c1118083196a07f400f8019010601ec58f843300fe08740ac848f08aa33fc05f827d00f61114009811b03e6079c0fe8083038e01a40a08bb50aaa008c2fe8629012a028c1348001046e00a40e38dd7005e005c11581b7137500be4d889af0b9226ca014c91112122c1c48740238562380a00fc07f043a05941ee84830206007a010c8051c1a211200fc08308650066041821d087a0a440ac837e802f012c580400b8016000a00ac2010005002e041821d03720804101400388de05040078021002a000c091800b0af2005c00c801d011233a40db8221005e056c0af816512c2266424480288033003c4df821d037206b40f080e508de05044f480bd127605640bc896f02f626ac3f58def0b7a055400c4017802a000c01089ca801700840058017139d0066007816501f6018c60c4017802a000c091821d002e2eb400c848a802f2eb410e8015000606e40d6812300420394007848b091a292c50f8afd1dda05645178a69056a07240a2400b802a000c010800b002e0f944ec40198a8e2e9a00bc017010208740dc81ad0976039400780191b7a05941ee801f00461544626860519460ddc3374023813e1faa00fc10d018e099c11485ea8033006402f826a8033056400b81230032088404080e5001e11bc0a0801f020a03544b989af138627d402782bf0225007e10e81b9097616841538297041e2e6200bc0170033049430c8178802f008c1f7821d037206b4086828d024603940078221002e122454c8a570b3228f44c382bf102a) (q (ReplayFast.packedGroup 5 0x4026401b87c204ca009c0010edd003e05287de801b08740ef400b811a00f40064009847604cc104400383e23852000c05f0002003c111822d051e09540558b7517d639840d5834f086602b42dc808307d2099c61482370006169c0a1400383b6019c48188f911ea23c47428c9e80030004005838f00060782000c0090002002c0b48caf025e000e0018432801707c4004800b025e07a4053801b00260c3c6728c810b5a0ac200dc28b003625a4139811106d6099408a8019003a38546fc401d8012002c09781e9014e0ec4082852302d630cc63d401b82ae0024005812f03d2029c00e830900360574656816b02d216e405681a5066200ec08b810b013a031c130824d0082212c0c5401d8012002c053800104fe3604147811d0481002e0f8800b003a007c13f830f00022bb402a80ef1c7d0076000817d0445006604c824700b9002e0f8800108ba00240b5816901b60194037800b027e0dac1328ce5020a00e442582050f5d002e1b382e1065e32b2004c27f0032006c4b4800900be00d40f4801d004a098c2dc80ad018e002a00ec30902d20b740b5801b04c2097c07f802302ce036402080ad167207c4033826d028a241200cc0011b0203c41308ba68013017c2b389368003000400480210135002600080f7001208640098249087a0f841f38191034e176413b4009800200641878313001209141c7838d07120a2c14f8031005600cc07080ed04cd0026000801906260c3c004801d19620e3c019c09103c20a7c05683e7007d00760008019062600aa00cc00100420074000801902d205ac08c825502090076000801d0b02151c00c8169024a03ac07b809102ce008c0b580530066013c0208b39028a019c48240419326050a00ec09101ee0a941318091015a000400c809101ee357c1118d2f0017033c07140018082000409281728003010407b800b00020ecc10e8219002610f45f7829502b21752005c04100020ecc021800b00820144021800f000200746af846f0282015c05080ad0452097c6e385a7031a2464489891b0a66156c0c240578082010c007804f00820074237814102e62c640ac81ee80a300340204043803a3b541f4805e801f0c4c007404180860c3c189804115960c2407b838f050e094c25b81e500a222340a2405180860c4c187804115960e3c07b82530b7a05040f0889f140627ec4cf814d1a8e0f6c4f1404180860c24189830f01ee050405387010082058c14e8cbd00a226d444f89d3037a280a028c04306120c4c187829d01ee0514020816300860c2418980a70e020c3c446838f071232cc145811b01ba089a021c255006e05a40b580db020a) (ReplayFast.packedGroup 4 0x440f482430f9a04ec49d40118026005c68487ef06d6008a004c0550c0e0404016803b04860044004401982220d3400c8d62802f004c1448273000205c400b8003000204043e6813b03e2251200bc055003e090c0438075002e1fbc0d088988053001c3ef401b80521f7c3f980550f461efc05a801b0cc900a600387df04be031c2bd81f11245007e00f87e680470684030817f13b5001e0118bff016233e400f80070fce1f5c1ad83830dae19f406880690051001e02a8023008e042468487ef024e25a45ff80b102e21fcc00f87e70ede0324017806900e601d43d781e904861fac1e087cd0606001c56c8b431dbe37e40158739006100be02a84e901a219ac33c867d05f6012c37d86d70f5e1e243e183970c122aac0b782430fd5008e01187f2805301541bc81c1044a02bc014402380921e8a00fc01f0fe60b9c3e1401f880e1fcc2cd802304be1f7c02487a304ba007a011c5b9015a2c64475401b8b7e07c432f401181a6006c017400380aa051c139811102e207c432f8001069a008c00180ab0022099c5a780df0da900c611a8211043d009e0f88212802f01540438017004d00ae0f483a0804b07c418b402383e238ea010c1ad020d007e3ef87af068a0e443ae86b91a2a1dbc4b4821707021f5a00ec7f30fd61794073827d0b7a))) (q (ReplayFast.packedGroup 3 0xe14d800e8003093c3f7800f000e001477b87a30002001c323800304a600443b74005800a13b405a8001000e191c3e1876f123e1f5c1b18eb9036900160028001000e191c00c800d06ca02dc27688ad027a1e02002c1770002001c3238017046e02dc0638263003600640068585001600142e6801510fd006e00b80190b5e16a4012401981761f9a00bc263002e0064000876f00e6383200cc25f1021005e0038647123e1f5a007c24f001e001a008c01d0f99002602a865e800f001c3ef822d000e002400d4007849e001a004c0110012082c5ff802100890046014800980aa000413982890026007c00b80190012) (q (ReplayFast.packedGroup 1 0x9fc30487e7000213a4009811104e600dc0588109198a1be43338aab0fd5000e000800f002613ac0038647016a30d434986690006062466282790fcd) (ReplayFast.packedGroup 0 0x8003001e009c3d140018002000c3d14001800e191c00780090b7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19243 : (runProg 6 (evenMask 217) (s19243,get4 s19243 0) p19243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h14 h16 h40 h60 h72 h78 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4177 u14 14) u60 60) u78 78) u124 124)
  have u81 := (R (R (R (R Z4178 u14 14) u60 60) u78 78) u124 124)
  have u33 := (R (R (R (R Z4179 u14 14) u60 60) u78 78) u124 124)
  have u97 := (R (R (R (R Z4180 u14 14) u60 60) u78 78) u124 124)
  have u39 := (R (R (R (R (R Z5169 u14 14) u60 60) u78 78) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z5187 u14 14) u60 60) u78 78) u120 120) u124 124)
  have good : Claims4 f s19243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5255 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1034 88),(R (R Z7474 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z1906 109),(R Z2995 u124 124)⟩,⟨⟨Z182,(R (R Z6749 u16 16) u80 80),Z182,Z182⟩,⟨Z1316,(R Z7773 u40 40),Z1316,Z1316⟩,Z2229,Z3399⟩,⟨⟨(R Z508 u78 78),(R Z7017 u108 108),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1440,(R Z2458 u16 16),Z3716⟩,⟨⟨Z768,(R Z7363 u108 108),Z768,Z768⟩,(R Z1629 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),(R Z7532 u108 108),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1972,Z3158⟩,⟨⟨(R u8 Z263 8),(R (R Z6791 u16 16) u80 80),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1347,(R Z7818 u108 108),Z1347,Z1347⟩,Z2260,Z3495⟩,⟨⟨Z546,(R (R Z7080 u16 16) u80 80),Z546,Z546⟩,(R u29 Z1470 29),(R u113 Z2507 113),Z3762⟩,⟨⟨(R Z932 u81 81),(R (R Z7409 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1751,Z2754,(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5605 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1172 u24 24),(R Z7609 u40 40),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2116 109),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z347 u72 72),Z6842,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1369,(R u109 Z2321 109),Z3575⟩,⟨⟨Z565,(R (R Z7199 u16 16) u80 80),Z565,Z565⟩,(R u29 Z1501 29),(R u113 Z2549 113),Z3843⟩,⟨⟨(R Z985 u81 81),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1815 u97 97),(R u56 (R u39 Z2797 39) 56),(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6138 u40 40),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1232 88),(R Z7733 u40 40),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2182,Z3324⟩,⟨⟨(R u65 Z446 65),(R (R Z6902 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1408,(R u109 Z2363 109),Z3633⟩,⟨⟨(R Z612 u80 80),(R (R Z7265 u40 40) u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 Z1564 29),(R u49 Z2590 49),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z7457 u16 16) u80 80),Z1018,Z1018⟩,Z1850,(R Z2942 u125 125),(R (R Z5146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5310 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1943,Z2999⟩,⟨⟨(R Z190 u72 72),Z6774,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1325,(R Z7777 u108 108),Z1325,Z1325⟩,Z2235,Z3430⟩,⟨⟨Z512,(R (R Z7053 u16 16) u80 80),Z512,Z512⟩,Z1445,Z2469,Z3729⟩,⟨⟨(R Z774 u80 80),(R Z7375 u40 40),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u88 Z1637 88),Z2681,Z4992⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5440 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R Z7580 u40 40),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u39 Z1996 39),Z3195⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6800,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,Z1351,(R u45 Z2297 45),Z3503⟩,⟨⟨Z551,(R Z7129 u40 40),Z551,Z551⟩,(R u29 Z1476 29),(R u113 Z2515 113),Z3793⟩,⟨⟨Z941,(R (R Z7414 u16 16) u80 80),Z941,Z941⟩,(R Z1759 u97 97),Z2770,(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5735 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1178 88),Z7618,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R Z2133 u97 97),(R u56 Z3278 56)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6850,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,Z1383,Z2329,Z3591⟩,⟨⟨Z573,Z7206,Z573,Z573⟩,(R u29 Z1507 29),(R u113 Z2553 113),Z3855⟩,⟨⟨Z991,(R (R Z7444 u16 16) u80 80),Z991,Z991⟩,Z1821,(R u56 Z2841 56),(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z6306 u16 16) u80 80),Z141,Z141⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z7738,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,(R Z2186 u108 108),Z3335⟩,⟨⟨(R Z482 u14 14),(R (R Z6940 u16 16) u80 80),(R Z482 u14 14),(R Z482 u14 14)⟩,Z1412,(R u45 (R u39 Z2393 39) 45),Z3642⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z7294 u16 16) u80 80),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u93 Z1581 93),(R u113 Z2604 113),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R u88 Z1022 88),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1857,(R Z2970 u60 60),(R (R Z5163 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5337 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z7490,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1960,(R u127 Z3037 127)⟩,⟨⟨Z194,(R (R Z6782 u16 16) u80 80),Z194,Z194⟩,⟨Z1335,(R (R Z7797 u40 40) u108 108),Z1335,Z1335⟩,(R Z2239 u108 108),Z3463⟩,⟨⟨Z531,(R (R Z7071 u16 16) u80 80),Z531,Z531⟩,Z1453,(R (R Z2484 u80 80) u108 108),Z3735⟩,⟨⟨(R Z906 u17 17),(R (R Z7398 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1655 u80 80),(R u113 Z2714 113),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5479,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z7589 u40 40),Z1139,Z1139⟩,Z2067,(R Z3206 u125 125)⟩,⟨⟨Z300,Z6812,Z300,Z300⟩,Z1355,(R u45 Z2303 45),Z3531⟩,⟨⟨Z557,(R Z7153 u108 108),Z557,Z557⟩,(R u93 Z1486 93),(R u49 Z2524 49),Z3800⟩,⟨⟨(R Z960 u17 17),(R (R Z7418 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1763 u97 97),Z2780,(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5776 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1182 88),(R Z7698 u108 108),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2152,(R u127 Z3293 127)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z6859 u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,Z1394,(R u45 Z2334 45),Z3614⟩,⟨⟨Z580,Z7238,Z580,Z580⟩,(R u93 Z1530 93),(R u113 Z2557 113),Z3868⟩,⟨⟨Z998,(R (R Z7448 u16 16) u80 80),Z998,Z998⟩,Z1828,(R u56 (R (R Z2865 u24 24) u40 40) 56),(R (R Z5127 u14 14) u78 78)⟩⟩,⟨⟨⟨Z157,(R (R Z6326 u16 16) u80 80),Z157,Z157⟩,⟨(R u93 Z1281 93),(R Z7744 u40 40),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2197,Z3351⟩,⟨⟨Z489,Z6966,Z489,Z489⟩,Z1416,(R u127 (R u109 Z2411 109) 127),Z3672⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1591 93),(R u113 Z2614 113),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R u88 Z1026 88),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R Z1866 u108 108),Z2979,(R (R (R (R Z5184 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5360 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,Z7513,Z1102,Z1102⟩,Z1966,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R Z7803 u40 40),Z1342,Z1342⟩,Z2247,Z3488⟩,⟨⟨Z542,(R (R (R Z7075 u16 16) u80 80) u108 108),Z542,Z542⟩,(R Z1463 u124 124),(R u49 Z2492 49),Z3756⟩,⟨⟨Z924,(R (R (R Z7403 u16 16) u40 40) u80 80),Z924,Z924⟩,(R Z1736 u33 33),Z2744,(R (R Z5057 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5556 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1165,Z7601,Z1165,Z1165⟩,(R u45 Z2084 45),(R u127 Z3242 127)⟩,⟨⟨(R u39 Z316 39),Z6834,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1360,(R u109 Z2315 109),Z3543⟩,⟨⟨Z561,(R (R Z7192 u16 16) u80 80),Z561,Z561⟩,(R u93 Z1491 93),(R u49 Z2529 49),Z3827⟩,⟨⟨Z979,(R (R Z7422 u16 16) u80 80),Z979,Z979⟩,Z1800,(R Z2784 u120 120),(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5850 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R Z7709 u40 40),Z1193,Z1193⟩,Z2171,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z429,(R Z6863 u108 108),Z429,Z429⟩,Z1403,(R u109 Z2357 109),Z3618⟩,⟨⟨Z593,Z7248,Z593,Z593⟩,(R Z1552 u78 78),(R u49 Z2577 49),Z3877⟩,⟨⟨Z1005,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1005,Z1005⟩,Z1838,(R u113 Z2921 113),(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z6343 u16 16) u80 80),Z165,Z165⟩,⟨(R u93 Z1293 93),(R Z7748 u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3392⟩,⟨⟨Z501,Z7004,Z501,Z501⟩,Z1425,(R u127 (R u109 Z2424 109) 127),Z3683⟩,⟨⟨(R Z746 u16 16),Z7311,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u127 (R u93 Z1595 93) 127),Z2628,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨Z1030,(R (R (R Z7470 u16 16) u80 80) u108 108),Z1030,Z1030⟩,(R Z1870 u108 108),Z2991,(R (R Z5219 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5265 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1035,(R (R Z7476 u16 16) u80 80),Z1035,Z1035⟩,(R u109 Z1917 109),(R Z2996 u124 124)⟩,⟨⟨Z187,Z6759,Z187,Z187⟩,⟨Z1318,(R Z7774 u40 40),Z1318,Z1318⟩,Z2230,Z3410⟩,⟨⟨Z509,Z7022,Z509,Z509⟩,Z1441,(R (R Z2459 u16 16) u40 40),Z3719⟩,⟨⟨(R Z771 u80 80),Z7364,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1630 u16 16) u24 24),(R Z2677 u120 120),Z4973⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5400 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),Z7533,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1974,Z3169⟩,⟨⟨Z283,(R (R Z6792 u16 16) u80 80),Z283,Z283⟩,⟨Z1348,Z7833,Z1348,Z1348⟩,(R Z2265 u60 60),Z3496⟩,⟨⟨Z547,(R (R Z7081 u16 16) u80 80),Z547,Z547⟩,(R u29 Z1473 29),(R u113 Z2508 113),Z3763⟩,⟨⟨(R Z933 u81 81),(R (R Z7410 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1753,Z2759,(R (R (R (R Z5070 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5660 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u24 24),(R Z7610 u40 40),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 Z2121 109),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6843,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1370,(R u109 Z2322 109),Z3581⟩,⟨⟨Z567,(R (R Z7200 u16 16) u80 80),Z567,Z567⟩,(R u29 Z1502 29),(R u113 Z2550 113),Z3847⟩,⟨⟨(R Z986 u81 81),(R (R Z7438 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R Z1817 u97 97) u103 103),(R u127 Z2828 127),(R (R (R (R Z5112 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6234 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1238 88),(R Z7734 u108 108),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R Z2183 u108 108),Z3328⟩,⟨⟨Z455,(R (R Z6936 u16 16) u80 80),Z455,Z455⟩,Z1409,(R u45 Z2383 45),Z3637⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7266 u40 40),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u29 Z1565 29),(R u49 Z2591 49),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨Z1019,(R (R Z7458 u16 16) u80 80),Z1019,Z1019⟩,Z1851,Z2946,(R (R (R (R Z5154 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1948 u40 40),(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z191,Z6776,Z191,Z191⟩,⟨Z1327,(R Z7778 u108 108),Z1327,Z1327⟩,(R Z2236 u108 108),Z3434⟩,⟨⟨Z518,(R Z7060 u40 40),Z518,Z518⟩,Z1447,Z2475,Z3730⟩,⟨⟨Z776,(R Z7378 u108 108),Z776,Z776⟩,(R u88 Z1641 88),(R u49 Z2682 49),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5451 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),Z7582,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R (R u39 Z1999 39) u40 40),Z3197⟩,⟨⟨(R Z296 u72 72),Z6801,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1352,(R u45 Z2298 45),Z3505⟩,⟨⟨Z554,(R (R Z7145 u40 40) u108 108),Z554,Z554⟩,(R u29 Z1483 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3794⟩,⟨⟨(R Z957 u17 17),(R (R (R Z7415 u16 16) u40 40) u80 80),(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z1760 u97 97),Z2777,(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5740 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1179 88),Z7688,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2136,(R u56 Z3279 56)⟩,⟨⟨(R Z352 u103 103),(R (R Z6856 u40 40) u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1388,(R u45 Z2330 45),Z3595⟩,⟨⟨Z574,(R Z7208 u108 108),Z574,Z574⟩,(R u29 Z1509 29),(R u113 Z2554 113),Z3857⟩,⟨⟨Z992,(R (R (R Z7445 u16 16) u40 40) u80 80),Z992,Z992⟩,Z1822,(R u56 Z2845 56),(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z6310 u16 16) u80 80),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z7739,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,Z2187,Z3337⟩,⟨⟨Z483,(R (R Z6941 u16 16) u80 80),Z483,Z483⟩,Z1413,(R u45 Z2395 45),Z3644⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z7296 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u93 Z1582 93),(R u113 Z2605 113),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z1023,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1023,Z1023⟩,Z1860,Z2971,(R (R (R (R Z5175 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5349 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1088 93),Z7492,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1961,(R u127 Z3038 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z6783 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R (R Z7798 u40 40) u108 108),Z1336,Z1336⟩,(R Z2240 u108 108),Z3464⟩,⟨⟨Z536,(R (R Z7072 u16 16) u80 80),Z536,Z536⟩,Z1456,(R (R Z2486 u80 80) u108 108),Z3737⟩,⟨⟨(R Z907 u17 17),(R (R Z7400 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1729,(R u113 Z2720 113),(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5491 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z7597 u40 40),Z1140,Z1140⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z3207 u125 125)⟩,⟨⟨(R u8 Z308 8),Z6813,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1356,(R u45 Z2312 45),Z3534⟩,⟨⟨Z558,Z7158,Z558,Z558⟩,(R u93 Z1487 93),(R u49 Z2525 49),Z3813⟩,⟨⟨(R Z962 u17 17),(R (R Z7419 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1765,(R Z2781 u120 120),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5786 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1184 88),Z7699,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2156,(R u127 Z3294 127)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z6860 u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,Z1396,(R u45 Z2335 45),Z3615⟩,⟨⟨Z581,Z7239,Z581,Z581⟩,(R u93 Z1531 93),(R u113 Z2558 113),Z3874⟩,⟨⟨Z999,(R (R Z7450 u16 16) u80 80),Z999,Z999⟩,Z1832,(R u49 Z2895 49),(R (R Z5129 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6330 u16 16) u80 80),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1286 93),(R Z7745 u40 40),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2198,Z3352⟩,⟨⟨Z495,(R Z6984 u40 40),Z495,Z495⟩,Z1418,(R u109 Z2412 109),Z3675⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2615 113),Z4923⟩,⟨⟨(R u88 Z1027 88),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1867,Z2982,(R (R (R (R Z5190 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5361,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,Z7516,Z1114,Z1114⟩,Z1967,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z6787 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z7806 u40 40),Z1343,Z1343⟩,Z2249,Z3489⟩,⟨⟨Z543,(R (R Z7076 u16 16) u80 80),Z543,Z543⟩,(R Z1464 u124 124),(R u49 Z2496 49),Z3758⟩,⟨⟨Z926,(R (R (R Z7404 u16 16) u80 80) u108 108),Z926,Z926⟩,(R Z1737 u33 33),(R u56 Z2748 56),(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5569 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1166,(R (R Z7605 u40 40) u108 108),Z1166,Z1166⟩,(R u45 Z2090 45),(R u127 Z3244 127)⟩,⟨⟨(R u39 Z320 39),Z6839,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1362,(R u109 Z2317 109),Z3564⟩,⟨⟨Z562,(R (R (R Z7194 u16 16) u40 40) u80 80),Z562,Z562⟩,(R u93 Z1493 93),(R u49 Z2530 49),Z3829⟩,⟨⟨Z980,(R (R Z7434 u16 16) u80 80),Z980,Z980⟩,(R (R Z1812 u97 97) u103 103),Z2785,(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5866 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R Z7710 u40 40),Z1200,Z1200⟩,Z2179,Z3318⟩,⟨⟨(R u65 Z434 65),(R Z6864 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,(R u109 Z2358 109),Z3619⟩,⟨⟨Z594,(R Z7258 u108 108),Z594,Z594⟩,(R u29 Z1554 29),(R u49 Z2578 49),Z3878⟩,⟨⟨Z1009,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1009,Z1009⟩,Z1845,(R u113 Z2928 113),(R (R Z5139 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z6346 u16 16) u80 80),Z175,Z175⟩,⟨(R Z1304 u81 81),Z7754,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2212,Z3393⟩,⟨⟨Z505,(R (R Z7009 u40 40) u108 108),Z505,Z505⟩,Z1430,Z2435,Z3684⟩,⟨⟨(R Z747 u16 16),(R Z7324 u40 40),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1606,(R Z2652 u60 60),Z4940⟩,⟨⟨Z1031,(R (R (R Z7471 u16 16) u80 80) u108 108),Z1031,Z1031⟩,Z1871,Z2992,(R (R Z5232 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5295 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1039,(R (R Z7477 u16 16) u80 80),Z1039,Z1039⟩,(R (R Z1920 u97 97) u103 103),Z2997⟩,⟨⟨(R Z188 u72 72),(R (R Z6764 u16 16) u80 80),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1321,(R Z7775 u40 40),Z1321,Z1321⟩,Z2231,Z3417⟩,⟨⟨(R Z510 u78 78),Z7028,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1442,(R (R Z2460 u16 16) u40 40),Z3725⟩,⟨⟨(R Z772 u80 80),(R (R Z7370 u40 40) u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R Z1631 u16 16) u24 24),(R (R Z2679 u120 120) u124 124),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5415 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R Z7547 u108 108),Z1128,Z1128⟩,Z1975,Z3181⟩,⟨⟨Z292,Z6793,Z292,Z292⟩,⟨Z1349,Z7834,Z1349,Z1349⟩,(R Z2266 u60 60),Z3498⟩,⟨⟨Z548,Z7094,Z548,Z548⟩,(R u29 Z1474 29),(R u113 Z2511 113),Z3764⟩,⟨⟨(R Z934 u81 81),(R (R Z7412 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1755,Z2768,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5690 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1175 88),(R Z7611 u40 40),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u109 Z2122 109),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6848 u40 40),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1380,(R u109 Z2324 109),Z3582⟩,⟨⟨Z568,(R (R Z7201 u16 16) u80 80),Z568,Z568⟩,(R u29 Z1504 29),(R u113 Z2551 113),Z3850⟩,⟨⟨(R Z988 u81 81),(R (R Z7442 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1818,(R u127 Z2831 127),(R (R Z5113 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6294 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 Z1249 88) u120 120),Z7735,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R Z2184 u108 108),Z3331⟩,⟨⟨Z459,(R (R (R Z6938 u16 16) u40 40) u80 80),Z459,Z459⟩,Z1410,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z7273 u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u29 Z1567 29),(R u113 Z2602 113),(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R u88 Z1020 88),(R (R Z7459 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1854,Z2965,(R (R Z5158 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5324 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1951,(R Z3023 u60 60)⟩,⟨⟨(R Z192 u72 72),(R (R Z6779 u16 16) u80 80),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1329,(R Z7779 u108 108),Z1329,Z1329⟩,(R Z2237 u108 108),Z3460⟩,⟨⟨Z519,(R (R Z7068 u16 16) u80 80),Z519,Z519⟩,Z1450,(R Z2482 u108 108),Z3732⟩,⟨⟨Z894,(R Z7382 u108 108),Z894,Z894⟩,(R u88 Z1643 88),(R u113 Z2708 113),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5461 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),Z7583,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R (R u39 Z2001 39) u40 40),Z3199⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6807,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1353,(R u45 Z2299 45),Z3506⟩,⟨⟨Z555,(R Z7148 u40 40),Z555,Z555⟩,(R u93 Z1484 93),Z2522,Z3797⟩,⟨⟨(R Z958 u17 17),(R (R (R Z7416 u16 16) u80 80) u108 108),(R Z958 u17 17),(R Z958 u17 17)⟩,(R Z1761 u97 97),Z2778,(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5744 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1180 88),(R Z7689 u40 40),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2150,Z3280⟩,⟨⟨(R u8 Z354 8),(R Z6857 u40 40),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1389,(R u45 Z2331 45),Z3596⟩,⟨⟨Z575,Z7209,Z575,Z575⟩,(R u93 Z1527 93),(R u113 Z2555 113),Z3861⟩,⟨⟨Z993,(R (R (R Z7446 u16 16) u80 80) u108 108),Z993,Z993⟩,Z1826,(R u56 Z2851 56),(R (R (R (R Z5124 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z7741 u40 40) u108 108),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,(R Z2188 u108 108),Z3339⟩,⟨⟨(R Z485 u14 14),(R (R Z6944 u16 16) u80 80),(R Z485 u14 14),(R Z485 u14 14)⟩,Z1414,(R u45 (R u39 Z2397 39) 45),Z3649⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7298 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u127 (R u93 Z1583 93) 127),(R u113 Z2612 113),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z1024,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1024,Z1024⟩,Z1863,(R Z2972 u60 60),(R (R Z5176 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5354,Z35,Z35⟩,⟨(R Z1091 u81 81),Z7495,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1962,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z6784 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,(R (R Z7799 u40 40) u108 108),Z1337,Z1337⟩,Z2243,Z3465⟩,⟨⟨Z539,(R (R Z7073 u16 16) u80 80),Z539,Z539⟩,(R Z1461 u124 124),(R (R Z2487 u80 80) u108 108),Z3739⟩,⟨⟨(R Z908 u17 17),(R (R Z7401 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1733 u33 33),(R Z2731 u125 125),(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5492,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z7598 u108 108),Z1146,Z1146⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z3208 u125 125)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z6831 u40 40),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,Z1357,(R u109 Z2313 109),Z3536⟩,⟨⟨Z559,(R (R Z7173 u16 16) u80 80),Z559,Z559⟩,(R u93 Z1489 93),(R u49 Z2526 49),Z3823⟩,⟨⟨Z967,(R (R Z7420 u16 16) u80 80),Z967,Z967⟩,(R u39 Z1770 39),(R Z2782 u120 120),(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5814 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R (R Z7705 u40 40) u108 108),Z1190,Z1190⟩,Z2159,(R u127 Z3300 127)⟩,⟨⟨Z406,(R Z6861 u40 40),Z406,Z406⟩,Z1400,(R u45 Z2337 45),Z3616⟩,⟨⟨Z585,(R Z7241 u108 108),Z585,Z585⟩,(R u93 Z1533 93),Z2575,Z3875⟩,⟨⟨Z1003,(R (R Z7451 u16 16) u80 80),Z1003,Z1003⟩,Z1833,(R u49 Z2902 49),(R (R Z5131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z6341 u16 16) u80 80),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1287 93),(R Z7746 u40 40),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2199,Z3357⟩,⟨⟨Z499,Z6996,Z499,Z499⟩,Z1419,(R u127 (R u109 Z2420 109) 127),Z3679⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1593 93),(R u113 Z2616 113),Z4926⟩,⟨⟨(R u88 Z1028 88),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R Z1868 u108 108),Z2989,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5370 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z7517,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1969,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z244,(R (R Z6788 u16 16) u80 80),Z244,Z244⟩,⟨Z1344,(R Z7814 u40 40),Z1344,Z1344⟩,Z2251,Z3491⟩,⟨⟨Z544,(R (R Z7077 u16 16) u80 80),Z544,Z544⟩,(R Z1465 u124 124),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3759⟩,⟨⟨(R Z930 u81 81),(R (R Z7405 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1749,(R u56 Z2749 56),(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5584 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R Z7606 u40 40),Z1167,Z1167⟩,(R u109 Z2110 109),(R u127 Z3245 127)⟩,⟨⟨Z340,(R Z6840 u40 40),Z340,Z340⟩,Z1365,(R u109 Z2318 109),Z3566⟩,⟨⟨Z563,(R (R (R Z7195 u16 16) u80 80) u108 108),Z563,Z563⟩,(R u93 Z1494 93),(R u49 Z2531 49),Z3830⟩,⟨⟨(R Z983 u81 81),(R (R Z7435 u16 16) u80 80),(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R Z1813 u97 97) u103 103),(R Z2786 u120 120),(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5974,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1228 88),(R Z7711 u40 40),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2180,Z3319⟩,⟨⟨(R u65 Z440 65),Z6869,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1406,(R u109 Z2360 109),Z3620⟩,⟨⟨Z599,Z7260,Z599,Z599⟩,(R u29 Z1555 29),(R u49 Z2579 49),Z3879⟩,⟨⟨(R u88 Z1016 88),(R (R Z7455 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1847,(R u113 Z2933 113),(R (R Z5141 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z6733 u16 16) u80 80),Z176,Z176⟩,⟨Z1307,(R (R Z7769 u40 40) u108 108),Z1307,Z1307⟩,Z2213,Z3395⟩,⟨⟨(R Z506 u78 78),(R Z7011 u40 40),(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1437 u60 60),(R Z2456 u40 40),Z3688⟩,⟨⟨(R Z748 u16 16),(R Z7345 u40 40),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1627 u16 16) u24 24),Z2670,Z4942⟩,⟨⟨(R u88 Z1032 88),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u45 (R u39 Z1873 39) 45),(R Z2993 u124 124),(R (R Z5244 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5300 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z7478 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1924,(R Z2998 u124 124)⟩,⟨⟨(R Z189 u72 72),(R Z6771 u40 40),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1322,(R Z7776 u108 108),Z1322,Z1322⟩,Z2232,Z3427⟩,⟨⟨(R Z511 u78 78),(R (R Z7038 u16 16) u80 80),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1444,(R (R Z2461 u16 16) u40 40),Z3726⟩,⟨⟨(R Z773 u80 80),(R Z7371 u40 40),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1632 u16 16) u24 24),(R (R Z2680 u120 120) u124 124),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5428 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1132 88),Z7552,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z1976,Z3182⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6795,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1350,(R Z2267 u60 60),Z3500⟩,⟨⟨Z550,(R Z7120 u40 40),Z550,Z550⟩,(R u29 Z1475 29),(R u113 Z2512 113),Z3765⟩,⟨⟨Z936,(R (R Z7413 u16 16) u80 80),Z936,Z936⟩,Z1756,Z2769,(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5705 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1177 88),(R Z7613 u108 108),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u109 Z2128 109),Z3264⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z6849 u108 108),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,Z1382,(R (R u109 Z2328 109) u125 125),Z3585⟩,⟨⟨Z569,Z7205,Z569,Z569⟩,(R u29 Z1505 29),(R u113 Z2552 113),Z3854⟩,⟨⟨Z989,(R (R Z7443 u16 16) u80 80),Z989,Z989⟩,Z1820,(R (R Z2836 u103 103) u120 120),(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6298 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z7736,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,(R Z2185 u108 108),Z3333⟩,⟨⟨Z475,(R (R (R Z6939 u16 16) u80 80) u108 108),Z475,Z475⟩,Z1411,(R u45 Z2386 45),Z3641⟩,⟨⟨(R Z615 u108 108),Z7278,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u93 Z1580 93),(R u113 Z2603 113),(R (R Z4907 u14 14) u78 78)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7460 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1856,(R Z2969 u60 60),(R (R (R (R Z5162 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z7488 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1956,(R Z3025 u63 63)⟩,⟨⟨(R Z193 u72 72),(R (R Z6780 u16 16) u80 80),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1330,Z7784,Z1330,Z1330⟩,(R Z2238 u108 108),Z3462⟩,⟨⟨Z522,(R (R Z7069 u16 16) u80 80),Z522,Z522⟩,Z1451,(R (R Z2483 u80 80) u108 108),Z3733⟩,⟨⟨(R Z905 u17 17),Z7383,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u88 Z1650 88),(R u113 Z2713 113),Z5010⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5478 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1137 88),Z7588,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R (R u39 Z2002 39) u40 40),(R Z3205 u125 125)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z6810 u40 40),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1354,(R u45 Z2302 45),Z3528⟩,⟨⟨Z556,(R Z7151 u40 40),Z556,Z556⟩,(R u93 Z1485 93),(R u49 Z2523 49),Z3799⟩,⟨⟨(R Z959 u17 17),(R (R Z7417 u16 16) u80 80),(R Z959 u17 17),(R Z959 u17 17)⟩,(R Z1762 u97 97),Z2779,(R (R (R (R Z5085 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5750 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1181 88),(R Z7697 u40 40),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2151,(R u56 Z3284 56)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z6858 u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,Z1391,(R u45 Z2332 45),Z3613⟩,⟨⟨Z579,Z7218,Z579,Z579⟩,(R u93 Z1528 93),(R u113 Z2556 113),Z3866⟩,⟨⟨Z997,(R (R Z7447 u16 16) u80 80),Z997,Z997⟩,Z1827,(R u56 (R (R Z2864 u24 24) u40 40) 56),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u29 Z1255 29),(R Z7742 u40 40),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,Z3341⟩,⟨⟨Z488,(R (R Z6945 u16 16) u80 80),Z488,Z488⟩,Z1415,(R u109 Z2409 109),Z3651⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1590 93),(R u113 Z2613 113),(R (R (R (R Z4918 u14 14) u60 60) u78 78) u124 124)⟩,⟨⟨Z1025,(R (R (R Z7465 u16 16) u40 40) u80 80),Z1025,Z1025⟩,(R Z1865 u108 108),Z2978,(R (R (R (R Z5180 u14 14) u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5356,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z7496,Z1095,Z1095⟩,Z1963,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z7802 u40 40) u108 108),Z1341,Z1341⟩,Z2246,Z3467⟩,⟨⟨Z541,(R (R (R Z7074 u16 16) u40 40) u80 80),Z541,Z541⟩,(R Z1462 u124 124),(R u49 Z2490 49),Z3741⟩,⟨⟨Z920,(R (R Z7402 u16 16) u80 80),Z920,Z920⟩,(R Z1735 u33 33),Z2734,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5506 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z7599,Z1148,Z1148⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z3209 u125 125)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6833,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,Z1359,(R u109 Z2314 109),Z3542⟩,⟨⟨Z560,(R (R Z7191 u16 16) u80 80),Z560,Z560⟩,(R u93 Z1490 93),(R u49 Z2528 49),Z3826⟩,⟨⟨Z971,(R (R Z7421 u16 16) u80 80),Z971,Z971⟩,(R Z1789 u33 33),(R Z2783 u120 120),(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5840 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,(R Z7706 u40 40),Z1191,Z1191⟩,Z2170,Z3306⟩,⟨⟨(R u1 Z408 1),(R Z6862 u40 40),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1402,(R u109 Z2356 109),Z3617⟩,⟨⟨(R Z588 u16 16),Z7242,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1535 93),(R u49 Z2576 49),Z3876⟩,⟨⟨Z1004,(R (R Z7452 u16 16) u80 80),Z1004,Z1004⟩,Z1834,Z2916,(R (R (R (R Z5135 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z6342 u16 16) u80 80),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1292 93),(R Z7747 u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2204,Z3359⟩,⟨⟨Z500,(R Z7002 u108 108),Z500,Z500⟩,Z1424,(R u109 Z2421 109),Z3680⟩,⟨⟨Z724,(R (R Z7306 u16 16) u80 80),Z724,Z724⟩,(R u127 (R u93 Z1594 93) 127),(R u113 Z2617 113),Z4931⟩,⟨⟨Z1029,(R (R (R Z7469 u16 16) u80 80) u108 108),Z1029,Z1029⟩,(R Z1869 u108 108),Z2990,(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5379 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1122 88),Z7522,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1971,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z247,(R (R Z6790 u16 16) u80 80),Z247,Z247⟩,⟨Z1345,(R Z7816 u40 40),Z1345,Z1345⟩,Z2255,Z3493⟩,⟨⟨Z545,(R (R Z7078 u16 16) u80 80),Z545,Z545⟩,(R u29 Z1468 29),(R u113 Z2506 113),Z3761⟩,⟨⟨(R Z931 u81 81),(R (R Z7408 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1750,(R u56 Z2750 56),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5595 u60 60) u124 124),Z87,Z87⟩,⟨(R Z1171 u24 24),(R Z7607 u40 40),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2115 109),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z343,(R Z6841 u108 108),Z343,Z343⟩,Z1368,(R u109 Z2319 109),Z3574⟩,⟨⟨Z564,(R (R Z7196 u16 16) u80 80),Z564,Z564⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2532 49),Z3841⟩,⟨⟨(R Z984 u81 81),(R (R (R Z7436 u16 16) u40 40) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z1814 u97 97) u103 103),Z2787,(R (R (R (R Z5099 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6110 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1229 88),Z7718,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2181,Z3320⟩,⟨⟨(R u65 Z441 65),Z6875,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1407,(R u109 Z2361 109),Z3632⟩,⟨⟨Z605,Z7261,Z605,Z605⟩,(R u29 Z1556 29),(R u49 Z2588 49),Z3881⟩,⟨⟨Z1017,(R (R Z7456 u16 16) u80 80),Z1017,Z1017⟩,Z1848,(R u113 Z2934 113),(R (R (R (R Z5145 u14 14) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z181,Z6742,Z181,Z181⟩,⟨Z1309,(R Z7770 u40 40),Z1309,Z1309⟩,Z2214,Z3397⟩,⟨⟨(R Z507 u78 78),(R Z7015 u40 40),(R Z507 u78 78),(R Z507 u78 78)⟩,(R Z1438 u60 60),(R (R Z2457 u16 16) u40 40),Z3710⟩,⟨⟨Z767,(R Z7354 u40 40),Z767,Z767⟩,(R Z1628 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R u88 Z1033 88),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u109 Z1905 109),(R Z2994 u124 124),Z5245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19243 ok19243)
