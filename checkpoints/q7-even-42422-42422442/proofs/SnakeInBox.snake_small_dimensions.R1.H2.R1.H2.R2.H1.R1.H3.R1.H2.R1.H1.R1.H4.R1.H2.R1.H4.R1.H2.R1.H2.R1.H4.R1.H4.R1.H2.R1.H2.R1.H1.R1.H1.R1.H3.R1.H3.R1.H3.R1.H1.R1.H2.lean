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
private def s30021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 7084324427007554584600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 1585337444088922204) (lf 134152767569976) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 2751537159) (lf 3424599) (lf 2751537159) (lf 2751537159)) (node (lf 11068316684945203691532) (lf 9297915704756752678942) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8486466154191170060422) (lf 8265096220299510841420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 936857586492817464) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 864777994370547742) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 98967321215016) (lf 64325255864341) (lf 64325255864341)) (node (lf 43435743043599) (lf 134149546344456) (lf 43435743043599) (lf 43435743043599)) (lf 16040911023)) (node (node (lf 48929945346069) (lf 112155421147203) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558569) (lf 7896017207143898185774) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 114358739468302) (lf 48934106603593) (lf 48934106603593)) (lf 17249001711))) (node (node (node (lf 1204363) (lf 3506479) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 7527082313574408159256) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806492703664705601592) (lf 12214452278) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 130855172161606) (lf 942147) (lf 942147))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709974640019669132) (lf 8264952079822667284510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 123152819290190) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1044949475913433156) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268876947) (lf 810742495423397932) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025317) (lf 117659019165736) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151123) (lf 8560117987306438590472) (lf 5839151123) (lf 5839151123)) (lf 16577880243)) (node (node (lf 828746454143238280) (lf 138546787237955) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 9298077843139431333934) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 134150351650836) (lf 778323) (lf 778323)) (lf 17249050849))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 8265006119719660945432) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 17180917848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3408241) (lf 11610988683) (lf 11610988683)) (node (lf 12819226767) (lf 8265042151815214858270) (lf 12819226767) (lf 12819226767)) (node (lf 7181295691) (lf 15033303136) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 129756331606104) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 7822239236948668891180) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1098992667415445512) (lf 134704470319301) (lf 134704470319301)) (lf 1135041812513980596)) (node (node (lf 34636696838159) (lf 15033172035) (lf 34636696838159) (lf 34636696838159)) (node (lf 516123) (lf 100067638165556) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 828744800714293270) (lf 8389402717) (lf 8389402717)) (lf 3514795))) (node (node (node (lf 2617434119) (lf 3375437) (lf 2617434119) (lf 2617434119)) (node (lf 12416524425) (lf 8265096191712208519192) (lf 12416524425) (lf 12416524425)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 9002839860469435924516) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863536651) (lf 3473789) (lf 43433863536651) (lf 43433863536651)) (node (lf 12886311080) (lf 9298113863140357341214) (lf 12886311080) (lf 12886311080)) (node (lf 130305886871749) (lf 1099008059235991579) (lf 130305886871749) (lf 130305886871749)) (lf 130307900154029)) (node (node (lf 100615985488019) (lf 918839882200670272) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 9298077842039919706156) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 90169483231246) (lf 65426780905495) (lf 65426780905495)) (lf 1007731)) (node (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 6510338127) (lf 107763280150566) (lf 6510338127) (lf 6510338127)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 774702706307989528) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 864791191529979958) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 13960249412) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 4899151881) (lf 3277145) (lf 4899151881) (lf 4899151881)) (node (lf 11068532865973856010252) (lf 94568603549726) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259987013) (lf 117661435084876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 114361558040632) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 107212987547678) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9297978760649094119464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879339945998) (lf 6789140484234552836104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 70926084186217)) (node (node (lf 31337759285257) (lf 112157702848579) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 8264961095818015064110) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 9003074035555431710734) (lf 48934106505241) (lf 48934106505241)) (lf 16577847519))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 98966247473176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 963870383332311094) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1704024) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585063) (lf 7527091324072197799966) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035269) (lf 138546787516494) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 1107999870696734788) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408787) (lf 1008913530458210348) (lf 14295408787) (lf 14295408787)) (node (lf 134702859460757) (lf 138549740404776) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 936856483759947784) (lf 16309215443) (lf 16309215443)) (lf 64329148440629)) (node (node (lf 101165338640520) (lf 14228414548) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845495992488) (lf 11677581358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 91269531746326) (lf 680011) (lf 680011)) (lf 141304157438144))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 7822320290746845429784) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042086981) (lf 1008911876090347584) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 134156257230956) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472325) (lf 3195253) (lf 13758472325) (lf 13758472325)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 675618017685717006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1153051260938616940) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 918833285130903604) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 864785691690139692) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206549) (lf 101164465455116) (lf 134705007206549) (lf 134705007206549)) (lf 1135041811574325428)) (node (node (lf 10551960982613777399822) (lf 1335408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1153003976569585686) (lf 15101305045) (lf 15101305045)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 138551351017536) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 8560118003799113007142) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 878288798956634136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 6124994647185017716744) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965)) (node (node (lf 118208171532423) (lf 1008911876090257472) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322663) (lf 11543363628) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 108861181181966) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658419772)) (node (node (lf 55528894341157) (lf 711652311524687896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581245) (lf 98963563331636) (lf 1581245) (lf 1581245)) (node (lf 6375989279) (lf 127554489745446) (lf 6375989279) (lf 6375989279)) (lf 3522841)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 7084333434206809341976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 918834384776822838) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 130855037943876) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111943) (lf 3473755) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 7822203200455068467230) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 13691125836) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1044936275599753272) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 1008893184392585246) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 109962437656616) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027423944) (lf 7305658325498614562824) (lf 14027423944) (lf 14027423944)) (lf 1657395039200706664)) (node (node (lf 10330428896601853558792) (lf 117653516173379) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710617518104) (lf 7896071250339426730030) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287234073) (lf 90169885884436) (lf 53332287234073) (lf 53332287234073)) (lf 140753998954686))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 7527091320773662916632) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559289) (lf 9298167919530025418806) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 16376266868) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 819742001116659742) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 123159530176596) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 1044949476047650886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295441557) (lf 1135001672419401772) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 936857583271591944) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576213)) (node (node (lf 12684796045) (lf 1135023667417153620) (lf 12684796045) (lf 12684796045)) (node (lf 864792845361676440) (lf 117659421818926) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 127553416003606) (lf 1810635) (lf 1810635)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 918817894384107544) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 7896161332227578953792) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 135255903092846) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080497675) (lf 3277175) (lf 2080497675) (lf 2080497675)) (node (lf 11745468585) (lf 963857187447881758) (lf 11745468585) (lf 11745468585)) (node (lf 12249052438445024641036) (lf 13153894427) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727060930637)) (node (node (lf 100615582834835) (lf 12080930868) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 864785693971841068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 936849886958518284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13798700558169410289718)) (node (node (lf 104464276177038) (lf 16912449603) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564843) (lf 8265042163909842763828) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 13959987236) (lf 14832804045) (lf 14832804045)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 9298167903037351002136) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1044949473900167206) (lf 7986815079) (lf 7986815079))) (node (node (lf 95668115988614) (lf 10939990040) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308953267) (lf 6715389554328785485864) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (lf 1135037413930401964)) (node (node (lf 7895918115861830975622) (lf 12885450816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 129751902421006) (lf 135804653068487) (lf 135804653068487)) (lf 141304224719085)) (node (node (lf 88255274414894044026257412) (lf 6715371531134182948888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 954862084565925940) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 140748629475366) (lf 1827031) (lf 1827031)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 95667712540696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564831) (lf 9298077847537477845046) (lf 1564831) (lf 1564831)) (node (lf 827459) (lf 13960265798) (lf 827459) (lf 827459))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 95668115193886) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745161) (lf 1135023662652096590) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 891820484265033796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10182836929063844724740) (lf 13087522846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 11274928168) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 7231952413996934955016) (lf 5839167571) (lf 5839167571)) (lf 16577896691)) (node (node (lf 84122774184073) (lf 123158389325902) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 109962840309806) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 13959856148) (lf 761939) (lf 761939)) (lf 70926889525345))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9297978751853001097240) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 15838576728) (lf 1925315) (lf 1925315))) (node (node (lf 3020005387) (lf 3244399) (lf 3020005387) (lf 3020005387)) (node (lf 16040452267) (lf 8265006123018195828766) (lf 16040452267) (lf 16040452267)) (node (lf 1044949476249747592) (lf 1008923971792142422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1153035867104739398) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408773) (lf 954858784151855150) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 810742498443296812) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 114358336815112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664461493)) (node (node (lf 14765490324) (lf 123156241973344) (lf 14765490324) (lf 14765490324)) (node (lf 499739) (lf 138550143057966) (lf 499739) (lf 499739)) (node (lf 122060556353738) (lf 7305658333195195957270) (lf 122060556353738) (lf 122060556353738)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 11342749833) (lf 83570400542744) (lf 11342749833) (lf 11342749833)) (node (lf 117111747289221) (lf 8265105220901695832128) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 6789149506826970382372) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239495) (lf 3375485) (lf 3154239495) (lf 3154239495)) (node (lf 105564794618024) (lf 1134993975838097438) (lf 105564794618024) (lf 105564794618024)) (node (lf 12249124504285601103884) (lf 16509788278) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 68726792233005)) (node (node (lf 118208171548823) (lf 1008913531129298998) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 109962706092076) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 936830095883141134) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 999903581552427150) (lf 6420178589958019465240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575925) (lf 7822338320538517733428) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 134151425392676) (lf 1810637) (lf 1810637)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 954875276826361932) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 7305793459875714990136) (lf 7449927751) (lf 7449927751))) (node (node (lf 149534520999944) (lf 774706001822973982) (lf 149534520999944) (lf 149534520999944)) (node (lf 64324987412517) (lf 8264925063722461151272) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 9127526408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856700463)) (node (node (lf 7896026205551422750854) (lf 109964249923656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 123156845821996) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 140747018862606) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609204256956)) (node (node (lf 99517413499013) (lf 92369177608216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 70925010313305) (lf 12348751928) (lf 70925010313305) (lf 70925010313305)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 7527046284777389129752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 864791189248278582) (lf 4228309023) (lf 4228309023)) (node (lf 1585337444088922200) (lf 135252279214136) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 4899020807) (lf 3473751) (lf 4899020807) (lf 4899020807)) (node (lf 11068532865973856059428) (lf 6641602572536254922782) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575395639430) (lf 116561923440716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 891813887195267128) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 918823944785068062) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299813) (lf 7084369471799921393704) (lf 64325524299813) (lf 64325524299813)) (node (lf 61028197523471) (lf 135249057988616) (lf 61028197523471) (lf 61028197523471)) (lf 131407344877742)) (node (node (lf 31337759301641) (lf 954875276826345539) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 98967723868206) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 1044949472289554446) (lf 48934106603545) (lf 48934106603545)) (lf 17249001695))) (node (node (node (lf 1335435) (lf 3522863) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 810731501045317656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441222253865320508) (lf 1135007169977630774) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 106994141370981130044981282) (lf 134153707094086) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294652502150) (lf 3514795) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 810734801861902366) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 15033172046) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960348811304) (lf 1062963874422947908) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 99516071190675) (lf 864785690951942188) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 1008898683024703528) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 9076626821371245559816) (lf 14430150867) (lf 14430150867)) (lf 16309182643)) (node (node (lf 84122707067016) (lf 963886881576763476) (lf 84122707067016) (lf 84122707067016)) (node (lf 101716973658265) (lf 963865983540903982) (lf 101716973658265) (lf 101716973658265)) (node (lf 778315) (lf 135249863294996) (lf 778315) (lf 778315)) (lf 17249050817))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 864774698855563288) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 112163071557696) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 134155988795496) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 16040583343) (lf 109961766567966) (lf 16040583343) (lf 16040583343)) (node (lf 15772262603) (lf 1135030259722092640) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 130855843250264) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238650343447) (lf 1135002771931029550) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1107999866670202888) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513849524)) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007679) (lf 7527136372163099492404) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 9076626829067826954262) (lf 6241820749) (lf 6241820749)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3391821) (lf 4764917767) (lf 4764917767)) (node (lf 15637881001) (lf 954846691403137048) (lf 15637881001) (lf 15637881001)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1044925280483475492) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 963857189192777758) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 78074452492296) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 105558351306816) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 963864884029276204) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 91268994875406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072701)) (node (node (lf 1400995) (lf 711652309242986520) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 9298077846437966217268) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 108862791794726) (lf 6510338079) (lf 6510338079)) (lf 3277079)))) (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 94568200896536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 105565330604086) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 13154058308) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 9297933719155262193694) (lf 11611234469) (lf 11611234469)) (node (lf 40136939708425) (lf 1008918474234003532) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1044949475108126776) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 954849988058832926) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 105564391079976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879339913230) (lf 738665111585325064) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1657386792662171752)) (node (node (lf 48929945329673) (lf 13691543628) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 9445795893325266255886) (lf 53332287332425) (lf 53332287332425)) (lf 16577847487))) (node (node (node (lf 872488965) (lf 3408183) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 9297969744653746339864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559295) (lf 117659958689846) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 15570960488) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 819741998834958366) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 16912449614) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1044942872669519940) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 783720898397323308) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 882780299661443080) (lf 14430134419) (lf 14430134419)) (lf 68727329169461)) (node (node (lf 101165338624136) (lf 14227767363) (lf 101165338624136) (lf 101165338624136)) (node (lf 864792845495992472) (lf 1135002771931119662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 101165136543766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 109961363914776) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 105560633098304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 135255768875116) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758734477) (lf 3277173) (lf 13758734477) (lf 13758734477)) (node (lf 131403384971407) (lf 8265060166213724373022) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 114358739755022) (lf 1679437) (lf 1679437)) (lf 59930564993069)) (node (node (lf 47832447049751) (lf 954862082686738484) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 7822284272944942678060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 13959790604) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 86441664369572064459407374) (lf 917571) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 864790092018352180) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 91270471270436) (lf 15101305037) (lf 15101305037)) (lf 3260681))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 9298122867041077215256) (lf 3154485291) (lf 3154485291)) (node (lf 47834057990151) (lf 112163608428616) (lf 47834057990151) (lf 47834057990151)) (node (lf 9003074085041038983332) (lf 936856485773213734) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86871016292486) (lf 878296495538143256) (lf 86871016292486) (lf 86871016292486)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 7305586267904576503816) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413930598604)) (node (node (lf 118209782210711) (lf 105560633008192) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 13959806990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852675792889672658288700)) (node (node (lf 88255274414894044227608610) (lf 86871619387416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980123837) (lf 12080234548) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 129753513033766) (lf 15101321431) (lf 15101321431)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 783709903281045528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564855) (lf 7896125297933001785398) (lf 1564855) (lf 1564855)) (node (lf 140752589668560) (lf 134153572876356) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 92919001325701) (lf 3490139) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 7895990176750040891422) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 1135019264605814860) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1107986671322464312) (lf 16577781927) (lf 16577781927))) (node (node (lf 945853788350218387) (lf 1008913529518686238) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025331) (lf 8265060171711282511912) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034097868) (lf 936839991085285384) (lf 15034097868) (lf 15034097868)) (lf 7986913395)) (node (node (lf 10330573028832560988180) (lf 117660831105102) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 8265006131814288850990) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 101165002326036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 140753462083774))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 819738700300075032) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 12214730806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 16510484598) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 100066161770526) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 936859236700815496) (lf 14227996756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541313192) (lf 1062963874557165638) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 99516071190661) (lf 864786796906020910) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7527082324569524437036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 891787498916200456) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576181)) (node (node (lf 14832279693) (lf 14362001475) (lf 14832279693) (lf 14832279693)) (node (lf 516157) (lf 123156980039726) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 130851950936086) (lf 1827027) (lf 1827027)) (lf 3285391))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 112160387203096) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 8265096213702441074752) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 140753461313646) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3449251) (lf 3154239499) (lf 3154239499)) (node (lf 12953444525) (lf 1008893184392675358) (lf 12953444525) (lf 12953444525)) (node (lf 12249124496039062568972) (lf 13154345028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68727060930605)) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 1062963870664851468) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577880279)) (node (node (lf 122056462221454) (lf 16913031292) (lf 122056462221454) (lf 122056462221454)) (node (lf 1466539) (lf 900818889037381684) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 11006574628) (lf 16980353237) (lf 16980353237)) (lf 3408145))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 10201464856) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 123158724870216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1098992669428711462) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 10201096216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 774711500119310376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413527748780)) (node (node (lf 7896026205551489900690) (lf 13087801408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 963864885774172204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 130851414065166) (lf 135804116066455) (lf 135804116066455)) (lf 141304224719069)) (node (node (lf 99517413531813) (lf 7084306412609045069848) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548461) (lf 116560312827956) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 107764488110136) (lf 14967038111) (lf 14967038111)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 9297942723055982067736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 954863182198456374) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 13288276038) (lf 827427) (lf 827427))) (node (node (lf 756688309476966532) (lf 3408225) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12684992653) (lf 9297942726354516951070) (lf 12684992653) (lf 12684992653)) (node (lf 12101460469257547055112) (lf 1008923970718318670) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282160193960349040712) (lf 8560181070686570725444) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981059645284720658) (lf 1134993975838007326) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 103916265447589) (lf 1134999473396236328) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718215763) (lf 7305739390291907379208) (lf 7718215763) (lf 7718215763)) (lf 16443662547)) (node (node (lf 101715094462613) (lf 7516831811) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 918829986730311726) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 9932832788) (lf 761931) (lf 761931)) (lf 70926889525313))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 864774696573861912) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 918839882334961728) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 15972810840) (lf 1925283) (lf 1925283))) (node (node (lf 5167489035) (lf 3285391) (lf 5167489035) (lf 5167489035)) (node (lf 12819226791) (lf 864777997390446622) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249731208) (lf 123159664394326) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960491) (lf 1044943972181147718) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295670933) (lf 1008913530592428078) (lf 14295670933) (lf 14295670933)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1044949471886901256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664330421)) (node (node (lf 14765490316) (lf 123152819290179) (lf 14765490316) (lf 14765490316)) (node (lf 1007677) (lf 7084369478396991160372) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 936839992024809494) (lf 1810525) (lf 1810525)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 15637749925) (lf 10201186328) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172896167502018) (lf 963875880890449984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 747687704002871332) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154370575) (lf 3391869) (lf 3154370575) (lf 3154370575)) (node (lf 11678351528) (lf 8265096195010743402526) (lf 11678351528) (lf 11678351528)) (node (lf 114912724082885) (lf 107758045659163) (lf 114912724082885) (lf 114912724082885)) (lf 110016824868412175078228012)) (node (node (lf 100615582834823) (lf 12214362166) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 7896125292435443646508) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 82472901722126) (lf 65426915254343) (lf 65426915254343)) (lf 16577650871)) (node (node (lf 303139) (lf 6641539518842936737816) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7896125296833490157620) (lf 4362575917) (lf 4362575917)) (node (lf 2072797) (lf 135250937036836) (lf 2072797) (lf 2072797)) (lf 3522835))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 7527028273677414498334) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575462789314) (lf 963882476215320652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 936856486981173304) (lf 7449927719) (lf 7449927719))) (node (node (lf 18253725708) (lf 878296495940796446) (lf 18253725708) (lf 18253725708)) (node (lf 33538930286629) (lf 95668786282536) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898132620) (lf 127552476479496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13503521126143666995246)) (node (node (lf 1253401) (lf 13423108168) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 9298167914032467279916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 936839991487938574) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609204125884)) (node (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 9298167918430513791028) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976450695256) (lf 127555697705016) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3227941))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 7895981166252251250712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7896071254737473241142) (lf 4228243487) (lf 4228243487)) (node (lf 1585337444088905816) (lf 140749837434936) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 1677795333) (lf 3539287) (lf 1677795333) (lf 1677795333)) (node (lf 11068532857727317475340) (lf 7895981169550786134046) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 9298113888429124780108) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 8560181064089500958776) (lf 16577798375) (lf 16577798375))) (node (node (lf 82814444134824463330082835) (lf 918821190502998046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 819747496393097256) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879339946054) (lf 140746616209416) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 62129856946281)) (node (node (lf 48929945346057) (lf 1008918473160097859) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772715033) (lf 819750794927980590) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 1071971070053826574) (lf 53332287348809) (lf 53332287348809)) (lf 17249001663))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 8264952076524132401176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441222253865320504) (lf 8265096208204882935862) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1892581) (lf 135253218738246) (lf 1892581) (lf 1892581))) (node (node (lf 900812294652502148) (lf 3539297) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 25841409253391) (lf 98966650126366) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 1135030259721961550) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960214593576) (lf 1071971073677705284) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 117108257235091) (lf 900827139401121836) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 123156577386536) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 9445561702846107680776) (lf 16309199059) (lf 16309199059)) (lf 1108019665060905138)) (node (node (lf 101165338640532) (lf 1008922871206674499) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115288604825) (lf 1008901980485697582) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007711) (lf 140747421515796) (lf 1007711) (lf 1007711)) (lf 17248821441))) (node (node (node (lf 13221568645) (lf 3473729) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 105563317338136) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 9298077853035035983936) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 135255500439656) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452239) (lf 918821190637289502) (lf 16040452239) (lf 16040452239)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 140751448047704) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 864790088998453300) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 100067101294636) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 1044909887320686600) (lf 134705007206597) (lf 134705007206597)) (lf 1103514964915290292)) (node (node (lf 10551960965571011592206) (lf 1135030259721961539) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 417835) (lf 864790089736650804) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1107999867609726998) (lf 8389369941) (lf 8389369941)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3440973) (lf 4765048839) (lf 4765048839)) (node (lf 15637749897) (lf 116558433779736) (lf 15637749897) (lf 15637749897)) (node (lf 1630279) (lf 12885819456) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9003074047650059616292) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 936826796945555464) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 954868679756505152) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 1008900880974069804) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 101164599672846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 70926889558125)) (node (node (lf 1466531) (lf 7895918115857467949080) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 954862082686828596) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 13960003622) (lf 6376054863) (lf 6376054863)) (lf 3375385)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 9297933715856727310360) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 123709958095056) (lf 127556503011396) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 92919001325703) (lf 3391835) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234445) (lf 7084333437505344225310) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 123158993305676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1098992670636671032) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 963857187447791646) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 7822320299542938452008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644899552838074382) (lf 8560027915313891016712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1657395039200723052)) (node (node (lf 48932092846101) (lf 13690830915) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953443865) (lf 9297978763947629002798) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287332377) (lf 9445804900524521013262) (lf 53332287332377) (lf 53332287332377)) (lf 140753999085790))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 7084369463003828371480) (lf 1384489) (lf 1384489)) (node (lf 12953559225) (lf 1008906379606097974) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 15839395948) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 7896026205547059920926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 117661971955796) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542568) (lf 1098986069003272260) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268876933) (lf 11543273516) (lf 10268876933) (lf 10268876933)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 8560172030501967134728) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 64328208916533)) (node (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 833265998702641304) (lf 116559910174766) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 108861718052886) (lf 1827037) (lf 1827037)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 7822338305145354944536) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115941660810297348) (lf 12885540928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 140753327095916) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3162487) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 12348489755) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930661)) (node (node (lf 84023517438318590189256710) (lf 1008905279020490804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 129751768203276) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1684411689229664342)) (node (node (lf 105014031999119) (lf 1597552) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 101166076067876) (lf 16980386013) (lf 16980386013)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 1008889886931681304) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 13422411848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 936857585284857894) (lf 1892455) (lf 1892455))) (node (node (lf 95667109314694) (lf 1008913529116033048) (lf 95667109314694) (lf 95667109314694)) (node (lf 16308936883) (lf 10604118046) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 90169080578056) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598572)) (node (node (lf 118209782145159) (lf 12885426211) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 9530179598) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672121417788)) (node (node (lf 88255274378863047984037892) (lf 9297870665461944008728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 1135006070466002996) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 130853024677926) (lf 1843423) (lf 1843423)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 7895990173451506008088) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 8265060179407863906358) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652176) (lf 135253084520516) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187370117) (lf 3539291) (lf 110511187370117) (lf 110511187370117)) (node (lf 12684992677) (lf 8264925058224903012382) (lf 12684992677) (lf 12684992677)) (node (lf 48933166948361) (lf 138552156323916) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1153022668267257912) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 112161460944936) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097864) (lf 747672310840082440) (lf 15034097864) (lf 15034097864)) (lf 7852679219)) (node (node (lf 10330573028832560988168) (lf 123156241842254) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974313) (lf 864786793483468846) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210438467608) (lf 107762072190996) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 135255903944894))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 819738702581776408) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 17181573248) (lf 1892515) (lf 1892515))) (node (node (lf 909820592747806859) (lf 3244397) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745452199) (lf 864777995108745246) (lf 11745452199) (lf 11745452199)) (node (lf 8560226109437932765320) (lf 1135023662652325972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 1098992671576195142) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117110136316053) (lf 918829992434565166) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 810742496161595436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 8560181037701221892104) (lf 64327403610133) (lf 64327403610133)) (lf 134706483601589)) (node (node (lf 12617678988) (lf 14362894422) (lf 12617678988) (lf 12617678988)) (node (lf 499763) (lf 9298167915131978907694) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 135249997512726) (lf 1827019) (lf 1827019)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 9298077831044803428376) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 135256305746036) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301723147) (lf 3187075) (lf 5301723147) (lf 5301723147)) (node (lf 12953444521) (lf 86868935426078) (lf 12953444521) (lf 12953444521)) (node (lf 12249124504285601153036) (lf 720923) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722466349)) (node (node (lf 87421443301511) (lf 1135006070465912884) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 9298023798844391161900) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 9003074034455920082956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)) (node (node (lf 122058542669974) (lf 6198817661073102192664) (lf 122058542669974) (lf 122058542669974)) (node (lf 104466222563498) (lf 109963242962996) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810645) (lf 127554355527716) (lf 1810645) (lf 1810645)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 1134990677303492632) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 13422690376) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1107999868683468838) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739465) (lf 13087473688) (lf 1006739465) (lf 1006739465)) (node (lf 1482805) (lf 7895981175048344272936) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 108860778528776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999)) (node (node (lf 7896026202252887867526) (lf 1135012667535679552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 134149948997646) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653533)) (node (node (lf 99517145063557) (lf 7379454317788934766616) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 9298113875234985246772) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 108863999754296) (lf 1826975) (lf 1826975)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 6715425574329711493144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 1008906378532208694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 127556637229126) (lf 942183) (lf 942183))) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 7527082316872943042590) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614661) (lf 117655261069390) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040680) (lf 9002902928456405270596) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980840614172431630340) (lf 1135014319085289502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 7896161319033439420456) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933395) (lf 936849886690082824) (lf 5704933395) (lf 5704933395)) (lf 16443662515)) (node (node (lf 101715094462601) (lf 639043) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 7896125293534955274286) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 127553281785876) (lf 1007709) (lf 1007709)) (lf 70926889394241))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 7822284261949826400280) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 7822338327135587500096) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 16375513176) (lf 1990851) (lf 1990851))) (node (node (lf 3020005381) (lf 3309935) (lf 3020005381) (lf 3020005381)) (node (lf 11745419407) (lf 105563719991326) (lf 11745419407) (lf 11745419407)) (node (lf 1663051) (lf 14362214486) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1098987168514900038) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283269) (lf 11678277678) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 9297969755648862617644) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 1062963870396416008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134705544077493)) (node (node (lf 120958896734348) (lf 123158389456992) (lf 120958896734348) (lf 120958896734348)) (node (lf 516147) (lf 819754093462863924) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 7305739397988488773654) (lf 6510321749) (lf 6510321749)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 1134990677303214104) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 117660629778496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 12886327468) (lf 954849989938020382) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323595) (lf 107760394633284) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639757)) (node (node (lf 118207768879239) (lf 1135007169977540662) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 6051207674188580175886) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398)) (node (node (lf 319523) (lf 6715326495137909162008) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 8265060178308352278580) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 140748495257636) (lf 1826911) (lf 1826911)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 8264898036627138740254) (lf 59926403964965) (lf 59926403964965)) (node (lf 963880284776317062) (lf 1008918473160114252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 882806687940509752) (lf 7986798663) (lf 7986798663))) (node (node (lf 18253725704) (lf 810734798842003486) (lf 18253725704) (lf 18253725704)) (node (lf 31339638464533) (lf 6715425583125804515368) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 129751499767816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 13422362691) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 11543642156) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 936849887092736014) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153060608667254972)) (node (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 12080513076) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 108864805060676) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 2751668233) (lf 3178841) (lf 2751668233) (lf 2751668233)) (node (lf 11068532865973856059404) (lf 8264916051025648255006) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964805) (lf 963882477960216652) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9076689898154307928120) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 89620801503262) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 8264961092519480180776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423038629232654) (lf 6125057697579801018376) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 70926084202601)) (node (node (lf 48932092846103) (lf 1008918479804039244) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 7896026214343152943150) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348761) (lf 1153035863346642958) (lf 53332287348761) (lf 53332287348761)) (lf 17248936159))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 810731503327019032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441222253865304120) (lf 116560447045686) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1925349) (lf 140750776959046) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 9297969747952281223198) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 917582) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1098992671441977412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12147925139) (lf 1008900885470511148) (lf 12147925139) (lf 12147925139)) (node (lf 134702859460773) (lf 11275206696) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 828746454143238280) (lf 116555749425219) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7084382990303170461848) (lf 95665028448302) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778267) (lf 1153035863749296148) (lf 778267) (lf 778267)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 9298023787849274884120) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 954868679756595264) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 140753058660456) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3539315) (lf 11610988677) (lf 11610988677)) (node (lf 96218744414351) (lf 7822338308443889827870) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 16912449648) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 1062977069367787624) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447000599) (lf 900818886352986164) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 9297978762848117375020) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 1098953083654438920) (lf 121510330671253) (lf 121510330671253)) (lf 9298262528114529304756)) (node (node (lf 10551960982613777399830) (lf 1135030264486920288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 7896071253637961613364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1153035863883513878) (lf 8389369933) (lf 8389369933)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9597689991) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 963853890657894424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47834058006599) (lf 1135012667536048192) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 936849888703348774) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 1008893185466564638) (lf 7717953587) (lf 7717953587)) (node (lf 121510062301381) (lf 81372987424776) (lf 121510062301381) (lf 121510062301381)) (lf 130307497500845)) (node (node (lf 100615985488007) (lf 963875879145463872) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 94565516820524) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 107761669537806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658419804)) (node (node (lf 29140078370853) (lf 8264852997332330070040) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 1008905279020580916) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 11140792358) (lf 6376054815) (lf 6376054815)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 6715398552731947221016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 129755526299716) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218155) (lf 783713201815928862) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 9298167931624653324364) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1107999869891428408) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7896107275837910876200) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 6789149491433807593480) (lf 123709085556937) (lf 123709085556937)) (lf 1657395039200723048)) (node (node (lf 48932092846089) (lf 1135019264605519939) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511025036863824265240) (lf 864786791201767470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972287513) (lf 82473304375316) (lf 48933972287513) (lf 48933972287513)) (lf 140753999085758))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 7379517368183718068248) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559293) (lf 123157516910646) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 15973613678) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3260777) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 8264961087021922041886) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 1008922872280514644) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 114362497564742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147957909) (lf 13087637548) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9002893888271801679880) (lf 1744981) (lf 1744981)) (lf 13724904574675183108148)) (node (node (lf 221203) (lf 1135023662652096579) (lf 221203) (lf 221203)) (node (lf 864792845495894168) (lf 963865985285799982) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 10067050518) (lf 1810643) (lf 1810643)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 7896125281440327368728) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943859833552900) (lf 1135012667535769664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 134156391448686) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 12349038648) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129722662957)) (node (node (lf 87421443301523) (lf 98963563241524) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990909030104334484) (lf 135249326424076) (lf 990909030104334484) (lf 990909030104334484)) (lf 1684411689229664310)) (node (node (lf 122606218043535) (lf 16912769148) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 9298023803242437673012) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 108862657576996) (lf 1843421) (lf 1843421)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 116561655005256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 114360350081062) (lf 7449944167) (lf 7449944167))) (node (node (lf 95668115988618) (lf 107212585173016) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 91268592222216) (lf 130306960629957) (lf 130306960629957)) (lf 1067481769849749676)) (node (node (lf 6715326495144419672198) (lf 12886237248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 9298113870836938735660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 127552879132686) (lf 118211661586583) (lf 118211661586583)) (lf 114852565098911132447113276)) (node (node (lf 88255274414891845003001860) (lf 6641584554839210524696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 8265096207105371308084) (lf 1548469) (lf 1548469)) (node (lf 15101321375) (lf 135251071254566) (lf 15101321375) (lf 15101321375)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 783709905562746904) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564847) (lf 112162400469046) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 140750642741316) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 783713204097630238) (lf 11611185293) (lf 11611185293)) (node (lf 57729259970569) (lf 14227767374) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 936857587298123844) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 1008898681950814248) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159329734856) (lf 8560036922513145774088) (lf 123159329734856) (lf 123159329734856)) (lf 111830139851395719213236274)) (node (node (lf 10330573028832560971784) (lf 123151745400899) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 105564793733166) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 108861583835156) (lf 778333) (lf 778333)) (lf 2105473))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 15570108504) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 7896071241543333707806) (lf 11745452175) (lf 11745452175)) (node (lf 1044945627757707400) (lf 138552693194836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 1107999870830952518) (lf 1925227) (lf 1925227))) (node (node (lf 12147925125) (lf 107214061289518) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9002902895471056437256) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 14765162636) (lf 123152819290147) (lf 14765162636) (lf 14765162636)) (node (lf 499755) (lf 11677859886) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 140747555733526) (lf 1728715) (lf 1728715)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 12416524453) (lf 963853888912998424) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 9298113881832055013440) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 140753998184566) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497671) (lf 3219847) (lf 2080497671) (lf 2080497671)) (node (lf 12953428137) (lf 10603839518) (lf 12953428137) (lf 12953428137)) (node (lf 100344827939107644646129676) (lf 16509747227) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 59930162339885)) (node (node (lf 100615985504407) (lf 954863182198366262) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 8265042159511796252716) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 81373390077966) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577781975)) (node (node (lf 122058542669966) (lf 6346391613663047041048) (lf 122058542669966) (lf 122058542669966)) (node (lf 1548349) (lf 918833285265195060) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 129753378816036) (lf 16980353229) (lf 16980353229)) (lf 3490065))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 138548666662936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 138551887888456) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1044926379995103270) (lf 7986864231) (lf 7986864231))) (node (node (lf 149534520999944) (lf 1135014318682636312) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339638579237) (lf 94569274638376) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 13959757832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856897103)) (node (node (lf 7896026205551489900678) (lf 918844288233209928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 1008900882047959084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 135249460641806) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153060609204256988)) (node (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 2072765) (lf 117659824472116) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 13960151096) (lf 1843297) (lf 1843297)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 7084360455804573614104) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 100063074959414) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 843843) (lf 129755660517446) (lf 843843) (lf 843843))) (node (node (lf 900812293645844612) (lf 3473761) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739076749) (lf 810734799580200990) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 14362001486) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 114362363347012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182981059645284720644) (lf 1008913530189774888) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 116559507521576) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 828737104132898824) (lf 7718232147) (lf 7718232147)) (lf 16577880275)) (node (node (lf 101715094446217) (lf 1597518) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703145) (lf 112161863598126) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 129752305074196) (lf 761883) (lf 761883)) (lf 70926084087873))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7896071238244798824472) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 7896125303430559924288) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 16509747288) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3375473) (lf 5167751181) (lf 5167751181)) (node (lf 16040452263) (lf 9298023791147809767454) (lf 16040452263) (lf 16040452263)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 127557308317784) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230218758660702340) (lf 11677491246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 819749695416352812) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1071971069651173384) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1135041812513980628)) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 8264961099116549947444) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 936849887629606934) (lf 6510321741) (lf 6510321741)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 3375433) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 7896161310237346398232) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 1008911877164236864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 12886327464) (lf 116558836432926) (lf 12886327464) (lf 12886327464)) (node (lf 114912724082829) (lf 13959364635) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639725)) (node (node (lf 118209782161559) (lf 918839888039215168) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 936831195394785294) (lf 65426915254295) (lf 65426915254295)) (lf 1024123)) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 918833287546896436) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 101166210285606) (lf 6510338135) (lf 6510338135)) (lf 3195157))) (node (node (node (lf 1677795335) (lf 3408215) (lf 1677795335) (lf 1677795335)) (node (lf 59926403915789) (lf 92369580261406) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 13690847308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 8560172056890246201400) (lf 7986798631) (lf 7986798631))) (node (node (lf 18253709320) (lf 864780749256523806) (lf 18253709320) (lf 18253709320)) (node (lf 64325255864357) (lf 7084360464600666636328) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 130851011411976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943791)) (node (node (lf 31337759301653) (lf 13423370312) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 138550008840236) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 936856484162600974) (lf 53332287348821) (lf 53332287348821)) (lf 1139544861982818492)) (node (node (lf 8412526040113757855906) (lf 6715389545532692463640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 1135006070466281524) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695256) (lf 130854232637496) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p30021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1516209878e8a8315042a285b89f370784344824f044d0b1e05882c701d13e6632c86ac9f2f0bc41ea4f95887e128c34384809f270ba41b74f91809e04fa7c7c3dd08453e363328051052a0c9c1024f8b9ef620c27c3c8d511553d9608381749eb7057c4fa467780ae016402a805306723d6c33b8d5b1b520af47a24f5b86720204041805900b601540298007000238646b48de3057a078411582230c4a18bc336868f0d12090c7108e1d1b9e192c40086a11eb622b43d887f903da09e413f8f871c3d19de040807f0106016402a8053087e3e2c6f28d630cee03c407681cf002202cc2ca8de1093a3dac23e86250ade117c27385b88b2b014c6f38f791bd210fc7b28ded0d1a120c2b985950ce237ba33bcf8b00b2014c6f280551ac6379c7bc8de9010201fc04182a3058a37b47b28f63093a3dac7c086911bd619dc6f74f6580a63de46f4866f087e165424186250c5e1a446f78f65099613344008deb1b960a64377459580a63de46f486490ab215cc6f78f65099616543504f8b867201540298f451f160af46b54f8b80a60ce47a2869500b201547c58f63093a3daa7c5c33900a6078434a82291e8a02040418055057e0af412782431ae635bc4008d609f13148c2dc4f8789d21bba7c2c49f1eed3e0e33084ef08c53e0627485109eff3df435047df91ae1f7a7becf7b115922de334805108bd19de33b87ad8c8a1c1435c86a111561eb445b86fa90a7225c4294f7b91ae1fe24f7c7190eb922261bd89ee8b2b22bc3d98513111217dc2ca4f7989463dde3438f6a9eeb04241ea48018cde192400380011e861a8405f88b303da1ee63dc8800801314cc0044f7385760ad41ea400980120004324866f0d423cb42264f31899a3cc27b8c8bb11113dbe05980ea9edb10fc23e4f6b887e11fa7afc43f1ebd1f0e3fa86010f8622927a7c5e30bd22d923f5cf4f0fd53da62838f678f7e1fc27b2c6711e613d8e6b382bd1bc13d86115868f0d261e527afc69508fd3d7634982289eb7381c7a28de09eb304340b74f57820e05ba7aac50f0c193d4e2e78ed89ea30fcc768486d90da3d3e47388989e9b04e409480289da317547684f4b8ba2153a7a4c43f09053d1e44086009e8b078434a822a9e8719bc7984f418f46325279fc8e710d91f8645d87e0916b233c45a4f3d8e321cfa79dc8d7109d21f634a822890e7239c43e47bf8f7e21ca408c8dd1021220677a889a8f7b1ef44404f398bb23cde1f481ba9e6b214c44b87fe9db7176476d4f338bb63caa798c009000219242258f2f8d423cb642788d711593cae1fb81ba9e531af43764f27904e234c46f4f258d0a1aaa35ac6590e8218c435546b38d66189435a48c38f7e230a791c3d3059d3c8606481ba9e3f078c0f283d49e3b0f341674f1b87ea1ba43bf4f0587f63c1278cc7c5083d1f5e42380fb0f831f043eb4f1781ce075a087c10f03a93c56420882591ba2092789c441088616e2788c5190acd3bde77b87109e1f1b4c6fe4ee98da60a1a46dc2e9118309b41f683d48f8b3bd442047bb8ebe0f8c369870d117e23043e287bb10da236c3b685971dd13c361f78f0b825e06e2784c1bb036e0fbc09f4f0785620f141a64f0585ca0d32781c39d03513c060ab81d49dff098c16f4efd8cca118277dc7f71de7235440140ef81de00640784ef1883e21263e1884890471f0c41148a78f5a229c3114ee7811a056c0d4481f918a207a772cc0f06f62f52770c2b1117e206e473881a9dbf041c0144edd85a603b20fac50f18da181c77881f49daf148c2a841f58a1e1e8463b875f0a1e31b476f860718ea3b9c76e8ac308321e943d08c771872075c0ea806f0b961e5c76b86f50df21e545cc874b01ca07d43698b5904da3b841688b109dc305040438a4b02ae303c1fd8381084620fc3e28829069a0b8c17283d507da2f520fac07d12fe25ec77280291dc207d43b68b1111b61eec42088c1084a09043884ee5821e041c2dc84db09ba153c7078e391b3e14cc63741f59dc21db446d87bb10821094211837907f6303c0ab836b03ea292a770c5c518de032409c81b683eb210446084250e220e2434b8bd503ea099a76bcedf0f4231dc63a8c391dba2b0c20c81d50b961e5c76b8ef317323b841fd8c0f02ae292c0438b111dca3be6386876d1def230477ac8dd11b53b8663a8c390f2e108c42087bb11b61db43698ee09de730e43cb83fd084620fc3e2881b056209ac7704edd8f2e3b72773cc6d1dce3bc606780dd158610640eb4ee78f2e3b9c5618edd8bd23b74777c1ad07fe108c0e48eed907e3bae47387ea8fe7228c3f94ee798ea10640eb81d51dce3b72774c59b0a113b9e037897f12f61e5c07e87d30faa1eec3df88db108a1094211837907860ff41fd8b99181e03943d0815702c200a463b8a4b071a0e245888bd505d207d477287690e4e0fbc1974ee58da60b445ac4ee38c4622ac46a88a69dbf172c76f8ee19db62d6276fc3e307b631dc3d38c389daf172c76d8b590da60f8c3cb870d1dae3b763d28c389db7032c76cc3f303753b5e2cd8597117e230c3e287bf10da21142848423019e03741fc81d715853b562f085e315ad3b4e2f086009da304c40dc44278c6e18bc0ea815902ae1d72212c42707661092767c1ad0bc60ffc0e34ecd813206aa302c6f90e1d180e30285970c053b2e1c183fb0849) (ReplayFast.packedGroup 6 0x7747eb505f8e420f5282ec2bd1f3540ce15180ec89e340cc42d44e389e2138c2dc504d8cb641322b6c56d0b71416e15b828f016209da82cc19b0759415e02d867c86d31c741ea436386c60da41ea505583c208a2466c8d51199414e32d86b09faf19fc7eb50518d7a1bba827c41707a9413624f86aaa09710d4018844ca0931af43814f6583363d92823c6830e053f2e13a83d4909f3f2c4275045806215f2821c5490ee61cfa820c689049e1ab281fc1dd0d020842003c689000d40f621b81dd0d02084423883390ab21d7281dc85b2066083a33ec4370cfa156c2385039883217d40ea429b91621a82146c29b051a0f5281bcf3b10b140d6191813ea067225c40550318c8a1a82817c6ed0c6e1cfa2bec4350ca214c4226457b8af616cc2be4f5f80f23d7a816c5230af140ae299844c9dfb10f477e50299ffe016c45887cd81160dd644b87cc86e70dcc1e78374a04f00fc7f34fa783b63e9a812c73f05da1d0a811c013001e05ba810c00f02e1407e0ee8235041e3f34045447b887e11ea19bc07308fd0cce19b83cb066540762e4901b8bd6183243ec07910f9406609885d50aa11d262878748a02f12a432d86aaa02b0f741ec83db1679366e2d684130f2105de0bb8d93031637e20bbc189031e366a0b9c177003605ca809c387200d403e80790111baa08ec6fd5011847e09046e6500f99f633c411e8ceca01b077c02481fca0170ffc2f18f9ca0130e2c1be83871459401e514838d1799363e6c78d9b1bf205fc6d74d8fa00e364c0c38d8ea00f06340c08daa8e93172430647438e9218a43a146f38042030c78446f18de6189c37850058ebe171c05f8f310db20a1c801c8e1102b231440a50018bda183240cc84b10313ffe33986a09ffb09ac1584ffb8cd208122a1c5430b713fe638c86650e813fde1e48ff58bde075a1adc35b1fe70d5c1ea4d53817e354a7f8c40f06d93fbe08381709d833b0c75f87051d8122ce41e88b29e53198479441ed83b600d413f81ec9fdb041c09f4feb815603b27f4c0ab01d13f9e05580cc9fcb3c7c1ea872105e5043e08785b89fbf04a47ef422b8d2608aa7f1c0ed04de02ac15046158da23b22309c6150b5a184a41dc3c7109620ea416c8d310593f8621e866508c617542a581b89fbf17540dc4fdd8bde183246bc5250e49232646b88c89fb702ac0754fd983c609bc0144fd7868208427eac01d0c813f4e340846f886e11ba7e8c43700ca11c2465c8bb11953f3e17483d49f9b3bcc3e34fcb91ae1f227e4cef311553f1e42b88d50f8d3f16077807a9f87006c01080ea9f8314e47dfc8df10f7234c43d4ef98ebe3be27dec6830d593eee0ed8f3503e13ee61fe841e9f6f226c2ff47678b821d9a7dac43508953ece46a88569f63076c0f647698ebe1da27d7c06901391d9e3af87669f5b1d7c1f087689f571c0c13683d49f531c6c2dc4fa785fa192c01c81ee9f4b192424986a09f471cec3bd4fa182b217cc0ec4f9f8bea10643c94f0188223c027cecdcf0bfd3e562f8875b0f213e0e0d684030286071a7b1c1ad080a038c0e44f5b87fa3e3a7a1c7370e621902798c3e30db21db2795c3dd0b82177c6f1c6011b9f108c6d4c8a11146211a538c40d0bda1e943c8868b07d617343be86bd04b913662f68a7089a7134c2cd84d89aaf171c3688ef894e31e94517c40d0f2522be2f381ad028a0714419c56710031ef43f747f98b5a075a3f3ca6d14e21e6c52047b38bae1df212ec77b0efa1c6432f8640814b077c02186670642097410140a3814a003c05147b180d2028a3d7c04f08b919de3e48483801a1ec43d7447d8d8613221c8c0af09be0332041c07701050d9e46987e6810710fc2b986910905020620b87948013196c22d400783c20d7412982288003015c02c805b00aa020c03f80810cee00246b48dad1bc6014c15e81e108fa19b4349868f0002088c1b3800681e3192c0f6400781e2073c3ca400180a63e6c70e80070002090c1258dcf1bea192c1c8447d80a63e6c70e81e1000e000423e8227045637d4121836b1b9e3894325867107231a8445688af0f621ecc3fc883303da0e4413c87ad88360b72004c05700b20154029843f0012356c6d482bd0d2a03c42418f450be6165620881d488fb07847ad4009887e016402a8053001216546b58de508fa1a547a18f448b2b0024040807f0106016402a805308fa1eb46f6868d0b2a3dac24e8de08f5b014c34a8f9b1e8a3d8c1b58d6f1ae635dc3388f6b0e06127435e8d671e6235c223ec47d1ac60b146f6447d857e0af46b94009887e020404180b700b201540298007000200246b58de5057a078434a8f9b1e8a089c715835d048619bc6fb8dd10c9620043508e09115a1ec43fc81ef03da0bd417e82ff04fe36647188e2d009e152c3328f831e561d22004c08100fe020c02c805500a600243d6847d1f363d8c6b747ad9ef237a223ec1e10d2a0af46b784a3049e355c7ca4009887e19dc040807f0106016402a80530f5a00246b1859501e2378424e847d02d60564517400980a61a540048f639e8a1a5421f8f4381e205ac24147ad8cde020403f808300b201541518f430b2a3d8c24e8f810f5a37aa7adc24b06ba08a27a1c2bd0d2a014c004c0091ed5355e7ad82288013078424e8d6d1ace20047a180091ac213346ab82431ae2013414c86630401)) (q (ReplayFast.packedGroup 6 0x1ac050511b80760bf40f7511980c20cfc842511790f62232879d0f3115944562d68578a227054c08951118cba0802887c03d0caa443417e88550f7207ba886c533089940168028470a2171a0c35551098caa3ec479a844ca20f1a2432e9105a0aa089c10188db0401440e3348200a2030a5c10050ff8302221e840855d110d423608180a90066423287ec069033a026a846c437211a420287dc6751efd43e602181fca1ef19d487acfa70c963dfa3dbc7b710ba11ca84ec06b213943ce7bd81eea1e3132c28850ef808a12b404f50ed825e0fbc875c5d9037143a616280eca14300f422681ef0a5e4282873c6750472083a872c3c710560d3227fc0590472420a27cc4f90b6213fa85ecef3206640fc01090bca0671a040328ef32066083a798c2cd1e614206031908085270a4c86bc6c121ad438e2ff90e18f56226a86fc2e90659437613a8640a083196482050dba06e41c286cc54b08c5435e0568276a1ab3cb434d50d394e6161c65e50d18d06433e32b86aca19b104c1ea50cb85460b6a864c5cd0eed0d561aa817490af018442b50c7807e026a862c68d1e91430e20c90c18bea075a85fc6490d4142f619c8174a17704ac08950b98ca2113285bc14708e142ae03590aaa16b0fa40dc50b388160742858c2eb0225429632d88baa1370954035809e94e317640db46a5849a01ac7b046a380ba29c230bc6a50c2e1a8a84ac5ef03a53bf62a58efca0f701b47b64f2b80da3caa837c4c5016940f63da880aa0773bac0e350298ce611ba80fc6490d3d404e2e781b6a00b2174406820e9ec30afc798c68f044d120634a84809e571a1c2404f2180ca40f2114c24b04513c5e02c901e9e0b12448144d578ebe355a774c79d1e55112e21a844a94e319d484a48e78cf240ea278c06509e123761f1900491ab07847b048d387c63ba2468c43d2161231e033909a918b123483d48bb8d0641da30dc0610c3522a6032906e9147106c80940f183b603c2450c75f1e61225e53884d8838706b40e141c9835a072244ac5d91e411dbe3af876e83d7076c0f541f183b607c20f7c1db03dd113e21a844e91270dec78241cb835a072a0e3c1ad038d07160d681c484270774109420b83ba082a238c43708e1083e0ee820e841b07741064891882a3c5a3b5c75f0ed511b621b846c88e710dc239476d8ebe1db2425c4932149041642581048feb212c3fa47e990961fa23ecc84b0fb11f6e45187da90d3228c450483d914621a23dbc83d0f6d1f3e41e87ce8f6b225c3da485b912e216a433c8c510cd1f5646287d4904f234c41347ab91ba1eaa1e3c8dd078d218e46e8862906f239c41b482991ce20a2447c8bb11a1003646a800c8e2f231c38b46239152188a2d5c8950b55223644785aa911722442d54837911616aa3edc8930b551eae44685aa878f20dc1e341058fb60412006c7ab00191ed63da800c8f6f1edc006502f8ee2197c817507180be41c27eec5cf1fb940fe032903ea0af123c82b4337887e0cda7fdc1df1ff507b632781ec9fa701947e9447d888211f27b1c5e91ec53e9e11e8fa68f5f10f43d74f8d83be3e32004c43d00110b1e03882c684ef078c13b422783c2089a112c1e10449132622084c8840b077c102420383be080a0ffc1df03fd08060ef820084470784111445d887a1172231c43d08c5120621f848085e70794179452d888614b20fec1df03f9117e21e845e88b710f422d4f5d80ea3d722b9c6910ae5001e03a8006a0b7078c82d505d80e241727cac4131f293d1603c8f44916f10f445b4f1b8bae3c6a858c4eb08bd42be1e983d106dd1ec612687b0a15b053c01450ab849a027a84bc493212d084633a81dd2126084281ac107206942a60368f48a14f1c1434d48398b560f1c41c8892a057124c81550a5807640aa851c06d1f0f1a347b548038ce6200c7c38ffe91b7103c46d4839914620e2850c2f5027d418e44d85fc901b20f44064857846e418a401c1dd086e200c42b821108e20ce42ac8174a13f0d4c1ea509d849a026a225c037017e112a84dc26101353f267e4869ea1331a2c35e8640a12f00ec7d28f2d2055425611b8fd721273f2435050918136423e00880ec9ebb07841b58f5ca11b120c42c435f83c20d7c349822484530784114822706a63dca379c5d90de5422e44d887991ba21e2815c4350c9240aa43ec24b10f922ce02c86a11166420a840c4372101151e15e8fea8217042c2dc45438a8e150a844c1dd0556083a226c4350899421e32386a0a10b0774108506383ba19d4831505b8d82416a81dc1dd20e20aac81d422b80ea07841b5822a90fb078443e5083805a062c04550818aba11c243ec35d10f941fe05785b8a0fb01cc7a4507b8c8e3ffa83cc06f02e922ce45987ce906b213c0454571833e20d22b6c5710ad915ce21f80770ae6120283bc2650d5d233e343847f887e01b423f48b9919e22e283ac02101e520d602080a08fc7239c41a83c68f971f8c45d87caa09b1a1c826507384ca028a278c55d09e141c633c850308dd13c621b82350d0213c4837c33f207d41b6020809c910f215c46a88870b2541ae0f0887c8aaf066405045538aa616bc2ab50698cb23ef2230c43d08c113c62788470a0cf17540db50658c4e1c0a829c68904aa12b4829461b8c36185c831c33f0421418615b83d4863b0c7418883d49faf) (ReplayFast.packedGroup 6 0xab2270c04304b247ea1a8c4e109de16e21a7c351077a0d3a95ac6b90df54ace2f48f69038949562f2851924aa1592958c02f0c963c1208ec535060a0472957c10922b5439e02c90e6a55b3cec7bd90a0a1b3013c86c50a78c8a429a467c4ad119d4aae01e865508994aa60a28147156549b612b926c9f933f2410752a784f203c2952c33f04213cd632a803d1e69239e03288e6a4fb00f432a8fb09fab007c7ea4f359f6a3cd47d8511b895249f23e6d11b03121f343ff511b8caa446a951c6491f694a8624e92a09e8f1e647a3876ca54313a445b529f809a47ea94ec0770ae94a6e02891faa5331a3c15f9048a52f066404d52958cae1bba949c68b0e0547ee14c91faa107213c84151498cce4522948c65d04b61aba947cefb1f6111be245846ea51b0b14077528b9dda1082944c6570d5d13c624784f0a50f06142ae917ea4f7198402284ab24f54a1679a8fb4a08f1af482352838d121ab2129c68904a61ab2195c04d06554a062ac8470a17f0dd445890be88e3016c238527f887a10fc25b527d8cc249ee274845ea4ef016c11d9276a4f308d493bc18f01151a76382869ca4eb07b43ff837522e949ce3419016917b216c45e52418bc64902938c689044d49be1ff8420a20b05140e24fa38ba60fc47d146958d2a01e4882526d864207fa935c1350746069a934c82d10851b0e36185b8a4cf175405985b8a4cb3ccc0239222a4c7058c0b48028a46f148c2a7432b865648da930c5bf23b5497e39987390c811b5e04380fe8d3f1b5c365869ea4bb10442f9816b03a9496e31886250e894966208815703a1495e2f9815903a5495628392538f7e220a928c5f302b20752927c41102ce0742926c0dd0392492e3f58602a493180c07d92478fb22292922c6651dfa1184921c0c9037949060e482898fd617fa142c289076e0a1227cc51509f13b8e10c83728d3f3b8c34f523f87ee1dea91ec5190b0614f28f2c5c7231e47928f1c5db23c5488e2ed9222a47740941965239825e0cca91bc667040948962ed9224a46b17c43c852338262419a8fec3ef23f922862df91a3114148c628c8836a45f08541b952058eb64812916c1310a9d1f6e3ed91d0a45705740d45229882e1e4a913c5cf1e19489609792228c2317342f687a10c21488e1fb81b8a4430fdc79984ed0f65487e12582cea43b219c3f8521b8d26089290cc0b70369485e13588dca42b04842958112a427102416d521187d61df2907c5cf241b1e94901520b87ca0e84219520980e2088a903c57309020dba8ebd1d711bd48160af8370a40717b43075201881a1e8c21951ff8be228ba140c0b7050147f609781b4a3f7198c10051938562464c28451638cbe458c37751f98b8e1db28fbc71f0a5947d61ae80751ead47ce3909176a3e30f9421951eda3da0ac2409c1e7060e204c14451ef8cc607fa8f6c7f3104146562e49194a3d7206c15851e98cce198c3bf51e784d60a1a8f2c6d90b8e1dba8f1c3f70ef947862e388a0a3bf0fdc7684813904e204a8eec72b1e4d476e25f84d4a3b3197c82851d790f614f28eac21d1fe1474e3da8622a3a30f84395876aa39f198423047db8fb6238a8e6cf190ed5472e10c836ca393107c8e3c7c50ed9471641e84cea37b173c8de51c38bda1e8430751c18da2133a8dfc141034546f67a981b9008e030409080289e4f0f84793876aa377199422f51b98d1e08928dbc5cf037146d62938112a3670e9404681a8a3630f9c3d191af9e66176c14e877ca35b04bc19851ab83e60cba8d4c5230aed469e25f8508a34b144430951a391c621a42fd51a19ece14228cfc5ef1e013c9e793830aa33b168c26a519b827606e28ccc87b0a71465e17287e2a32b17ac3075193904621d241ec83d11c5464626485b8a31f238443384d4a31b01340fe518b8b9e3cda8c4c5cf0375461e03b8f6ca30b101c1cd8432a30702fc8c0c0db1b730724688c0fb19d71f543f84ce99b7233ac032806319d133ae6dc8d1100c233aa6dcc05700b2016c6dc517f80b2123c340808b1f8e11c2795c1991fdd129e2538f2aa2fb44d417f8f8aa2f706cc2dc4edf80de3b7a8bcc681041d45de08482f2a0eb01bc83a8178a2eb00040455173878e207415851718bda1e428b7c0731f0d45b6018818f22d720d42be50b98cba1ab2815c02d2106213c81545378a6e42e2445c7bf11153cc60388f30a2d319747de51678cea1a828b2c6751f49458e31b8744a2c300b424a910ca2bf012410051478cd2451a12fc65d04be3ef289fc04d227d428632a90a0a2bb17cc0eb515b8e3a0bca882c66900a244128acc04d0cce0cac1015157809611728aac66900a2118a8a9c0af08f945463628276a29f00c4045514d8c6e189c3a2514b820e0c7c09f514984ae0c84101514780a211828a1c43122850a6e1ba829aa28b0aac873514384960b82468c65b0952234277ec04f1df9234602588d0a2831354433888aa20f092488351218cb6448289fc25f0cba44f618f8202a27701e47c2513585fe44d289cc0771eed44de32a8fb4a2531a1c89451358ca607ba899c4a90d5d44c626186c6a25f0ba41b8512d890a1aca7c5cf8b071d44ae33d820ea253128c19b512780ea441a892d123045218941018201061e0a2c7b983d506b2088a891c295063607f2890c49f08bd447e14583d49dff0b042148efea23b))) (q (q (ReplayFast.packedGroup 6 0x17d4370879b121e19044948f130da616ec77c490f87de3c7a370c9b9137a1902363cfd508d61904011890f1372249c4ca80eb01ba1e6c3698d8a88d31bd405d86f10f52144c234879b19162ddc36c8e2c88d30f742348d571d921aee3698b5c88d3322c97b8b7681774d9c05d87a908d1147e65092fb15cd11ae48993730bd22662234c26d082e0f749148f9f0f1e17742f888db26e64d3c23486e10dce4da498c8693059e108c067883f1dd64d02234cf9f245217749b984170f1e09b497e937526d24c6416886850d2639347298e051c8e37c4382936a81774d9c36387a901750a7e1f6813b0baa06f414f833281771b2420b83dd0ebe48a47cf85130bba17c446d88c1269e0b8c9b78ca119162b9c05d84bf01ba06b40e487ed0fe20f1c3df86bb0a1102ee3af89bb136e32846458c2d15ce32e425f80dd0b8e052c0d681c925661fb4234846b10c63bd43d591db099e1dbc290851f006e02ec32891d28d8f4d9c36387a926eb1894314841724521e3c2f888db0eb91b1e9b387a9082e236c13683dd24523e7c3c785b50bba4d3c363937326d21a4c98c82cf0846033c41f88411dd63bd40e48ae723f22b2a9b9c3dd133226f4489879b25fd4dc61758028a6cf1ea49b34b17962e037453e491f882e1bfc38082d1058a075c46d93691332256448f891307024db606e8d64a6cf4d9c13c936d03f60afc79ac4530996121498c8e051be2377470b822f1e694db637f870105a2105c46d9369137a256448f879b26d94d9e3d49366a6df1e6c71a536d870238129b5c23716454da61f688c11e3e0bb432053678a264c6471a53659ec610148f64345855a0d140e1536390c61f4a9b0c6cd17f14d7e2ec81bca6171d64985519b8bb20fbc8cd889503722244379935d824e00a29adc7c1108d4d661f782e926a14d5e26184c504ed4d560a581c6a6a709cc1675351882e1d643aa90dc9ac3358c6b082331add4d260dc93490375437678f90dd07a92abe60e80dd155d4d3e1ff83fb155d4d36024911097130ff45c4534b87fe4bea9a4c04701994d1e0dd81b9008e3f9a9a2cd611ade08fc1198ce3195e358a99ecbb3267a2c925c4c3fb17114d0e17683d4a6832ba46178cbb267f052c0e1533d841230ba99dc6290c4a1d7299bc83f1dd64cda99cc07511a94cce9998ba501ba2a5299bcbb319463d8c5745335964a021c537533381b6037c5695331a5163e0a997c1d503ae01bc076532d813612d2995ceed08394ca61f6830f223d4c9e0258462a64b00840ba53238bb238d427681ba9df73bec0f7471f8e3e190297cc4ed0a2543ee03392b68d9b1b3463050a9897642a42584caf80d6088a366c37907ba1b3436487a9263243ec212883f108221147758ef511861db42cb85c505c20e541d18a61a5e232bc5308c251f062b6c97c870ca1f74c6436483dd06f210944208ef50eda171c76d8c8c8d9b1ea487d82dd264608b498c82a304c2092c1318257198237c47268d051bba391c87386d30d9a3bec0f55323a1f60b82990c0b104ed4c3e06e85e9039143ee98c848504f24c3c16f822d03e6092c1318cc11be239346ee8e470d9a43ec0f5531fa58e4a4c7cf530f882e4c3c98d531d88a2154a98dc5131c694c663cd8cc0a62f17d420c8794a62b1714369876ca62704ec0de53118e021902987c26d07da032c460930d861e0a82985c7550c814b562ea92d4a61302fc8ed53078b661e52973c6d925cd4c162f381c8a6071bd438653018bd24bfe06e8eeea5fb1bfc89852fb81ba072297cc6f51f3d4bde1ee91e111ba23941df92f59092108a979c41107a944060249100a5e30fbc8cd52ef8296179c0e34ef78da23bdc8fc52ed87da04ec06581bca3f31b448fc466b88a619aa975c38d08494ba6150826d05bd4b9e05f8286a5cb0ac496ec81b107d49e61f781b88daf02fc36b5183880a460a892c245224949de96d92dc823b00e408e5275895e426a926c5e12499481602c9278a35f123c93b5127806a49d2815c4932055092612491268de70044379445b8cca116a788c5df1e21429e33790a688df016c23751ad882648128d5c523245944162f39104a2eb0fbc8d6516587ea46ba8a2c02b22e944ce11b9164a21b0fb48d544ff893213fa884c65b22651d8602c914486ab00f4884403b807644320d7c10d06a904160d781048e2f1d8438b454780e2151a936c66724d944de01e9136a2f301948bc51d18b8a4742900c3eb2401411624a90448a6f00ec29b51f5833647d2795c0691e55466e2ea919aa38717348e1512384ae448a971c40b1fe94b8678c8faca5bf0fa476852af86324aba86cc66521b1440e0289102a47f176c91f448180f212027fdc0511ff542662068a2f21321e4296ec5f51f3e4b1c780868b0eb94b6e205925089f306f477e84f8a5b316fc30052d78376499406652d5837206ec0558f4ca5a704e40de52d187e204d439d83309fe308547f8524587b6107234fc6d50d3d116e22d85d9248946f61f991bc859b0ba40ab839725864adc16692cf8f523e7a419c833038d33ae0e48ceb01f94b361f78ed0a597179c0a281c6a593161c3014f118afe3c42963c5f508321e42962c4bf0b8616aa961c15708220db2960c4bd25754afe0278543239d4af637487b2a57717a43c8878d07f21bd495cd1a103914ade20c81d089df0f141fd841d0676) (ReplayFast.packedGroup 6 0x4e6e0b58370a733050c1a6539791ca21247ad8bb2a72b31cc2c7c58f19614c4e2ea9312a7270fec1c18420a7230104196538fa63233129c6c11f137a1ea47024f078bea3e7c96381d503ae1bd43a58141019e3c1a9c5c3dd0ed54e263ad8794a70f4ccc6bc538594de0e34592538381de4d169999344a7030edc20e5373826a0cca9b4c5151ad54d5638086ff26d13e8621183db16f1363698780dd1a21047e097811f244633121a2ceeb01b60d142d281c899372ecc64d8ae895f33c4c12e4a7d8d0a4c5a4dcc4170bea3c4c32086c70e020b3a4ccc5131bed08ae2fa91b904564c5a3fcc0db1ddd11ae10a92c286531bd43a59316823f4c6408f83a30ec60b841f682df04da0e5c1ee841707aa0bb47d089b8859b2be406d8a7c823f4c643b1811f05d245d41f7812f065a199c3939373081e3634166846b065208549ac836e86531fe410083ff00922a1c0de92f70bb22b2a08fc12f07de36349b989990f362ddc61683fb19420b8408f8ae7261e03743f687f110c61f5419480fb26aa322a4cccd8d26e64e041ee811f13314e066c682e093334d3c211883f10823bac77a899523c243b44cc4f4f9dd63c2e1ff930e8ff30f741008423009221040de8ef50b761daa08fc12f023e024c0d5411f87de105487691fd1e163f9c3fc411b82ba11dc2bd4003823e000c08d4995950e3d3c4ca537f8b5e16dc27e534b826a0bac9a54d8da63236329bec1e526e14dee59191f91625430620b92cf058a43026c6d37311b61d8c9b982d10f5236327d0c5f5082e1ea491492c70e020b147d0875ca6b716ec786427184e20f521a2c1ad1dd6206c1a287e2a15b4d6c07e415582aa42b29bcc067013d36366c68e04a6ef1b4c1358282a6bf032c9af53758f3617a47775373a6de0f7498c89b8a6df10649b5c5f51b494d9e20c80cf21814d861f683d5065a07e47ec4281850206f240bc0fb0f82205a9aac0b726bd326e7f48f6319354d2e0a791b4a683119c28350198a46406299bc40503914c162e28ef50ed94c0617588c08d8f039c36352fb8eb60dc28e9d1e1107a0ca2832c13724853fa606d840526093d5e05d8c609e6b35949048dde9e2f03bc9998d649b4b2e248fe4d8d964a0e046174d8b85160cba63ecfe9001e3f9a5c4c1d701564cba5b8c075044d2dae2fa8f0096cb32ec2c18cb096bb075c058932e955f1cfc1984a61824e04dc0144999959631f42f48998937b30bc1c18a6e93773bb40e149b995d24c0465149b7a586055c15e92b693332b2c9a58c7c932b2a1c9a58b648a3f3bb40e443298b8e1b6498440bb87ba4d845fc80bb0f524c641948f9f0f16147c3c983cf0792104c4db82dc8f170ff41ff8a9486531ea419489b905ba1e2c1f6899505be07cc4cc809924720c640d549b986521e2c16e82e907da26561ea827125250ca63d4931907ba4b1c1948994936f0b7c0f9832d025e266698c8a6f1c0a0e0c617499597124cdc211432985d2104c1b7868f06520b72494c1270a592356262932e845708ac46a8071256d147e211883f1dd63e7c2ee851f266603bc7778d8d152a1be456946e18c4a4192234c26907a90ca61f682e908260c9e1ea82710e0502ee9b08bf9017611a43d49319064e0ca435482e08653189420b878f245217c4314875d05d20ca41f7832f03ee0b82194c625082e1e3c91485f10c521d741748f9f090a199c33282e1045a08547f882671e5638146d28ddd1c2e443c72043278f5248a42f88f9f08d6105c3c7931907ba121419386850d5a0ca49a7875d08461c6441f8eeb04b6093c39a82cf019e4d02194c4170f1e1a1491485f11f3e0a8c1748755042a3fc449482cf1ca638146f8825b04ca01bc33d8ddd1a0a03ac01780211e2e05ec0b843278f5248a42f885dd1f3e11ac20b878f263202ec1ee832726b24d3c211883f1dd61b8428f875d0c5e1bb419446e18c6e0bb437691751c0a1b84194ce531c8e1c147264327a45217c42ee8f9f08d6105c3c7931907ba1c9c1938759269e108c41f88411dd63bd428f87690da62d0c5b89355150d0c9e20b878f0e3248a42f882a30eba24a419c82e907aa0c9c1948e531c0a391c6ee8da505c219bc7d3823d042a1fdc6f8820d9de60832494c3d3079a437239ac3d3079a0cba363c0e500511a8e25c84e9096d19ae0ea810f02e911a65fc93610176105c23487a926321a8c3c487350d8e24a433586630cae0ccc17082c5057e099c048809903ae3d5c7028df11af236dc19f8aae8cd70b840fb86a90cd524a63d4841705d23e5449486630cae0ccc17082c5057e43041338f2b1fe124a666093190f520afc72686d305c207dc79a46c7a632197c36347358f524c6437f80bb0dda1b1e6608e4d0da62de2351d3190f5211a437f87010dea02ec20b83dd258e1e442d985ad0b6a177435187250d8e114c39a934f084620fc42088451dd63bd43ea88c30a3e24a436486630cae1db42e282e1057e298404c8266925313f405b80fb0e1a1b4c493cb6501ba2a1a39ac2e9057e0dba392c2ed0e491a8e20b87910bba4b1c37f87010dea02ec24287350d8e190c32c928d057e38146f88e471cae1a8c6bc46c78dda1b1a39ac72707ba0bb439a82bf06de4d3c211883f10823bac77a851f0ed21dac36985c516d5244e1978331009a0802487cb430706281a370cc2d070629b2363c3dd0d8e)) (q (ReplayFast.packedGroup 6 0x4a1694281ee868b08241a282dca75b4e3c6304f898ba23e221a2c209068a0e7c16d539d801e03b29cdc5f5265d20ce419923ea2a302c48a8535d8bb6478c18986bd1f3d4d162eb87b30dba0c4a97dc0cf2739419679a809c9a2f17641f79064921f243c5a7434584120d1416e4d0787b6108a1a2c3450f464d124e3c20706d90d169a287a904120fbc2068f1f068a271c5bd8cc31a0e17d4583880f0de2323c05f86d517123532683c345176608246618aeb16f609ac06d8d171949326e3f7836703250d161f7840d1e3e4d145d987971a0e09ac46e83450bea261c5838c8d101f4bc41f785d921da2254379935c868b341c1f18bb304d61d7c20693450f2e0fbc66086d3068a203c46c91e70eda02dc2e2931319610d165748405035a4ccc77583450fc6070c64d8c2f05c6050497d535da6ba49e24c3cf130bb2261a8afd3ab22be0cb29a2d39b26894eae196866706614e9e3ec80fea7470fbc09b8333009206d28e5c41123954bce17492f2a73f09ac68b539b87de4e32489c32f0cc6244a9cbc0b71e7145d68ba83cf24151dbe2cb876ea6af4d5c1ea51ed8dea47b286bd0d707a94e46103836e82df01bc0b753858bca3cfc43985090b52159a9a2c20905b94c66174939aa587102c0eb4b5781122d5a78bc5f302d6076268bc6f926c919de33b808a9a0f08245bc493b9a1e341c11e8d16862f4b0c6788ddf047237ea115c29d03790826104822b07da4e0a104c20905a208ac419893b045608241f684131e3e270c18b49598bea3c4a49dc959127608ac4de92231e660c6414684191e2d0c5e17483ed062e104c138436b8d060daa48fc0df01f520ce1919222862f104c174873924be4c2c98c428f8bce20ca104c22b04120fb49118323270508261158209268a24ec147876307da09e417a8959270a132c95e8f1b0dd21ce46fe841711820c5c18c8dcd1b26193c01c81f10ff622d436d86b91bfe1e1c48f5385927608241478998a707176c799829d0efd4d862018ceaa68b082416f50998466377a4acc20918c124ee10488ed823e3182214c15b23a90c4e9638f9f0bea1a2c57c428fa70a3182104c2d705a62c949b08393045610a421890fb04124824111928300ea0744147829926890a3e9b0842907260824904822300ea0744115843121f64a0c1f6877906424d12104c22b26c210c487d842907260e841f688ed051e0f5478f82ed06261dec2d69099002e007c10448eda6c20e841c9842908624e0c11590fb07da1de49088733062616b413887911e3e1a2c3208fd5002e082649d895911da026c1045383a6c210a4115843121f6358c1c98f9f26524e0a9b0d20104554bb62058432a4374e9c61750fb87da1ce4372877889f316d406080b4845713e4115840d18c1410e2f887a9245141063ea900e845708ac9cf500f81ba03f2115c2d304553e6e174836c9e6b01a487d4b1381be35da583c1d500de075a53ec3ed026e031c0da48c78136431c02081b48f8301a40b747659f7a1ab41b5c6850f290b3601f809c845708ac16684f918c2092c1af8393086246e43c742cd89f208ac166839318c10b369cb8b250456331427c8c61074210c43e082cd26661d94463836a8ecb4ca46b08d630cae19646b887651ae9231e03380e90022231a3e0c43107da17d49638f9f265207540eb868b00de3f8a1b5cbb3185e29bc104c087041233ba166c4311be24ca46ee82330462391c68286b3095e38d2163c5d525d908ae66293970f8208ac16382e907da0b341b88693044e01ac1b5832f2082403a1b5c2e907da447a166c2e907da01d47cd83d505160b349d1900e859b0ba41f682cd223e403a166c3ed0332447c19642c785d20dac1668b2307da0f5414782c71ae21b4476d8b1286d717d40ea81d706d63cc498b422ba72e1f04103921b2412088c03a822b14fa08943448caf1e2e4ccc67182411add29f61668b071e6a356c1a18d7684571f049cb822a8f834e7c9cb83ed0f8210cc174836f0f061d5482182e914fa0db2821c2e906da0fb40ad815126c20f543158f1305161cd4821832c9ac71ab47de86850f1d1f069d587c1185e2ecc574820901b6358a6e5c52d0b7133b6676823b046a372a676ccef045e33b2961d2c3046e08d467d52c39bd2090467747c1a72e1f04174836d258629f69c883ed05d20dbc3ac83d505160cbc5928f99201d1f069cb93ab185e2ecc20082091bbe17d40eb80cf0f8233bc120823b1bd2372c0fd8fbd14fa1ab23e0ccc100fa328c37c82b301fa1f0441053aba72e2c929d4c31507a93f8e8248fe2a74f0e14537509180ce42426b1c0ef1ac54e461f680692722026a9d2c23d1b954e8e1f6909d272307e49c853a187da07e409b832ca73f13e4630539789f20b5c630538d881a10ca9b0c3ed07aa4d840998fd8a6f746e490d878ea6ab1e5c219531984360dba8e5c167239513e620d84f919893a5620b935489f34c6427c4d25a5ea239227cc4f905a2349408f84f911b60eba692c4f905a2047c69288e510924e142124d25823e0bd405d80a307ba1ea49c28a6f1d2a34942ea92ed010e4dea74acc730b1e3a5227cc3ed05ea02ec16f81f3271a0ba41ca910d065a04ec98c83dd272e1c9c3b587690b76171c2e286c91902032c27c538da6320b7c08f82f501764e341308a6f273e1ea4682539f811231ca9cec14103b1) (ReplayFast.packedGroup 6 0x10ca9b6c0b71e654d461ec830a836f03240db534fa4ca1b1a99ac29d05b94c461ee8d5691ab0f743b645b58b6a2352977c7ef105a4bba982c26b07be0f1a977c2e506fe4e62967d16505b94af61358b78a50b0234133521b831248f28b9d22324ca04fa661d1e3247e0fdc20592ed1e66488c1cc92af19170b5416b90d6903b101c1cc84328fe720441e382f905050ab61cc82ac8edf1b4c13583e30ebe06b48b982b1103a20844088ef50fe64ddc0e482f90edd0ab63f687f1078e207c171939105592dde35d8c8f16f61b5466146bb96ee1b4435d4b7799162dda903c79b1ddd47261fa92bca32f0dec995515f87ea0f524dec37b137941862e884fd20c213ea8a8c5131ad542ae011801d01d10c4e20c8f1f06261df24e3c3c505c6271c15650998042006c076474f911e1d3a830c4510a29410e41e91daa07b0dfc1a643138dbe0c4a811c401232d3fc63ad902c9f5f1c8c29582f29bf731846fd8c2e97cf03745f34fa1822a0c1a7cdc2f106dd3d5e17283089e97129404e4f178e56171408b8f269df70f848fc437185de0dc26fdc37b17f12d5e21b8b568faf1f5c2124deb858a4c5a5a1ceeb168530de06e9104980f104c9c44bc99b1a2e925dfc4111e2d2d5e032903d22f12d0e41f924495cf0bbc7f84a6d87f64912165c2cb22a10ace32e8202855f0acc1df82ae937b224c934841c93330fec210490f88064bba3b9c14f05e50d1632c874086230c445df8387180d0c461be8381179108261048311137a082405d83f10bb60d14188840f05d20f541398fcb1e3e243c7f8821506de29b43b9832f03ee26623b9c40f05d208543b9836e94db488c09392650bb60fc491f832b13860974014868500d2099a4f3d0991bf526f61c9839505c11dce17483f10e721dcc4ccc7831e264d424cac443087a1532487c0bb240229b2476c049008e0cb2188c0bb07e20d1418884151e3e176c9119265024e17d44f390c2862302ec1888f328a2f00bc77d90e6862302ec1f88345041202dc2ed9223082e2d5c3cb851706460c443bf83d50d9209a45a1934f1f4220fc4208eeb102227dc4ca45179332132c5ab8797068a02ec28b88ed137a105c104922325e2176c573822d016e0fc417a8c370efe380436484ed09e6243c5a18df3090a4d3c7d08651107e21047758811132a0a1401e9284986f0fc415182f506320cac3b88f7307aa37346fe8ddf056e0ae43278d651bfe017433d820f100a3dec0f7803d1bee30b62758df29333082428b88ed137a02ec9118345082e0fc493280cd04e60f54188899896af0d1405d851711da26f420b820924460fc441991e3247e1ce418c8fcb27b21bba5a1c51715724f4c6034ae794da145e1a288ed05aa145a476c8ed01760e849004a8787b60a0a503c6ff262127de1ed828688d70e8c235491387e2244c3bf49e79e261b1a4c3c019001e0332487ca071d111cfe1f8873b0ba61dfa2c7c03f215502ee1a280bb21861cfc05d83450b1e10c4366c6cd2185237604480fc827b116409e8f4a8fcf0d8498b458f998a0d1405d858f21811cfe16292ce8d9b0b147cf458f868a02ec20a83e50b1e0ba483090c28b1f0d1405d82d5041217d4861858f24362de49df8cc10de23c3a2c7c345017610541f290c3056e0f5417582c5262e4d0c78f92510eba18cc31286c725e21cfc9d1411fa76e010c19640bb998a02ec366811f072a29b208fc6cd068a02ec20782e9023e1f9c11682151fe20dbc04187a9275a37c4713834507de4bc41ea82b9056e39047298d7914de163c47347e78d9a29b208fc6cd068a02ec104840f05d20bd408f91ad1eae2ae462c8c370a2a312406e846705c235ac70c8ff100de481a366c3450176103c174820907ca0e4c21982d50f2e1b347e58f7307aa4f047cd836f04d21d6c3c18b7911ba33044c386d326b237f46f58e3927563cac67e818f046a27da366c3e501760e4c1a282d505d20824097915f23f902ee48782f501761b3497889e714da1ea45038e4104c21f9c639808919f129b610482e0940f4e5453749e791da243e05d83a1073e145e99a93ca8177082453680bb1686301c61683e3269e1b4c3cd842325e221049828c24817729b428b80bb07c64bc44878ab913ce2b9c56d934f07061b4c3cd85c52391243e5368517068a1ea44de8e050fce050c6d5817320864e3c162936d189102ee28b8a6d04120bd45a780bb121d26f64de8c60921f243c5038a8716ae050c6788dab20463eba28bca6d04120bd408f8f57169e317c36990ed0de2145c71653d3a7663122536cc2f27a60d1416a921b04122de453686d31bfa1bc479c93d989da37da90dd21b16494f4e6178ae923fa02dc9e94ca18c621ab2536ca6d19414f069e0891299171b6464553d78b32159a9dfc41507de0adc9df83d4a6c309cc061906e96470fec20e476984fa1da2536ca6d010e2c8a650cae726c232829eac6571ac54f4e9d98ca2a7a3197432c8332a79f037465153cd8d321c425abcb57140d4f2e6178ae919464d862f480dd26c14f2631b862f0eb94f1e1b387eea78b148c9e1c4511e954f0632f86eca77f0bac0f284cb1a2e261c36353bda4521e3c2f886938d261d729ddc5f10f294ee61f793130276457a9dbc32d275608029dac5230ba211442a653b381ba34449d753b182ce0584014446b85d211aa9d7c403261d)))) (q (q (q (ReplayFast.packedGroup 6 0x44c636e9130a7f31b8c39b877ea343038c8d053f78f463e528ebd1d10e56475a9fac07124e14e0e1fa9382a2eb0e848ba522d8baa48b2958c23f256146be01791aea67f100c99f4ae7873a2b9a97ec27525f9094e32c8252a7e700bc6e8480380ca200a85ec06f2179423602f908c9e8f17047a353379416161c5ba47cb82461f2a806c0db20194b2e1ff92ca9ebb01d47f74e7781b64cda6a2d0d90e6934ce72c8600963b13cc73b4b0f9eba15d2586cb1d161a15fc5874b1d8b16161458e4d2b892234ac6998d44a7e30fc43bf53ef879e0f2419753ed8c064fae6d48424a7d3008400980cc85db0bb446b53e78bb61dfa25ac4b5087a114c320531381620f5285dc3ef26253aee29390ba9d57125c74f4e9994c206e2248c4911d56122c75d4d33891234ca248c491092e3a62866c5bf0b7a30f24d8c5c10b7a26c280fd01f1e5a4a8a3e5c52b219905363e5814ca7bb398c21253db8bb63ccc05592d6a6fb196432e832e98af17042de8c56947b4df451e858718a14df62c6857f147d4c9e56f857f15c9372e1f8925f0efd04de1f78137009606d2175c2eb05da372a198c3ef26fa0cc419781df14c1444e1d181351d9943ae2f187c3038942ee17590baa19b0bac8894fe587fe108a638cfe50b0e164463849e793ce37322b9d317083215cc0ea4eaf9d5e3afc2488d389cef19849934e6986f21082731cabd21d629fa72fc4130eaa3e6a72ecd6b1a9603d467b4e5b80da010c04f4e598fd6071a144c5e30512071a28fc3ff0a3d348698587949a2b0ba48664d0d8bbe17fa49dcd0d1a423454119823f127534866868241046e24ea68acd0904723962686cd0d1a2a08bc11d893a9a2b39a41188d209a1b397c72e82351a19342e7318d0b046608fc68a4d0b9a1608e472d4e639cc635141188e76a7b33f0c534857f14c94f560a28dae866b0f4c1e683349fe73fcc62e53cf8b8216fc64a53aba42e2b329c7c5c10b7e31129c6ceeb1f054dc61f793459e3e4dc41ea533d8f8a1092812d02524714cce0378067034d4c961ee8d25271547be4f5858d15bd47962f183ff23b318043f581c8a31b31542c58c38a1d70e0455950ad948a163462a500d880a4902642c5c10b7e16f46424ff38afe31527f2ca690b0a292a557c3310e324eac5574fe390d2180a7e1c5870b1a32b26d9d0ad0849366e2ef85629ae7161c62e4d6f80324c926b0c6d907c6479258bc63d0c661d720b7c405035a05ba1a5c41926890c4691f91d923c50a962e98f430ef505be77588290fc6070c152834a8177082405d881302de105c16f416f902602ec6b08d6f06222c5c1f982df04da0f540b783a9275a38120b7d23f255e05ba6b7c8131ac22c5c6b7916507e6204c05d82df04da0f549d68e0506ae3b6c2a286f51ae535be9c78bf89ac302ec5924b178176204c170492782b608741b948138412204c20683e901763f8c4938b1705a63b6c999937b0a264cf46bd4b179fc6204c05d82db1ac217c49c68b169ac310341f48a2f0f220ae41ea93990042004c08481b9036a17640664b179fc602ec206881321560fa44938aa1075a2c945748c2f19762c5c0a58dd11aba144c0cd90ea962f4f645fc4aa1a01a46340da492781de4a3415b8fc31fca1e3a409cfe3017642ac1bc8cc11b6610341f482d31fe64f3c36491ef27aa35bc15c82bf07aa0b8c1ab8d9b037606e405b81151ac22a844938b1707be204a6b0cd61164935be9c68d6ea79f3f8c1f4840d215636cc7f982d31982478c9c68cc516f21b4c6b84ff3a51a0adc7f985449b673f8c05d8db305b54efe09881bca5df176c57c50d788064bba05dd0d701763f8c79980b718c22ba49bad3d31945435e05d923f23c60fdc206843305aa0b5c1fb839924463ccc95790d6a40f10348f84fcd87ba481a5f3c7010eb90e7e8738fcd09fd02ee05d8fe3073e4e349ba4aa197ce2a829c6d3cf15d14dd616a82d11fc633046308ae91946331480a9374a70f1c64988c7410c4a27ba8d5c5d523551f3601887cc9ae74eb46608c61198a4c44646439f9fc64efc1cf93ad270d1dbe2ea81ba873f0b5c855839f1fc64ccc7f1876e9adf35e46b787071ae542ae1f4938c8edf33046518bb30df21dba7ead0ab1faa19023b7ccc117f22de45748bb3198a10143b753bf9fc603ba115d2ed07a905be1f985db0456478a074c0e902dd36ce077933322a136c66d987071b61454676d9150a6bb17542a750e988320fdc78f935c9fc73f8c87493dca72b031c09681b4a1d34b1c7cf868b083217d49ca83f305a2430c58381d527ce4bb41ea80b121d14e567f193daa5db0d949df49bd87f626f27f1d2c71f3e1a2c20c85f507d24bb48618b070d9a41641cf939526523f8a82cd2c707d24bb420c85f503aa0d848618f9f277e0f5416582d7051a41640da53e783e63f8a9cec01127394f960ce81d4a7c717c43c940e98042006c074471f9e261c7c2dc53e1845e37429efc37d185d3f567ea802501d14f7636682dea7b71b3416e53d983ce2de29e9c3ff1b194d1678f9344a79717c491453c1881a0fac6b186590cae1de29dfc10d27331c8417953958d9a0b6a9a7d22302424d3c92c41a1844632bc03a81a0a723079c59241b78bb204b40db4ae782a22b9a8f8c39f23e14d7e1f9935ea71f0e1c63052d38baa0fcc06392d2a71317cc8165213a426) (ReplayFast.packedGroup 6 0x39441558d7688831e8c5174027872644ba00bc3e9002e176c96b80170bb6009c3d19210804f1104a278017802e18cc26c88eb0bb251cc31c862b0dda270c013801f004a25642f888e901d625e40b88993139a23ec71c48eb89b2144c22048e991d623bc47b88e9125f0f8c36994128137021c6754017803e18cc00b892f01361104a2c927f135924be2ea8f13128226d493f822d0c6613644e1801f004a0b54076824d125d26d64d68440928308b431984d91386007c01282d501da093c497c9b5139a51bc2f9892f1232267c9cf8940936b36b412a843f1c76386c6b688e71bcd26b626c851492f326b42bf89b492ef0e8491c46338882136431989c30a2651cc2ee89cd125e506c4e94633a4021e8c1cd8632926f095498b85f528d124963cb90aa8d630e94900463384aa10343c98b1709eb10343c744b1a34650f2220c4411ad241da220c4b128e612c483b86390c56110421e85ad09ea1bb480287a305aa330a258c4b10c6618ac4bb86b112ee099421e893712f23a8c21f8eb3096234f4245892492f318e494a89778c7218ac3778937096210fc21e8eb31d463b1c244892592ee249400b8025019a354a49bc4b112f24f5449b49798962512249bc92512ee1b544bc44b1887a10fc258843d087e512c25948f591ea16344d644d984aa1362484c503126e2422a41c5c50a32045c8eb545787fe341a48ec5e10bf923ee47d86d312394ffe1fe8422a00b18cc315843f003e005c21e9004a65b4ffc30150058d5a4cb26b4c43f087a40124cac5d51329095612a86390c6610fc38182c52186267ca3989190be21e2406e89b51aee35a42ad8d6ca00b515c2594255a88618e431987030546144c12a497f92e61e7c4e642559b5a25fc714843f1c32510c4e18dad0c6618ac21e84b30962515c356946f045a09542ac8de50d02019480254578c6618ac21f843d28ae12c2a3ed2cb1dda49ba9eac43f087a382470c84891c5543862e0947c934743842fe49939326161c9ea49939326268c06e858d1ad95206433889ea8ff1e749c5547d87ba5072a3dcda9084151a67809468a8f31bd42844b178be22c5aa3bc117105d51d63f585fca8e717647895471872610ca661c94128e24724497947128e6330c48c89cd273e267aa39d1c905b551c68f186390c564594377546f91ea161c4da493781b624da96bc02525ad3bc679388e5077a3bc29b2c0e326c951b62898e2ca6bb10f4221935ca8d70fdc0de54698c6618f43ae946788324942a32d1f90da2238443384d2a8c7106499751cd87ba473278cc3e11e324742a30c7c523a1517e2ed8f129fc73f8c471539387ba4e4aa06c2e90726101c1b64ced99da5032a2ec40d2415516e44d8ef523a15166319862b0d59515e04c86aca89718ac31982650d5950e628885cb2872183a8aec5eb0aed41de6d6897e9d37102c8ae4dad9b5a3a6ca25907728ae10fca2c84931c39516621f843d1c0d515e21e8487091a3832a29c5ad03713a6ea298e9b2896099471b5453a8a6122421e8e0aa8ab19ec88c5453887e386a74dc017003e121404f944a8e9f1d3c40444918922123c24c84951d3551462f885b89a5b121c2468d2c889f00f4227544f89da3ccaa25d44f28a2121c247843d091a512c6964d35892634d2a28d44f087a10fc24286330c56514469384930d5634d2a28d44f087a10fc24286330c56126424a86ab1d35513e21f843d289b382c70d848b19f134ce2f184031a65510e2e794429b5b10fca258daca0ef18ac3199076a8971214a24c6330c561aaaa23c4871a61507e202941ea88b10540ea54438bda3c4a824c68b2091510625786b2a13f0d6484f543f8c4a18bc377457180d615c285bcef31f6642dc842543d87c61b4c2e0876ca8770fa496a40378c9a00da6d6d43b1c511606572858115bd36866d08dad0abe38926d0c55d0ab636d26cad43d1b2a14c46d0543d8a6a14cc709543b9c56123470c50a5895a4292a1cc5ed0a2950de5928cc10d3231ca94bc03d089907d60fa860e9f4b01a494b4f2d8546439a2bec57d1e5a3e92a16c4a51cb500de01b942ca86b061c443543380b600b40c4808aa27b013489e4b5783ba2d5a109c80d0425452e026914aa097192424b904aa863303c1c18c389dcb3b9461c4835906a412aa17c6451e0950b62668fb4a29f125c8a7469d8c8a1a72a15c06b0086091c04f54298da23d1aa13c64909123ffaa12c3e90369508e18a9176a843197412d829903fd0b6621882d89f9319d47e4416f87fe0f64172841d02de20faa0fc0db283150761ff85e31bc54e7e071939ea8370f8c3698f46a833178c2e0879923b1504e2f18f469a43103c69048c981ba4792418c5ef08160752417c1431f060dfc64d472f80621934226444f8caa113a193c3ed11820c9a2abc0690082155a30dcf7b22690e3e19f838f105e1cbc779861a8e5f20c441788c91de6504a30ec61d0e5d505e033809ca69b096c14b934ca82b15647e85077895e41da7e8c6811fa1504e397861d2231504633c88a6a81f0bfc753540d9b9a377c1188cf0a81708bc6894fbb8ba21532227cfbb089d1de61f58778a81316f42ef923d280f422c2fe52e187b21b4c97054058286100c144530d87da0f4c9865403882a17d486181d5029e1b1aa00c3dd0da6471c68353ff8e1a230c44f53fd882e1e3a9fdc68708f5)) (q (ReplayFast.packedGroup 6 0x1fce1ef87f28cd72c1c33543bd877a271a277d0ed1b590ed61da84eea54b08dc9525377882e4ef274cc3ef1d3126f61ec89bca68317949a052e787c64b9a956c3e326ed15ce2fa857286270fd418951058be2020439f9242964317c49218790963351fc2dd842b29124414a47948b291251fc88287970b765214a4792110dba47242fc85bd0b322c9c58f83eb0ef610ac4e68b2115ee2c6406e939f115e2bec3a592aca91f51fc3cb91c905c14416a4491051db60b82a46c0b71b19522e2f883eb081a498a882d47f07d616eca42842b220a10342f89262a20b2c6459080dd0b0e492c88252638f46498c2205485a9165212974c3f71e361ba4065935f22b24ba2a45c5bd163e27e496f8b0b0f3e2c9aa44c5bf162952162df8b150b7a2c7c4fc92df290a521e098935ea90b51fc098944d016e5214585945715ed521642287d50f8a2c62a3fc5c1165151f6293854ea5eb0ff42cb859b0a12464c43a83b725e951ee9789058a64751ec2ff519ba33622622e6c7a10b99394e0f181e5120f10341ea40f3920e06fc0f08df1054618ec31a801d00461c0c0798e53055635e2483c2a30c7618d43818e530df23e7c483493d882e24f28cbc79b12dd24561ff9197121d10ae48a8f3308561e5c8f19413082e4cd24dfc37b05ca4d42215c9bf28260fdc8e1842b264551ce1fd85e11bc551be3cb86cca64718ec31691e322ca4c8c3774d118f4602ea4dfc3f7289d24562069412885710ac3d48417122a26fc79980b71a2151ae9b689349a2324f449ad44b01b63442481c93501b6240aa00d317058a4ada9ddc79b28013c5e1ca93ba884310841de8f16a8d3178c7c154638b8251faa2fc58d1ef951662e09324a89f106478f544d8bb651aaa25c5e31ced26a64e789510e5626a2182cdd7060a3922a24c8e111ca205442489f7077e107a4ccc9992899511e2238ea08f8b037407d4421a3a21f14210543b835a17a4a1d4b4396864c3aa21ce3f0ac236baa1dc4bf228150b62878612a8270fdc78f54118a1e3f72a01c0df1ad53e2e17e8fa7031a3e2a81dc83f0b2e40ea28fc51f084940f6172903c8a8b330c2a253d58d8e430a9ddc2151f254ec607e92470c014dc62488eaf288e349e6968d26a5174a2c0e3535d8ebe17143d55359882a3fd29a7c5e52263119c285473f84ea44c214fc73b053e1cfa9a2c5850c054c2e2df941ca5c705142c38288a5af041c0dc52d58bea518a956c70127f9468620a91a0a52f3bb47b152958cb23cf2947d24701f949fe2c385fea4c740143c8483187d2173c8c4883103712ce60eb8b071671497e2ef8f7ca4871d5c3a98640906320c484192e2a38f0f748e38422a4070fdc2ed81392485422e2bf85190bfa422c29e51d78bde22428dec0b71ea546862f78ff5002e075264dcc9b038d466e7758f628b9b17b42e68791200a1e4a883d1a11ec543ce2e79202a1bb0d74657509b805e08c402c928f2109025604a808f0051420e0558047002d41de0eb83c9037540862e685ef07ee06e48c492651fea07540558016a00b1a2c3be86bd04b9213e32a897f109e4a5a7ecd41907663d1a7bec5bd0bfd3d3628c85df0ac939662f18e590bf93d0e328843524fa07bc394869e9e271a3c15f909f04491d7668a875c9dbf012c58e84630cca1dfa76ec6bf015e132200bc0171dbd3b3e00b943a9a43005c6904ec7802e500a74cc0171d310cc600b83309b97005c6e54eb3802e4d12751c01726e10a9600b82a494c3005c5304e95802e4ec20aac01702a938be00b934e940f005c503480f802e203a6d6c01723351b1e00b86c69ad3005c74a4d53802e4372661c01726152cf600b93589673005c96a4b33802e46f258bc01724c5290600b925e947b005c7a649d3802e3f624e6c0171e85225e00b889684bb005c12e4641802e1902014c0170051270e21b9410936b19d402c864b047600bc4da90851386022c1bf90f322cd270e325829a936b19d4325823b2125053602b817d020605344bf461d8c8e187484349b1809a441a34ac2430d2926b612c942c933f420c8b04999933233d42438cf2933312542478e06932b17148eb4993808a11724bfc02f00ae022a4bcc1070332010495649738cde3df434e495986f626624a0c94112b22ccc3688b3892b31b643698bde92832f8c59e86d517fd19c63389096926f126458849198082242603488fb8332027247bc041213523d60cf80a291df0e24a3e48eb881a4eea31ec3d3079a0cb2221c1e7050910fe4fc8b0107122c2a012ca3d004910f6009902084ab005c72f8a06804b314c62c85831481005e00b9443138623ac12a40178c7a2464a2189c3002e00944bc813126b90096a2189c3004a110c21f85f10aee05047678eeb1132005c2f188eb087a46aca2f89b10c0118f649b80168c5721ec4324017802e18aca21897f138518ae3159443138518ae12a862b132a23d2315c2550c5623d409d935c8c570954315863d28de1d042f8945e84ab005c4b985f704aa24641ff924d133d23ae00b897e88430f641c484208f1b0f7480544d98bda1e3212ac25509b23e7a3e6c23b0f99136600b87a90bea517a012c01712e5007e2fa8440802f136400b801f004a3b7486148e9810e03f226cc255002e009400f80eb05a6136421f8edb0a2635ac71789091c31009e20380268c730e4c7c946339bde) (ReplayFast.packedGroup 6 0xcc6da818521023f1c4bf403383c200b4027810723ea0d7411186c700650be671f8035090a00b427590d91caa231495888ab28263ecc8388d76848f00b40c792b11bb619a41219101253e353c725802b285d031632280348153420c6a740a1845a3d8201ac02d009e3bf472a864701520be418180351a0602846ed802f226a3dec45680c5239e392c34e8e510f6e3ffc71280791f0d03160508ddb05f200b477e8e55015200d4681802f226a3dec45687fd11960bfc29787b70c39028601a8d03060607840168efd1caa0be40548647009e451c45b852f1ebe38fc7128499031e19cc4438f05149636d40158125026a01d46a78029018a3fea01ac303005a013c03580351bb619a48a38247040604d405040359c7e0c0c17c80a9005a3bf472a8695005a3bf472a9135006a163c6a746959ef622b44628038860737bc01682f90152013c71f8303093212346818e251c6601b493d8f071c96394434e88ab1de6215c47d8db486070be434b802d1dfa37bc33a8e550152191c0279087230622c46da837506062424681430386f200b45888e3f00fa063c13391451496451c6a78135052e3fea17cc02d1c060be46ed81cd84ae073217cce030d2a0be41258dee85f3380c4598695015200b477e8e550c8e335c66c867504c2340c01780591c7e459c10888ad115622c47bd8ef306ea03c40f7820f01160be4181840104d6061487248b38d2a098468187b7893238fa34ac6951a0602a449b8e3e8d2b23d401640a9805a08b40548e03039a376c11f82331a0609446f741cd8cd244f2054c22d005a013c120823d046e340c6ed8def223a19a48a381350405014633984ff1c4900ce07a8d76805b00cc7228da31c7e02a46818499005a38940e68e0309fe1edc6ed805122921a5472a8def0c8e08e445947b7806639140168e25039a380c27f8e3f0152340c24c8da30c9608fc3db88b31bdd1ede0198e450152340c11f802d1c4a07347018da31c7e062c24c887d0496068c4fa8645893a38ca27fc6750cde37bc72880790697092c7b041cd805a38940198e451c7e02a468184991b4609040e68ddb136a43d47c58def0cde0ce472882bf1e8907360198e451c7e02a46818241005a389424c8da30d2a37bc33a84ff06ea22c48188e4b254238ca016cda31c7e02a4681818b0066391424c802d08ca19cc02d81cd1c0606ac120943321ea1f1c1ba8f051bb63bcc7d988b10c86191c32284712052185c72a8e4b0ab236847c6929b0532090c6f7903f22f20ce437c81731ca21af479486ef0ee20d2a0e6c0331c8a19cc6d18e3f0152340c0c58499005a07346ed80512292395432385351e0a43fc11c8db51bde01d489241cd83164ac2054ce3f0152376c3db8e250066391433981cd0c96368c45d89731c063e9c42d88b10d4208cc6f786a51ca2429c719927b1c953e9e0198e450ce6011484090fd1b6925ce11e90f4917708b413090f51c051ede71f80a91bb607340198e451b461edc116824d04c237bc87b8e028f6f38fc0548ddb006639140e684a1162208cc255cf5f1bdd073602280331c8a368c242848d1c4a38cc036927b1e0e392c04f8e51045a098470189731f4d02a671f80331c8a02a424681cc815338fc05481cd9c4a26b471940a99c6600cc72286730cd209648808d4f008a368c25593792856027c6bb8def00d207748468db480bf03b40e6931280733d7c7124033807235dc32d8da31c7e509c68188cf008a12b413288bb1c4a394421b805f0cf2140c71988d124ea353c6f7809f006602a40ee80691b6a368408187b6a84f00e4899cd77221303d46a788d11c6543e63449033a21238ca77fcd77269a03d46a740399b4600e4007806700e601c46818e251bde00b48778ddb04b644441598e3f287a123c77f8fc71fa100e601c8ddb1c66096c25486b29dff48147018eff265100e66d1803920ba37ba01cc0391c4a44a47194039a1ba340c01c8e3311a2353c87c9033091e38fa819c23100b2022c89387c71c9640cc008911aa1f3062c71f50efa1ba340c118802f00de01cc6da8e25250e38fa86ec06704ca43ba84ec2411a053e960c0831f895638ca0c0ce3f045a121470a91331c4a19cc0528def0d4a39440c08e03047a376c2708e4b214e22b44558f3b1f66212c8408da31f4a36d20c0c6a51ca219cc0c080411b46212c4268fb3210241c46da8d77057a43720c0d09d21fa05ec0cf8db5110e14cc6d140a58ce608b411982371bb6380c02184e1014a43f47258e551b6a14c4840888710b2060479d8da3006e0c7c6a7829721f144ce2528e32a21f25e484bc673284e425c4558da31f663e948408db492f319241308259049a380c6ed8def2306443c8998db51b4625e4456543d80de01cc6d05413831606146d190831b694fe62e384bf0b554f9e05784df08f9138e2f8852309c646aa9c5c3f727cd20d60188834a2d700c424a916aa2db12548b640138026003c0ba511d808644723b6c3e30f364cf43b6503b87fe1e6c683903b27753fc62f88ff0a54b1c9c46c938a9b5336a4683518380c24a927a6c57f1e9923be1ec88ee9a5b123c6964ff182be3fc234ec66f0d3940862f191829f4b01047d24639a82640822b8c4070c7109461288570a297066c8a553bd84ca5102851c5d727f13b762728edc9e0f12948514dad8f3250f24e3c4011e0d))) (q (q (ReplayFast.packedGroup 6 0x267c3288e550642508201dc0071bde394433d8e3f006a380c02c802b1c2a00c432a899f04c6368c719803b1a9e03d46bb912920b638949438db50336029c13c8fb10fee3ecc05440a780de0b6c17082a3058210b410783d5101606bc42d941480770a7402382e109da0b6c7f3840926a6033201ac0071bde00ac70a8031006a00ec4058375048d00d601a8ddb00563854242848b1c4a1a1c948403b800e37bc0158e15006200ec053885481533f442ac90bc807700ec71280a91b6a01dc7bc8e32815300d46ed80071bde08d402c802b1c2a0cfc88c820b0cf60a8c72890471c9600dc9a68d4e8077001c6f7802b1c2a00c401d885d014f1f3c123405f80de017c074403b800e37bc11a903f06760ce48bc82a3115236d401a8ddb1fa23f4c2ac803b1c96411c319931720e900ee2f280590056385401881dd19ae3364326872f1f6a14642e184bf007622343e487bd240a159a01dc4bf0bca36d40ef802b1c2a10d466b8cd90a3211242e1888d0f7a159c01d8da30206013424180a701c2005c6bb4035800e37bc11a8059005638540188cd719b2195401a80a90f921f1c79d8f7b1de63ecc89b92ab24fa07bc89a85c305ee0bec7198105225238948bc903f1fa23f4c135833d023b14642f284bf1071041672a865904f200ac70a913709964aac7d98ef3000e37bc32a81dd086a335c66c8d77018a4144725803704fa1b2c6a789871ef2389434091791fa2229c153851910761c5a081c51d020a4b12062cdef1ca218cc89540a9800e37bc0158e15006a00c412340398ffe214c8789136806b00ac70a802d892a38fa003c24f005638540168da30066340c0548ddb20ba35dc02a80071c0644b43e640078152376c01a80331a0600b46d180070072094c6da88511c7e395408187e1023902a60198d0320ba3bfa01ac0331a0600b46d1818902fa380c0038db480674ef4719402d9c6600b4344802b1c2a03146818033094638fc7128da100b6001c5b88e03006a45b47cc8e54806738fc0628d030056385401685590902389424586892512392c0f08da1000e01d45b88e03136200cc01a818f1bb635dc89380a8818b00b42ac84af094e38fc2ab8da0805b00b471980c51a0612bc12840c5805638540038db5007221447b882531c7e395424a81850a62164a01cc02b1c2a094c71f90451ca900b601686b28067380c01a80390d1200ac70a803109160afc9488e510d5e376c838865910b2186c72a402d805a38942518e32805b00b46818e030d12119401993f524e22dc41128d771b6a493c0c181a90af628544f280e314ad00ce82e80331aed00d611d8ddb009a444415982bb062a2302019c02d1a06016c2428e030056385471f803308da216442e8f3b0f9e41148d78e5522b2376a019c503057e3942016c8f7095e38ca015c02b1a0600d4722802d20a637ba016c02d006a391471f802b1a0612b40198e25040e019434080c50aae36d46d090dd214a35dc72886330146140c0cf84731c06217419f8212818b00d4722802b04ca340a01ac03500560c7c68140338056340c46784a1006a3912015c0331c8a09146da802b1c4a01dc7c2402b805a00cc72281cd1bb644fc701804f048a36d41248def046a041c71f818f03be123c12d8d7700de420c00b8d4f016600ac8a2917f0f8e1564779903f067205e40e78543018a451a12dc1cd1bb600cc722802d009e09146da82491bde38fc247913f1c0608d44738e510d06096c8194245805a00cc7228e3f039a376c89f8e03048a38942788def136201c477f4245805a00cc72281cd1bb644fc71f8e03031e196c027849f2276448477e84611bde39542978235071e0bd476d8ffa839b00cc72281cd1c4a127c89d8def048a43bc7bb42459aee00cc8848e44839b00cc72281cd045a08c487c8dee839b00cc72281cd1bde417489941cd805a00cc7228e3f091e0734017865b009e4a1c3408db51c662344254911b09b6353c2308e4b0a86193c0f6827f224e1fdc84d817b1de60ce407a91791aee0a8c0e780e8839b00b40198e450cb6013c22f80c5895238ca019c02d006a12140e68def018a389433982f921b2395471f80331bb608fc95888c5031e06144558e031b6a3ecc03a835d25023d92019c02d05f200d471f81cd1bde03147128673090a19a4019824522aa01d4701852f286a36d217cce33006a121401684eb09d238fc6a78e4b05f2376c11f912702f606141818db485f3139c275803508a611440e68def00fa00b40278033048a006c03a81a91e11073601a8485005a19d411c82f9039a1f243e38f7b1f660d2c2288e33093a13ac2748e3f1c4a353c725908103da36d48a58dda869707341ba88b1047200d4242802d21b239543239166839b016411c8035090a00b40e68ddb0c9600bc045817b1c66127471f8e25030a36d4083830321b2395446288ab10063bcc7d9806f21ce2c4c8144303820e013c22884eb09ce3c220e6c2f9039a00b217cc239006a121470189b51bb60c0c17c8d4f052e3fec71984eb25e24552181c675006a121401683751162421c72a90d91db60caa17cc02b090a091e9028e3e848b091489e4033805a013c0198241047e380c8928dda8067031471280331ca20d2c70182471c7d00ce0628e250ce6078403e8035090a1a5c016804f1c7e12e41238e03049644946ed82f91a9e) (ReplayFast.packedGroup 6 0x10ac00a80230c5a18ec76d86eb005a02dc1f98797006a0f74a278f1f07f2108c42088451dea1f548fc890301f500d600a83f3082e3c7a011c039002a465c1f980f3127a3c7a00ac039085600544b7879b006a18b431d86ed1c99005601c842b0f520054495401d8b8a4c9200ac03905ba10ac316863b0dda00540f1801d0c7e008c36984170bda3a8c3a0803b2026353405f8e49002a00744d4898b02621d24478809d12f6022467e403b8c5a00e431f842b03c6008c16e8417003a0054751874103ca18d46a986d30c761bb40ef81b11b3e0c144a8403987d2394a01ac6d3125500b60f181df07e60a82015d06b161d001e2eb877e8007000c722802b1c2a001c2498e3e800f00d4003802b000612dc01640078056385401a8d030062001c0018e451c7e00e433686750cde13fc6f78e511c060afc03c82272532063c7a28f490486392c92e8ddb251a35dc02a914f0f920dd479d8f7b11624a8c93e86d50c2d00e60158e15000e000c7228649212638fc0018e45000e00ac70a80351a0600c42be8e55007635dc039804300a2353c8a2817b031e06140c58e031b6a368c01c832310fa041c6f790e7210a0a8c19c80ed01de3d9400881cf0ade499c09f4051806a340c0018e450a8e3fac7968dee808700ac70a8007000642fc722403b9c7e000c72280070056385401a8d03006215f472a86490076412c297829b006a340c00380031c8a00ac70a80552056368c07a914f1a9e05ec0c78185008e380c81a8db48077001c0018e45005638543248f2e806f514c0ea4035800639140158e15000e00b471984a51c7e443c7124007800e392c01a80371a0500d601a8def045a000c7228241047e380c0218dda806f00b40018fa51c8900d60018e45047208cc68184e11bb5001e016802b000639140038def047200d2003c02d0056000c72280071bb608fc01ac1811a05001e0168035045a00ac70a80031c8a19240038f611ca219bc38291250092353c86a8036806b000c7228e031f4a4272003c22d000639140158e150032003c038806b00f235dc6818e250482380c8918035052e0a2c6a78f13000e00da01ad12303fa080418786250c4e3dcc1128277213d00b60158e1500063914324802d1a0600c401d822d048208e411f8e031bde376c01a80431c96014434d88ad1e764a8c01b84cb1a9e012414b89872249014611680031c8a090470182391bde08fc6ed80431c961c243828e571ca2028415f91b9001e0b641a983592246447a021c663053247ec0ff8011001e0c6c18782291ee618bc13b909f044500ee7198043005638540018e450c923ffc350803b1c49010e0168d03005638540018e45006222b479d90f1254500ee0018e450cea12aa01cc05900ae37bc43e8db4806b000c0288e44805b00e401a8e25005a37bc1268e3f0006391401590971c2900e671f802d1bde000c72280391bb608f470182511b4600d4712867300563854425884d1f6642046da819d0f6100e6016942b1bdd00d6255802d805a376c0018e45006a08b40158e151cb638940528e3e806b00b46ed803509c2392a01ac02d1bb6010c0018e45005638547198259135a028c9bc8e25013e35dc01a8f3b006e353c14b898721da07f201ac065100a21648bc80df205100b60018e45046600b44568034805b00b4712802b1c2a00f40018e4504663cec7bd92a301e2132c13c803911563bcc01d8e4b287e38cc1038f07066e35dc02e80c48077000c722823300563854324803d1ef607bc0788f3b25564a8c33a81dd00fa10d434f84cd1e86146c17393a70e2d00e60018e45006b00ac70a864922cd00ce31b86ee805b000c72282330056385401689791c7d00b6032802b1c2a00f40018e45046601f466b8cd91c6600b48148fd1006620148bc82a305b600e495340338bca00f43248f3b1ef64a8c95580f1097e170c28c844b274e16aa016c03d0466216442e8f7b101a03c48bc82792195001e86d8e508007000c0198d02800700ac70a802d006a380c0038def0056385471f80030076368c053825f1bb5029e02c86550462267a01dc0031c7e00d470180071bde44fc6ed8263014e00ec8688e4a814f098c834403b846200ac70a865500b200c472a8531208a45ac1aa884d10aa05ec0c2827904fe3bcc3dc8db51a9e07bc083804705ea04fc16d81b103660a8c16182b90a9a082c1ea8525067245da001ce3f006a380c0038def00b200ac70a803b1c96000c053913f0c5a19646ed8e55046214c4822916b06aa21340c2827f1de636d46a790830189029e728803b1c961ae40158e150c9a001c6f7867b1c7e00d470180590062077421a8cd719b2000c89f8ddb0462029c72a8531208a45ac1aa884d10aa061477988a70f72083c842871503de0aa4982882b2079029e0038def006a380c001913f1bb608c4131803b1c9600ac70a864d00b232841918263068a1d142978549106a05ec1d884312421000e0038def1c7e00ac70a803b1c9619346d19161109a3ecc02c899f0462376c9a68d4f01ea35dc71991291c4a3f44a1e88510fc200d4701826300060acc008931701d5000e0158e151c7e062c29982f5000500ee71f80351c06001c6f7802b1c2a00ec1188ddb227e50846d182f5064214cc0c58e550a6e21443f08002807738fc01a8e03000e37bc02c802b1c2a00ec6ed913f1b46)) (q (ReplayFast.packedGroup 6 0x10dc21d85650f7a227430145ab8b821e742ff45a18bea0052298c4370876177c2b287bd113a22143f487f5035a14c40e383c3095e16ec0e383f9038a03744b190b507d204540c9837926aa180a2abc75f0aad164e0c090668b1f0fa4205824c8afb0fdc2ed8edf289a013c86c84630cc24e2a070c40b01c242d22b5c0b709a2218c83143cf879e15ac4e889170afa163c28685638f32272a286cf9f0dea4b1c3a58253087610dc21c89970bca158c44187bf26ce14322c7d2c7086e40e40418e268afb17143af843b08721e5c2a2857d19aa177c871457d84a6253412982088ae7094c4e0456b8ad616f42ef8435087615cc91f8727280e14e22b9c5bd07ee176c2978435087610e43cb8f7d1132226c43c853b0a72045439381bd27162c7466e8cdb106d15ae12989110abf40e422fcf33244609dc86143cf84a610ec21c81ad0a62179c0a283cf08be22143de87f5038e0f0c44685bd12d234444e24549886a10ec21c854884a743cc3d282528ab710ec21b84390bca141492985628aaf171c25745498b861344315853a89af101426b425384a625c2257c43b086e12ba2a3c36b0d55146e861916f0ae513fe30887a12441126e2719232885b0fc421641f58b9607d4306444ba2de15ea129c5470a92094c4ad84190bde112c92e897d133a23cc4d985e50935094e4e584ff04a61e5c3cd85ef0a36172c307451b8896146c4c7425389fe26342f7854908322c1c2ad88450aae0f5c1ee83d904a607844aa455ba186033c22587d512fa2374479455787f6152420f838311e51526225843b086e10e42a385ef1e0225f44ad899d07f6430c81c9467019e05044d985e5268221c443a87bd109215ac3a592c723861e5c7c789d08a8f245c2a3899c893710ec21b84390b12126c42f8f3f10e6141c97d856489ff13fc4e544839236120c4d0454787fe120a12ac3f31ea603040dc80c704a9151621a843b23a21cac7e0448381ba120a29bc74b0ac5126e21a84370112126a299d1170a7514c62f383cf10024b2a28ec6d10f36171c8e344ff89fe132c225851b8a22184226bc0e3090512d620b8252894f0f743cd86f91aad112e4e5844b09ae12d4287898d094e13fe26789d089e3173c1f98f5309df09dc0dc44cf87ba171c3cd84ce89db0674274c455246d138613182610975135e48b84190c71133e21a84390da247148fc44cd85d20e5c8d644b588963f7448b44af867621fc2b244ada3c21b64255c8e110ce135a253c9710492112c48b44a587ee094a241c437087217a47b481c88897470c225445f8bce06b421d84390b064d7422f4481835a10ec21c85ab0fea071a239c9a70276253a236c3dd24dd117e43f83ce8897274422f844b0bda1182225c44b08da483c4b0446d8ebe06b421a843b0872171c41b8861099e134436880b7231625aa22fc9d10ebe06b421d83ff08be50b4236879b133626242f493f90fea4c3a236c613086a10dc713849d1c2d117e1ff89d107ba1e5c22f85dd0bd211844c0899b1a4a47e222fc79713a20f742f6846108be171c97f898088bf0f743af81ad087610e441b88d908bd11862e58f5488bf272c8fc898c88a71d6c2bd444b8bd22672224c3f7085b104c129442ba33222321e7c43b086e05142b2438f8be646a20cbc0870716065a1b4c3e51f9d0d761ae80df01b62b521aecba701ba2a5a1acc655092a20d21aac0df07fa178497a8de31da60edc8f5889886a707740ec4291a17604ec1f793b905220cb21a5c29101990d1e451843e867b1e6c7ad410b89b6042c7c8433b887210ec3d5431f8b1a47444ca88e30b4221a4a2f431b86360dfc1c18bcc863728a41bd8a44861f2fe4658872b1989019603284870cfa40dc95543058bde07f40ea411d8d021954018884f12fe1f243e38f3b1ef63bcc7d9913724fa07bc81f917908e211bc2e183df04d60b941a3811c86072bb406e8ca680871e7402142fb87fa378a17cc0bf04d6205c97342f787ee4f6a00ac40d07d6175c00a42e78abe156c6de42d984122f42161c029027e03043b742c18b8a0df4159c2e523b90aa61e78f22854f36f46e1855b1b810a96033817d059903c632f86bf01e1005600a926285370054a454299802a2c8213ec015220909de00a908284bf00542a24095802a025212ec0152485096e00a900484ab00548d04253802a1732128c01527a9093600a8b38849300544184247802a095200bc015002d091600a8ece847f00546904239802a3b1a11ac0151d3108a600a8dca844f005425a4225802a1c7a111c0150549084e00a8a6083ff005497741fd802a3a520aac01502a9079600a8e2e83c7005450341e1802a203a0efc01509dd077600a86c6839f005466141cd802a2be20d7c0151371067600a8b16831300545204181802a28f20bec0151665041600a89cc8207005444b40f3802a0972078c0150c8100a600a802881d30da43bd40e18b5a0752062c41d1dda3e0a054d2971eb5029e37c80e325ea4792052cf831dda3b2a050c6ef2715027e1ec891480e30f743ce806b8b8201663698ef880af3b2c0a189ba80a31e7487040438bc61fe201dc5c11da500e62f4803581ba3f32016c5c123464742011c3ed1a2900564e480150856273a00ac015007210ac31d86350c5a18fc1f98edb0dd6008c4af86d11e3e513c20b88ff1faa24cc06d8d708047) (ReplayFast.packedGroup 6 0x1e7409885c10aae3b441e49233131a06dc06184510ab624342fa815503a9156e2c2897c8aaf1d7c21a843b087233442a988372549152e4d9857f1355135e08a872b0a7d120e92b8159025e47f43e581a3015602544be41d38be6148c094813903a6499c0ce802908ee0e3a0e9c5f30a4617540e9907720fe0672215cf3904ee42d21e7c5d51dad0eee0278efd239e4e2a126cb1d271506ce2b981b3049a0f3c4e885db053625c421589ab0abe245c4e583ff0bc616f43cf854b0776378a215c42b0abe245a215c5db0be2154414d89710bc6135c80c88f30aae256c60386f5133a10ac24145578bc6029226bc5db053625c41ff85e30aa217c439d87310e6e254c1ec84d7180e256c1bd928b0286477c47944d783c624fc26b899c8aa3175414d86168a93138c2a2c131289914ce0ce93888a1b17cc74d840b1e66488c279c27703a904ee2ed85230e7604ec2a843cf836626ca126c24d13650cee2f088a0849b15cc12685e30ebe17040d6833a849b15cc1e785f10b8210d421c8971122e0fa4206824d160e26ac279895303c226342b186031136272c43191c089e70bd4279879720b10f3e2b985c10f3a245ca3388f3079e254c28685cc879f0f3c1bc838312b614c620c875b26310f3e3ce83cf0a1b17844ce450797123ce2257c5e1132112ae2958163024e42c2241c43708721412215c86d0c050ee62f08506876b1e7c30141b38ae60ed41dc81b30856488c2ef84350876045409884af0c56260a215c3b5077206cc911811502623ccc05b8549135506ce2b581b3085615cc2ef8545086a10e42418961095606b428685fb1142226c491886307e64864268450d92021e5c2ab874b1f3e258c37a855a8957177c3af833b8676418a241c5df0ebe10ec21c861c88e710d421c84ab11a910ae2b981b3284a4b7c2b585450ebe10ac2a2875f08e6177c21d8439090616ac4824483a16a16b421b843901c2102c0eb8141019e49544c044738bbe509405b875f086a10ec21b843909a22184432886310e620dc43d889b1e9a06b429c85fb02821c9c395879701c245d447e442b8bbe02dc21a843b086e10e44c184d110c221cc41b8565035a050429841b38ad615143af8435087610e408a8131025e10ac29980b70366120c2ef850d130613444308863106e226c0d685fb08e6242a286c4830bbe106c316448384a626942a48984885704bc0988253090626944a684f30f2e143448881ad0bce10aa241c131025e04542a2875f087610e42ef84830bba259430ec79d19aa438a2eec5df086a10ec21b853b10ee21e4439889b1b361d2c2fd85578f2e1e7496389008a6704bc09881150ad61d7c1298557130a260c4a485df09e614cc3cb81ad20b224122abc12f0262094c2ab89a5129a13cc3cb80ba8aaf3cdc2d685450ebe10ec21c85df0aae245c2d5c1ad1345155e129840b03aa05042ab851319bd15ae12984350876263c4e285df0b7e15ac08a81310c5626ba2b5c253138a16fc2ef8435087215ac2fe889b10c6134405f893107e606d22b5c253138a16fc2ef8435087215aa2a2c2530b82171c4c244af84a612bc4d285c3130912b621a8439120223e4482879d095912be2de85bf130510ae12989a508562532241c1ad0ebe17042ee861c87730ed41dc85730bbe12bc2a285ab090517763ce854a8b5706b421c843b0b821d7c3d5889b25be16ac871879912d5120e2a281bf095e4b7c4ba83ff0905151625785dd0a8a246a2eec4af25be15cc2ef854512020f743174545836e18cc91944af8ae6177c25785dd0bb2151448590ed036e252c1f0862f12ca3cdc319c0c302aa40e2317c5c10ebe10ec21c879d21c60f047ce45458ae6177c25785dd0bbe176476d90ed0a8a18b62e0862d19aa10aa316c4350876251485a81150c57501c29d45458b821d7c21d84390f3a16ac2a290e3114a24841e088491a0d177648d89af21da16f476d81b712aa24c41ef85dd12ba18ac4ba83fb06f63e745368797107e106411c881b1052271c4a1462b836e16f42ec8435087610dc21c90b51e6e045406189a10a76055443b90b31e7e033c28345dd8b7a10dc21c92591342033c2ee8506895f15cc4e881ad0bbe17643af85c1095e052c876843908761d7c2e087ab113616ac2ff87970c3a0fa48c290b512ae0454299461d92ca10ac4a2461b882a07740e844f38b8a1512215c75f086a10ec21c85c50e5610aa1dcc3b504a60ee43cb80bb0bbe13cc30bc9710f3e272a279c79723c610d496f92231e6604542798cd119a614cc4d543b9876a10d421d83b925be488c08a85730bbe26ac2de853b10f23eda299c435087610e42de85328773094c4e08971076a477c2ef83b9087610e41e083c307f60ffc1fe90e30b7a255c48581e512710ee62ef843b0872180c44c88a51092108c1dd83b9106e16f44d543b5876a23ca2eec86d0bf9152e21d8439035a438a1e7c5c107ba152a1dac3cf076917361ec83890a9710ec21c932307820f0c871453181c2242a1e7c141028a40e448b43b58ae60f3c2e683b50a62245c239c79728f626aa1dac5cd079e11cc2b9434d876a0d32239c797086a17749118473247e25942a58e0a88e710dc21d85df0aca22143f49223022a064c3cf838908e5177621b843b0bbe15943de889d0bba16ac4e845dd8bbe25d43af85c119aa12ba2e6c5730bbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x355c38683b707663b82337c00b241e3172334c3e32629198632b85468ca3455c3d790128bbb036c07d87d10fa63bac431919d1ced13be1f780aa883b1be406f87ba876b4c5c36493028017002c65d42eb87ba0ff420e88410ebe4eec369826b25c2167c3f9400b801629a20d7c58b14bd01c61fd8b86801732fc17581af197a1e742e093bb001601c46d686d3077e0e341c488e111c62054461886913ee2a1c38883b5017a192c0f7866f0b223dfa0d7ccbf05d6177465e84ef16ea19842e083dd0f3a06bc76d879d18f619445ed41af91b606bc609947318f519861ee94290c9b178464f44ef8f3a0f742e0864d09de2cb41aa8b6289df17041ee879d09de1932328c03b07124faa277c4ef1db62e741aa8c7a8c9b32745d785e105f513be3ce85c10da2471c1fe8bb085d713bc62e41af882a4c0413683f32686008c1ea85f501964d7c2ec82c71a2e508c17581dd0542131426192b70dce3acc03a81ae8c9307749b043558f3e1be41aa42b1a7020ac2323c3fd04d64b9492246458f321e7462d464180263aca277c4ef197518fe3a18e3c89df17742fa83e92186163c81c93d91c52144c79c85d909dd01ae1f1806a8c771784a0d4639897a1422319d3430eb9177665d8cbf15ca18cc2ee463587064cc2319c5c10f3a232464f45dd8bba3172317c5e115a118ae1fd8aac8c3f2e44a0f8c5a80870f7402145dd9976187c57282d30bc632fc2ee8cbf05aa18ac65e46219b1a327a30fccbf0b822b942f1861f07d218bc5d787990c42180476d889911362e747758ef50da250a47c1876707c22e1c3938b8107260ba46c58d148c5f178c2e0862da8963bac44c86190c0118ae2f185c10f32506c3008af516c6227c04390408c43178ca0f941b1659187e50a941f14cd187665e941f176118663cc8cbc8c2f050c72c409b81b6101404d45f98076327a2eeca052836299a2e6ca8528362b8a2d5c41907d6007c3d192770596417c963457385d226da2b5d3610051159608a830c860b009c7ae85708157173c8c481b9008e104418280ab1fe9158e91182771e65156e53e91fd015605522abc5e90df2038c7b18f67234d154686b8f828a970f9c68a8393039e07ec39a453f8f4643a2197c1fb065d14d620280e3283111e61b58479096d14ce0778d7889e70b4497444ed82524f0a1a2c5250689126e348849a89d3130c26284d784ba14ca267c75b004d12be2f885230ba61ddc3be873707920a643618792895b0fac111449f8ba604143bb449b9e92020c241c073256d12062e9877b0eee0f2c37186dd039e097c46b81e288b70fac3d1877a887714a439242538d7e1df2002c253000a270221cc7a9017510d620585f309e63a6a1ddc38907fe2d0a0ecc5f3033a07620d9cf15137d04de0f886ac823313ac2be40058366001408c89d10a9604dca338917133a17842ed829b036604640d683bb0f2e25c44d585bd11910eee79991e3163a1b2491f8727016e488c08a8435087610e46698e170bf220dc8a08e0910ee48844c18435087616f429f424d87ee0eec22d824d289911b60ae846c88e7023c236cf33086f030c064802884b71e0412d41f18cb2195c9c541d39da20f2492841198366001408c91df13a1061e2ea8169033a060427440eda56e0e3c03980b303ba03b208cc5d525e223cc2c8858713a225f44a989b324463ccc29185f1053615440e985b912e2245c05783d90712178c1ff8181251611dc0a091a8800b06cc0028137030e23cc2ea85910b0e25f44b889b30232148c2f889172072430c0e9926709d9061e09b85d50b821d7c21d84391e6e42d447985910b0e25f44d9852303a617c42dc8917015e06b42f181810f5611dc3f691a91f0605b44ad413791e616344d541198f3a17043af843b087206b42f183ff106e120441f818708d9002e369876c80131e741ee85c11de2518a002c1b3000a126c4d58f5125be48cc05b89710b821e7423986d9125900160d9849b099614bc002854b0012002c4a9946707c2245c2f194291395002e297812f1b2a45544bb8970801306cc297854b0b16126c26585c10ebe10d421d8439026e0fbc8fe8483016e00240058cd1095e20da005c04b1fc100262e084350872218426840058b821e740028115025e254c21a843b0e5647447df853e800b06cc24d84cf0f3a0f742bf858b0a5e132c0bd85c10ec610d40058005087607c446f88e111ca21ec4338849093e14fc004811905ea04dc70991551bb20bf421241378ec61d0a004c621086a187c30c87dd0fbe2334456874d0d36000c0048719026e4a5470641378cca118c09b8746801310d421b8e231c260024721449f8b16170421a843708721c9c39585351b2a365c2688d99016e12748fe894683e314bc26580050c3e186421b91e10ed6474439385351b2a365c8aa8d9103e23dec456869b1b3a002624f80088937126c4d5849b095a1e742e0875f087610e42a5898d28ce43b448b8953035a178c3ed44ad8a96519c25684af8bc6245a256c97128ce26ac2e0875f086a10ec21c8917131a06b42ec90ed106e42d44a9887709ad126e7a892df2466126c4b0892309c6259c2ef941b12d5126e76883d7026217043af843b08721e7424d81ad0bc60ffc2408837028220fc73481a4893748cc05b8ed107924b7c7a885c1095e494424d84ac895f155c2ef84ae8aaf) (ReplayFast.packedGroup 6 0x1ec23dcc8c919551ede76a86008f6b23245d447b1a8962e5a3d7cedb0f6105b618d87ae82cb05b40b280288f6317dc3bb47af946e0e245e047ab986a0e0c53b44fb9e6213ea3bfcbcd18d21cac62a47778f524c6a3b7c6911e651d9e3b391aa8edb16bc88a43cfa46e3fe41e74767a376406227dc2e906ed13de28a84f7257e13ea3a6d28f0c050676060819c86a710541a9431f822e0c7a3a0c603248e03fa23dc47b21321d023a3c4571f750676063819c8e83423c09f4021804214ac8c8472f81821b0a392c3d912b11b0e0ae86c28d23030434847218dca1d1238fcc970b1a296a38bc5bf18851c562de85bf19051bb60368f4a8dd716f42df8ac68dcf516c30046c795be1cac55246c382a600a2360caef0f322bb235fc15302420692357c9d307a902560148095245516c63958a6486c70df44fc4293818202d42d88ed88213178c3e1944a820703bc6b540e980e2117c3108103247e176c908865f25be3c343a2871924460fac8c292af1e6e042420480e9057213d2084c293120d00ce9579177271618a401941038d7e0d8c22f862100e20fac9098833075a0b6c2ed9211247e197c9118f370206042497c86dd1c52097c357873103c51afe03886210bb6117c908923f1e6e488c1f5881d255e0fac2068c8a88bf18843d1807086c701c48b280710c42176c79b845f0f4e0b4c1b18cba88f7006c007813e86c702dc572893517610cae3a58550821301c42ed862108b60cac20487a32422197c05d83eb21b2144ca1f86ef1ba21bfc3608fcb09ea0c64084915b06ca0d8c8b18339059e0b5409c8d63215231c423d93791d3e3afc7378d0b26e233a432a82108d5f4f6465d46a1842a0e747cd469f81ba147a34ec7a122c9134ea4084d28d2b1bd412f4693a7b23902348c0c700511a0e3ea891e8c433174038845f1e6602dc57283ff0c4113b629384ec8cef4adc9b081fc850f0f6c2df80bf0daa19dc96c85a309aa21ac4248819050d19de1ed889b114a20444248287850e0efc683466f822e064a143c0bf0daa0a1a332c6f91ff918f6043838b032917361ca81f305d2345431e91cb274209bc093802888bf17d420c807108be075227cc6f9234d13460778d7488bb0d8c390869286eb105413683f30cea00dc30d81dd02aa13e40eb4037829e048401b407180e232fa0efc5cb0c0e16e20c8c665247501c6038920f00e206440ef837518ba32f464f803915c90dd662e8239036e322433b8c9f23a609545ba42b1888e13420efc2dd00e2064491385cf02f609e433a8edb1ea205f476c874303be014c16f9335052e08b40468e491bb23404327802f1f621ffc1ba808b090a117470984951c7901c6038841b0561077e2e68bf680e332ec0388c5d0d42077a038d0c100e1077e3ce83dd03be108a038ccbb18ba0644038866e8bf310646d240718f3a0f742fa8f010bf20ff4038467587e64e52337c3dd0f3a1a44211883f1dd6211c434803b15a2512c5d145f98846211c434879d0bf119161d282da8c5f10dc79c43b38c3e0bca158c2b1076631722e6c72b19590ece65d82d30c8a0ecc79c80b70b9a18662f1862e8b9b18642e085cd0c02227c3ea87c5193d0ece16983b28c8b06441d985d91e7206dc85a80c30242055430d43b38de2144c71683b3190e1b645b9461d9da61fac9d7455b8b82180444091e085630ac462e855b0c3918b63a584f48ab7102c18bc5f50a0d0a566768645062d0a2e145829507a90be62d6934685630ac465c8c5b175e321c2e082f915c6178c31642f9975e0be45b983e70ab6064217cd36705f10ac60c882b10cde1876572861d197519be0c885a70a2638d4217855b0765191632e876487671bc41d98e2c8ab740e40a7840b0bea2c1c8618b6b069a156c4e98b8907aa50948bb8637a732187e31886370e064c5a2d3c7970f3202ea234c12f03490ece36886d316b50d3609680c728490ac63af8c59172230fc30f8645242e2adc5a684190bea0fcc7a88f0103ae07546288c05019e156c20083b3178e1bd41f091d105ca4c5ca1488e525da169c234883a83870d340e1874b0fe23bac26c881f107e1bd4158434d87fe0e0c0a181c30fe21fbc775881f105a20fc1a6405787fe015a0c8ccbf14d219bc33b866f03220f7435781df907e3bac57283ff15ca4c3c64f419180161a5434e86750cde2dd42f785cb03be224481c81410d06058421b9013022a1a7c212884306ce064404481f48d0740e444881df082a106c33581750d060eac0838a711dba37f43698cbc8d2b19bc33b869d0cde1a5464446af8d42108a34fc38917ed1a7676d869c8407105c13682d126be032c1f9869f054218a49a1804d04051a7e1f980cb26be0f54a1182a08d3b19d4337800b0d3a17b434f87970f3648a46438c9d15c61bd406e85e9097e0ffc95c469f8d3e1a861ff8ae48d3f0f74211883f10823bac77a869f23f21a82315c3ff0c551a8663d930f15911a7e64e930f15c51a76005867504ab173c12a46758cea1eb433746759db619d2193d30d064d19de3cd8cbc800b001433b400d800a0032311c0050c451a6e00287b48d2b4bdc5ba4683870630aa33ac66f0836002c16e8675197a1a0c348c3ff07fa2a4a33accbd0cea1a0e1ee879b0846210477a91f9191119d61fe83fb170e02ae1f980aa8ce7037c37c83b2876f1b4426a43b38da2)) (q (ReplayFast.packedGroup 6 0x2df43688e38910f2ee48f08b2e910b485c56c48839412478453a48818da21b54506487f8da21b54545487d8da21b545a34877900621c62ed829a90d7164463545cd87da173242cc79f27d901ae3cc806a876f171c1db42a5854a409a210c3890841214e2ef885880c7018c42948358f3620d2192c325275111a61d084688d43103c350436386fe0d8a433c57f24bd11b60a9846c868f106c1a3429187a60a421b4c40706d1160e2c19482829b05349d64865800a03a2430c067218d217e2078f1682df0dec0b7485d87b6512242dc5e31fb121662de908a90af0ffc94548538d0242da428c5872811213e24a899e83ff0fdc0ff484b8706305a421c3fd07fe2a6241cc3f103121dea41ac6d111a920ce2f085e3156920c62ad91e10db2168c8c7482d8f3e2eda415c3fd1a0d20763cf8c90902f17cc6038bbf0dea205a40cc3db1f71205e0678326901f16fc3e987d510c6227c26a85a30bf9203662180bf16a5202e6278c3b242e2d22401c00505b90816109944c809b08b414a4049840a0134024944c8fdf0c4ca2847098d0e15d20c6c43103191af620394708c2f163430b46afa7321aba069c1f10d55001600282d301a515ee2e884570a9d034e76d80050af6034c8ff430386062ea406e8a9888eb11d435643278bc2469a069c709000a03bc20585f3213215ec1f387ef1f2a1e443ab86bd01a6102c1f3843317120c9a400ca730f3229da3ffc58d19051ff62038f968fe7163465b4709800a0b5c2bd85f70a2617c420687910fde41243138fbd1d3638d47158e2d1ad61c241ae47efa52648d23efcbb90f322eda3eeccb70f3232ca3bacb270f322ca22bdc00505a615ea36fc7750dbe4642117c297045d15ee2bd85f71db6144a3bec75b0ae1114e0af84528d4b100c068457b8fba001435280ef0be6102c96d909124ba4824218829519ee37dc714818f13f111d623a86850af51a963ee80050fbe10c46fb877d0d4a17c460388eb195e1d5c3f790b903191a9635287f28efb397467b82970ef91f7e3ee80050f2e3a6c3ef8edb0b7e2c6453d47f58be2301a3f9c18d22d21fbe6f293e11bed1fa68aa8d448fc34dfc7dd47df95f6042453f47dd85ae001202ac055000503de301924701ed027629180450fba0272022c0450082153a3eec06900da46a23edc47700f5118e25984b900961aa423145b18b6229da3d7c3d506264e642bc4237846e34741188e66846f08eca05422f93ce08bc11b93a4845f37541178de88f0b1e1411e822f1ce11e1674582331ccd06367158df7046e37920bbc17719ce33c40c68cf88efb08ec6e8476f8b8216fc52a472181b6037c4f147058bc651d4a2544af80d2231a189cfaf07a90a4e13782928607037c06d8ad6853312642498d2881e70ffc3be4005800a1e5c07981cda39205363c2879f0f3a331a079c0050f2e17dc079814d0f0a174c25783130dbe1b9414c84170a261c820a6c0f30a4600143cb879f0f3a331c2f885d3095e0c4c36f86e515da0a6412e84170b720d749608ca681e700140e680f30f2e1e1487d85f121d2478c36f870504ba05346268c430f5e2af2079c0050f2e07343c280f307ea17c42ed91e30b723b740dd41cd800a1e5c3cf879d194e324466384bf039a331c87d85f1194e1dbc8f1830315da1b7c12e92ba839b0fd42f88ca7097e03cc65390e90bb648fc1818aed0b72496c0e692ba8f5f12fc95d478598ca1e64634477da656512a3b7d0e9198d05662f9815906a51cf68cd8ed28e4303bc6b5814d8e42053455a472181ba037c54647058be21b7c3728d6904ba0202375c5151d891b1e09593c28ce31cf43a345978a4615d403b902c8a170fec1fe8b848a0b1a1c2bd439f8bae08a21c7c0cf073e0e3a250c5f1063511560f1827c86371d6c603831b0af5094e3d48f94839b094c0e643f98eb60dca1cfc46507710c6e37a84650a150a363638aee829b036c5c741018af215d40ae8f8681e70fd42d785290ef61c843be40f188aa12da075c26d209d034e3a980d305e609c412e40d38c4a18a431382f31f5503462f191d880ab38a47048d990ce238aa002c5f107e615643d785db063605eca33876f01e640b429192d30276521c8d5813120323fc43a9875704b616e42bb87670942448424e944d01e211dc0d380b7018200a407583a902020b447a2828d229208b4242849d094237440a6835d00aa001406980d101aa2a3a02acd3b1a7e1c1469e40059ba2076c02a93f3000905366af8d591af633946c1814d126a0e7a146cec106ba3602079c7af0fb61f0c18d876f28ce176c2f887dd1e660304065802109921a442dc852901e615ec08d846500da46340d485f106f20a3460386f5084a20fc4238f3f10d21edc2cd85970b7a16fc2828c78851b0de4179828d084a0fe441f88471dd621a43db85bd0b7e1bac9878c7881e717c42ed87c3019600841f9875b0eae4e64079878505191dbe0ae81530edd1f763d78f3301961ef62fb87bc8fb70c6c91287ae86371ebc2ed85f10636148c09d85b91db63ccc2f885f70a26454c603816d075637da18dc7af0bb617c418d87c31db600848b947c38dbe45349c5431b8f5e17dc18d87c91db6144c07787c31ad61f3638f80dd23dd1f26911841711820c649c147c38bee3b6c3dec5131c510c6e2af87ae82db05b418d8c0a8f63178c30088991dd6) (ReplayFast.packedGroup 6 0x19e67508ebf092a34ea1a3cd2b0922349a19ec4bb0d0e12ca011d1c314de483c0118a77148a1e6c539402394ee10e4522802314a502ae1f980ea804729cc1ee91f911ca212419e88d50cf20d1c01180ab13b10d1e97b8a0a804709b41ee91f911ca212421282d100460d1a33cc3dd23f22394424833d11ae4bdc47382550cf2283a473c67913fd235e33c89dc91ab0ffc28e48cf8d223d4a466d3c70c51232e2fe938511312316934889291831b4c6d688bda006110a45dc3e528e122de874814c9163177c93f4287850e2bb2440c35515ad21de9e493fc90d70fb4979468fa5261c0c3478570840b17d420c8b5c8023004400780c704092146997826f84de008c6b7454b8a961ef605080e886631c9c198454b8b0e1ef227dc2d301dd064e08a81390252064c0a0835284370ba42098395043507ee0f983ed25e609bc20982e904e207ec0fc81cf03fa4c5c27d92b6843744340c4875904363e4a198c41307da0ba41ea826f04e20e4c9d0854b0662009c03a8f92909709cc4594817a7d64b223ffc58726451dde1c484248b9b236c54c85cd15f51bee2c18c548c53051c37d44c7822e214223dc0270ae210f403a8fef276d0f161ef838b03ce110c14180b7078a22c20c3d2a91b5d04ee20292e281431ddc36580f70fe6205c07b847b1102105443b88b707ee176c4258005182e2d7c6488c7f07f629b41ed88590bc220fc43587ff1bc63cfc291813b0b3616742cf945117c20b943f1826907aa0e3c0b1818705e6456c263862901410e3e1c792b6916f03dc40b88771096001464a8c1716be29b44238869007631fa43bc8810abe21da440c005102e03dc440800508f621dc2ed83f71e664d249f48273015e22cc8b9852328a122065af83db1101229e1fd83ff155122065668c170bc618d61ff863490ef1b2c2fb8252903b021c3a648178d9603dc62147f3903a310a365c6cb0eef03dc52946fb810e0e140ca46cb8d9617cc07b85f70b1e144c3ff8e288d9703dc3658acd114e00142f186fb10ed1b2e07b86cb15991bee5af941b10e23252365c0f70bc600142fb85131c6a32447a0941b16bd0c9e522879f14e503de23d832728de03da337c37f0cdd03de07b83270d961bec3bb85e125b222644528f3f1092205c1438d0707f628d23bbc28714b11bee36585f70a26001407b83270b7e1ddc2f092d91136218c77a86fb14861b5498447778d9603dc1938a3b017e20c42868a5c8df7143445b46cb800a03dc505467987f6147207bc0f70abe0c9a30ad3eb1da503de2fb80f708361dda1dcc2c5003d03de19385bf01ee14fc1dc80bf189a178496c889b10c6476c36a8c64877314fc44040f78bee144c00283270be611ec15185590de2430c067861501ee1ea405f8ec910621b5463340f78de217dc289858f1c5a1b5436586d9017e32a43f980f701120ee230ac0050bee19e43d48b550c2a2d4233cc0050be6163c44b8e2888e30fec6f143b9897e178430188991e7e0ee48d380f70cf211c445e86fa910300145a946d787ba50a2220c6f50fe90c9e19389eb064e11ec2f8841708821e5c9e587910dae2002220c327000a178c2df8601114a212422083270bee22043d1931a910316fc2f1860111363bd400285f70de2220c440946c916f1bc444188811c59216e1ed930a8883282ca2b8a44864f11043cb847b064e17c420b93cb0f221b0436bc6ff0e0207fa193c4410f2e11ec2fb85f1082e4f2c3c886ff0e020c9c0ff814c864f11043cb847b27961bd47ca885b10e20c9c36b88a985aa1dd2193c5e30fa23bac79f8f83064e308242dc441000a21c4451418183025132220c44110b600145448aed050e2af242dc44110e2216c05f887d90622bba42dc0051512110600285bf0bc6180444c8eeb1e7e3e0c220885b10fa16fc2f18601114a212444f88c31136218c05f94570daa498438686f50fea300a43ec8bb1689216e2df85e30c02229442488991e7e22a43fa86f5064e2d9ca2b8c4a8883178c2df860111323bac7c1889f1186226c43185f1000a22dc42d80bf0daa156c930870d0dea1fd42208c2290b7001445b85e30b7e180444c8f3f117621c42f185bf0c0222647758f8310fa2d1c42d80dd167d22ee3fa86f5064e2da245bc5bf0bc6180444c8f3f11521fd49fb86f5064e2d9c2ad8ca8864f037419348b3881e3f3a458cfa1289922b62ed91e3287e20e21d7c3af1cc6381221fc43f0716401a455ca7f03ce2a2226ac5e309a922a644c8eeb1f0630ca035c6f900d511ee401887108f61f7c23d8803115621c445448ab900621c4401847b0f2e001445190210d82416490382da91533254453c7991921228e5bf879916f913562c6947688f713545cf847b09aa200c2dd829b111b170464a487790ee176c64948859fc636b223dc80309aa04242fb8513110a11ec2868c9488f7200c26a8005021217dc28988850be6102c3b186f12586163c5c4932f1a9638b4a1280b108f60c946e8827f16bd22160779403158921de14d8c9289ab21dc26a8885017e2ee4418c5bf1061221626a8005165d13562df880310ee0424002888d242e02fc4428aef0be6163c96180cf01f61f4c3ea88631dea227c30085a309aa1b54441858d1969221605f85bf0212492406780df1d362212446c0050de22dfc2df8109111a2a242f9858f112f282c2c68b6c911b))) (q (q (ReplayFast.packedGroup 6 0x1aa401c80316fd133e2e085e3051217fc0a0889b099e3bd46d68a59280a307a410ca75273e2972401ccc7273e32aa18cc703058e002c05085f1100610341f280050bee03bc06d8f8926ae4da49e283192769200e05085f1002a21444108005014217c400a880310a3001420285e30f2e228c8ff8e7701b609ac8f648218b820422401c4050bc6036c0e48eeb1132200c65a8c99273e2dba401d45f14ed01ae005806b21da2b32035c703058e002c03547fb95da2b5c31d8aee8fd7278c31d89ec80d70014544887125e21b048f78aef00d6221456a406b80d62bb23dac5bf0211185e2de86168f5b17042de8cb68f57152c4f2479d8b8216f465a478f8b8216f4570478d8a9628fa39cd24b1ec51c8e2de8f9d07b62dd2381c8030c411b6e1ed87f8873f15fc0a58e58858f07ac5c1421b8f3222820f5c1eb073e0b1c0058a990b821d8c36d88650d8a2e2c3ef821a8db7178c59783a121da2e7c492855a8d8b04bc1d083e5080e0ba414590de873f0b1c3b1839f00162a645cb85c10f69141e20987030f1d0d2e09181aa865f0cbc8974331872e0ba41f8812f289a345419688ed015a0d2a163cbb9244a07ae0f58b828537161c14d8c368437052c69941eb801607ac50c854b04361e5c3ef91c90d6d0a6e3f5891c8437086c14d8a9914322edc5dc85e3283617043008b2f1132226c43282c726be3bac43c8bad022a243c91e833117150a6e50c8a990bae0a6c36285068d6f10343d187ac8a0f175c1f2829b0f46116c07487b30e72051436e8dc902e60da412f439f972e1e745dc42f39086108a137c5c10f1907ae2fb82dd03d61e5c0a691c905e61e7c2a58a1683d70b74432826f0bee07ac3d48e4083d70b7c00582dd10ca09bc0028e4103d6086e2a58a1883d71d8c0f9822d04f2132c3748e391ba6193c0f587fb116a1b6c35b86b9073e086c71d868d02e61e04a218e1a84df161c50c400b801609bc2838b8310a22e5a362c587176118de28987aa85e7152c508426f85e6141c137800b179a0f9e1f383b396d640e40a784190bea2c1c8618205273a0f5435783b285e717d420c850704de002c2af8f012072053c36283e9084e0f5431b82f28d8b2cc45e58bcf00d62f122d4c72305e5169e60085f70b4e2ff2283c26f145217d420c854b0a0e09bc0058bcc8937126c8629316884f430c2fa841926420b2c21393168a6f119c9a793410dea16a429b931684df4dbc481826e8d1f037c2844401880220821b4c68f0d8a0da2481c3e50bea106486186cb20722c1c102909906d205d2137c5f5083240e4997826f05b9240606781d884df0014137482184d6178406f8ffd232620842cd88691239221e6258c4f28362d22280c5011e992146205936a905b037c947891c8fff4bc434946cb8d9610d62ec90b5086a06ea3d6d1f105b51da637c932c89af116422b84d68c9b15fc5f946478a9628aa2fcc63b13f517362ef864c8017002c5c1800b105a002c2e687ad10ca489450c854b1e361c9c39d8bad0ffe214a2e6c00b037e2ee45d4803b1136229477a88490c8e21942fa85cd0bf228622e6c76925d617345c54647910e2e7c87689008017002c32344e98be60fdc9018f89214613a2323cbeb06aa2ff2005c00b244a191c3d647ab9f464f647624647800a2142298cb6d0b162d62005d36f083617dc0a6800b10ca177c1fe85310b820f746f1453199560d54663400b87fa002c3cb879d1f3e2dfc6558a770dea09ac2f080df23263ff4323859b10420de43d588690a624bc47e185fc80170ff42fb890500163ba4481490581422406978890092070ff497888fe92031bcc96a48ff96fe32ac65b83db0bc216f46f148fd98e23902428c4190bea214481c486d923a21b49a747ff822a4d7a3b4c5df07f60f743ce85c107061ffa3a9c5910c0508ae20c8f9f258e430c11590388d5b0b941ef88410d5a20947ab46ad8ebe20fc42087e31dea1da21b8c15106e116ae14c8d3882270f2c089422b859608aa14cc2990cf1062e71c8cfd0316367a114cd3b1d5e1234698417180ee05c2110c5db271608a41918759044242ba266c0cf03fa4ada1e8c3d107a60e741b642ef8fea13347f8925b229a1c0a092c2ef024a46d224fd43f219d11561c982e926fa1ab494186850ae10bb639a82ce84fb1e0417681e2843f16ac86141018a46087c2f8827d08aa1d4c39881008313175c42f839511f606249f84481893e120436e86e30e62078c12f47878bae0e5c174818927e2244c47d885e83130fc420b873903111cde3648a86893f4bf4240849f0e6e1c0412f4747898a00a2080d3b5020110ee3a386dd0dc6115412e873308751d1e2eb93f125fa0e7c39c870104f915563988454843f1cdc3a341898e66073c0f18f930e7e087c0c44351a146175c37f870103c6088c08285250f0e001c1a88554839f175c12d873f039d23ee36e86e3039d0dde1ea82c906ed23e6371839e818b17a4062404987ee176c8f4804891ef12fc478432f85d20fd43ac81cf03120cba099c3a31d99048e0918133005123d62ed8f0d23be478c8b1923e91e71b4477d85c720851c863908a1301ba27620fcc1f9005123c62f29230907b0f741db883d23f10ac62e184bf0561239e2af843891af4e643ca488981ba28ea1c0c8d70702222246bc9f1070e287246ac3cd04e64d22011c02314dd) (ReplayFast.packedGroup 6 0x1862cc88ae804f004403080690a9620043b782210bbe062444d88a51dea2124119802710a203dca2b8a0d106a280a013c06100d2152c400876f002208840c4889b1dea22647758233121e08ec1c983ef05d221cc05082f5004a345416a8273052211540e28aaf0e961fa410991d502823cac03b8f11096e009c524423b946227fc8f08a38846727844f691e113ad08862a580a10f56293c5028a6b0bc6156a0c4c5df0c0101a603082f5004a0fc4034879703120ba420b8fcb11590626030806901421e5c17a8025115a0c4443b406987e20184050801105ea00942a580690312103c17492f124ca488c4598fcb27b21a4c11d812704e600a410e82211bce40bc37781f10cc638dc39a8dd306f20e5411989d50bbe152c50580a127b2095c21283db108e402c43485bd0f69095e2a58a44847702849ec854b0f561e3452f85e307fe1c8a0c4c06900c2004497880a127b2152c0c489eb0e2a1c0c1ff8403145906262a580a10f561e3452f85e30c561c8a034c0610f4602842fb863680c3004417a80250bee01a43cb80610d8205344008409117608d4201861725e21f72070c587119a51a2030c0690f2e004417a802507e21ecc2eb81c10dba20e411d8061064e0c6421d87011c76097c9fe81730d0a36bc71b8143028a1c1c61440618bae01a43cb83f10ef61ccc3d982f5004a08ec36e883903820044151840908660b5445d832108761c046b180e102e638ec71b8de71ba606246d787070c9608cc24280611f9108ee3cb8fa308764f6211acc330f3230d2113c5270d8d085e2ef8618838b0ba41f2847a8383189431388f880d34bc403441898bee145471440e1857e4dda034c01105ea009420b80690d264f8c9468d790f9a3902034c01105ea00942fb806923de4f6444b843b0f521c7c1f284910bb206ec06e80b705124ecc31d8c3480d317dc00882f5004a0a8c03482d50f520fc42eb843b031218840b98daf24f206ec11a80b7042e379c0e080e11bf1070611682f504ae098c13083231ba638dc67c8e3d0ca6145a070c33f2552492452d80dd13b901a600882f5004a105c17083e50f4610c42ec9279037608d405b81c108be37e40e282e908aa0d741828fcb00d201dc3aa875904e2038426f8226838b02dc0e28741047609046e9934d1c6d070617082f5004a17c424881c105ea009420b874100fa0a5415a83251bf208ec6e944918fea0afc3be42898f3a1a9461941c98be215e42ba94510282119425e92b2838b177ca3f85ff1132226c7758ef50512243c0e2814513e10706008947f0c06226444d8eeb1dea0a242f181c5038207242018c3315e236b458441c181ba070457984cf163507162f18d33160a03740e242358bb21bcc11a42bd857a08742b5440793ae1fac4f4428995020a2453c42c98592085c75143698da2476a1a3cd2b068e12446968d34865f3b146e3855d1d7106be2fb85151c6903862fb85151c5637dc7148cf704822c32013cd2b0b0a06ba008c3690022009c2ac82f5004a0cbc1f284151f3e4b1c15c80e086d3004401385590ffd0d7617483e51ee65032197c5f7116d0cb610b809100f50a2e2fb84850dd5075e2a58a7714e650a452940e18e0218ca008c0270ab20bd401285f700220b543d483f10bea10540eb88912072039415b92f30c8100462fb80270ab20bd401284152186039407382b707de084c75192f3002603843d4801105c1009e3de802705161684038428b804e0f9436541d98a461744a2884c309ad04ee03b849a804f0bd40128621004e0282053c5230279009e20a84ab1a2e07749b081d8804b01ac0058025004e04ec05341879b1a296a09dc40d0f2e1564400832f27b227ac90086b7240e0e4c99490fb26f6358c0b98dd31bce38dc6d78233029627c207bc88314a1038e44c8eeb1fd1029e005806b0ab2009401380f7058e27aca258eeb1132177c30085c114ed009e0138797004a0f9435e806b058e002c0128027014e15640b9814501de036c6ad40a78a96029c07186c0814f15640b98587030d009e0358025058e002c2c383e50ab2029c202814502761664147874b06d2101c174839306ba009c2b8843d065a0a2c12193b686d3029c2ac817325e204ec2de85c1028a161c6e487a3196d0cbe3d18fa2814f029c2a585c11162226c77a82891db62a22144cdad15d9029e2a580a701c62bba138c2e90eaa1e0c55789290b71038e2eb87a324220da447d84f4814f15642a5817315de161c2eb87a324223724364814715621da45554025858e002c16e802510fe029c4f5805114ed029e52189df148e14d451d402580160b1c03582dd110a0c9c97889eb080a009453185bd0afe49040718a58804b4bc44f5802514ca15649ec80a7080a0fb42de8867051222940a0814b109210941bc8a3305d2104c138832e804b15642fb80250e7228ea442c2dd10ff3b6c2a5485194862804a0d8a468f6b152c96c8a4c8e07177c2ff8289114a052c4248a2d28ae27fa1aec115080a177c2ac813b028a166464d828f06f21d2c8978f5d1f250c66576879f157901ae03580e881ef1e8c7d1869280d71c0c03580f700d60c643da82c681ef132c42880f6863301ac26580f70016489443291fd18fa132c37885f70a2638b46b5887f06b901ae18c870300d621463cb945c80d70c6403582c71e1a16ec08443198632)) (q (ReplayFast.packedGroup 6 0x80e5f591d1192d07960809457108e21a441f8eeb1e16015410f8c9682670fdc8f186dd04450416a2d8866820301543fd805503ca0414310854915ba152456783551522040456f410587ee01540998aed15be2b5c0988355289a2a641a884170e7e080c42c8585158613b4228931d278611cc21b81050b6611e2101c131289a0fdc851837906f62acc09281cf124e10da0f2c05507b607942368133043e2294424842504060bca10fc5bd0f6d080e1bd83871566063453f41e5805601542ec81e5154907ce573821507ee176405b843701f6056c49380cf07a2096c16741eb95462a7c31d8aa683cb0fdc2de83db042e18843008de3113622941df8811109210940f28853022a0bf414041e58e4e0bfc39b938a82a30154577412582a204920e9cf4f107d06f60158bfc82f30154544415780aa2af20aac37b03e504ce02a802b1549015609992df00a904ce16e85f500aa00ac2fb91df03a617540988f01047248cc02585530a9e149498881cc8227055c3b940f78c8a10ca035c4bf1ac10156a3380e90bbe157c2fb81bd190a03dc0358113175a320c09988e310d217ec90b80548227157c65b406b8226519c2af85f7037a03dc81c814116d600ac65b8c8302f201ac1f482d50a262a846e88b6d03ce2c7a035c13311b220a42fb81cd0e96224c0354133a3c22db2035c15500d5044e07b85f7037a157c015811280d701ac5a540f78bee06f45b5946703ca109c07490390282430c06784190abe17d40158b8901ee0fa4a1283d522ee4bb430f40f78afe177c00585bd005607ac07b880b202a142c7ce40f78afe177c2de813301ed07ae2bf85df03d62e6c59588a1175507ae2bf85df001616f4099802d174103de2de85fb005a22945b08c451832212407b41e58b7a40e40a090c328ce03a42ef857f0bf622644398f110e9637aa0ded039029e10642fa8b0728ce157c2ec80370b6a10dc2dc8f3723ee07320bccc1b23a62d020aac17923a6311a089cb3717ca2f648e98bf4806700dc20a92230bb607941fb934904e600cc1ea4037836e00dc0a7864902a900de20a861b03aa048401b85b30225069e0158b3a831b1d6c09ac39d245d04ce2bf84bf0bf6226479f88730a120ca478840f786f62062049c57f005901661f1805880d70cec623402b80564b34013402b85ea009c015800b00d6177c0c6809321da2a24577855b1599024e17a802726b600ac03581eb0126156402a857f21da4084641409385ea00ac80681ea80d3243c10f402b804e01a4049802b0bee0b543d49113035d024e013802b00d20e8c968873b026a069c85d93731f46024c13e824305524ccc7ed402b812600ac0c6878f01ee009c09783ef00d20e8c1378ab307f604cc5448da9264e34340744133812600ac07b841b031a01a401383a30266095a07bc02b012603da0c8c8991dd6080a099c7cb025e0fbc68b85d9037a030c21b86c3026500ae0c8802b031a088420d85f70f520ffc2f1806904b203a42bf8cb3283623fa12cc0270746105c09783ef0f9617c49e582590f221bfc68b85d904ba06f40fb93d1018610dc1649284844308844648b6884b31c5412c426f85d22abc42f41a7874607dc91c4133811a069a015c1910266178c0c6802b007d04ce013812f0a6204cc0344191804e06440c6802b04de4d6c08f426f8bc6315c2ff889b1dea31a46d68c6483230634015819116a508862e085bd16dd06461378b7e831b48940134179969615fc5a640f781ee2af20acc5bd2839047e1ed900a81ef0b54034402b85aa00aa034c027244a00aa02ac28916e900ae978802a807f31a4a0d8c64805705e40348093004e17dc1f7812f04e20a4414a82210742102478690ed284a11a408f8191086616bc2d69027007e03dc01583d302b20b3c9e887810a26063402a422198ae088214ac027025e2af457790ed284a2b3405b88308523009c034827101262a245bf8b450b82100c0688b68851315fc5b64271825e0fbc1748397023d05e697881790f5a01445bf825987b650720bcc41b0126009c876825680d3009c912802702f20e5c1d08379012604bc78690ed034616ec0a0825700d234cc60540698bc6215c1ee806884af2b345778abd25ee2a2211dceeb0467243c605422198161874626421f9e16308a068c0dd01a1080e62693af1815080656b8aef151218ec57641f38296215a0e2c04b2375064688181910665048e17484291096048a0bcc027025e06aa0acd3b70402409207bd1fd21da4fa44c381788127009c0f98f35082a03dc86180e502b20fc41708093056e3aca0c4c5850405056607b802703e606240ac809305c106260f98f35004e039409185f701ee07342fa841527ca071423580932676062479e8259066507ce01381f307460712101c57f18dd07ce01390c301ca039c1a541cd8f524b1a0e2c0f705c105663e5815883134d2c0aa8029011a49aa07bc027074215cc01392db07ca0e8411c821f21860b1498b933b1da23cf49d1402785ea0094013801101ee0b4c19340f7804e17dc0c4800505ea009497887c90f521a4a008c1890022009c2a587970399004601382f5004a236c17a85f701ee06243d480270a96132c13c801110ca00140d781730d2611446db852f1c2e051422783af03e637720c4c02705ea0b4c01240f7804e0bd4012854b0dd2080a034c3db16fd) (ReplayFast.packedGroup 6 0x1a5217dc7050536285a179c40d07d6175c3d984810dc61b7422d874504be0ae47cb42ef86a213d20cac39b2155021e04382d30d8217dc3ef80ef01b64542043c6c1081a228c179880105f61f7c0ca80e9010e22a211ac0dd28f106562f187971f2a17c411a832b0f21021e043838b0bc605142c381950fca3bac61b82ee85f71e5ca2580db080a1fc440f8ffd0dea13d48ff874b01d205142c3828f851e166472c42f391461b042f1840d05ea1e5c2fb83e9215603dc16a839b0eea2a8411a81e71ba2100c2898f39291a0bbe653941b19550b26664930481e70dec07942b5a6da3632042c82910e60d9c1a785670ad218a40ca8521010a2d5a12bc2570b360a6a159c58510d90a561e188f685230f64591428b8dc61b7412e41d18d86485401440739eda461c03981d08513177c46542878fe606bc193409383e629340498a54850b1e042bc428188060ffc605427d80fa46fa139cbed0dae2f5a138c4a715ad048e1cb812284df1784347425b8f3620f212cc5c50565095e2f4910684870fa436542419f862d92111c3b9218508861f4843484371dbc011401182f60042012c2f50049044608885a883e705ec2a541af8996152a08ec48b0239042e273810a82af17541e741518f3e0bea05cc3d308b901563cf8de2801b003496f80b916da054402a85e30b7a02e40158b7f0dce2cea02ac055151202e605c8cb30172054402a8adf0bc6506c65b4151801a00ac2fb87a302f206ba05ec02b180102e60f981570b7a003401583e9017a178c05c941b0ab632445fe85d9036e3ce408281b9018601c408a8121012a0de41cd82b3186502e60f9802b017a055c05c8c01198e178c00685bd0212180444d881102a2086c1d2809905aa06a40a0815f1a662e3210dcc9516521b5405f844282a3178c2de81510c0102e6015800d03e602f4038857f0b7a4034433889f0faa02e410d82d51771086e00683e900562a842bf821b1651054644f87d51e7202dc3e28caa8173178c05c8f39016e1f145f640bd80aa2bb402a800d02a200ac2de8157154a07cc11080bd074a0b5435f8a99043e4eaa05ec74307d22a8453f80bd11824e5c378422180e24c9c2ef84b082a307cc0a8421f836e3ce406180948437079c6e941f3805600340ab85f702f31ac40bc41a78f4603da0bccf332446176c3d1920108b6478c0cf925b163a4be409b84ba82af00ac0bc81a70b7a2f5463b91d111c621a40ab41a780aa05e4006802b00923ccc05b85bd15862f542f181091732180416a889f0d662c443ea81e701fe37546ee8431202105e62de858b02f2069c2f187050b7a162c2fd889b1dea00341f4802b03e600b45dc8cc705aa2a843598b2903ce1a646ea41f3980236b45fe41a7805605e42c5805515de2a9476a802c82f300342c587a3051502f605e8aee82af3b4c63640d78c762faa05ecaed11562b7c369872b1cc902e65ff8be304363002006c0b916a6055c0d3802b017200340f9852f02f616fc2f18bcd18ca02fc30086d51136227c05e88110faa110c14280fb01fe035c1ac41578172055a006c0b9001a015455e85e3219a180444d8863188602fc866817883e7069c05c8055157a319405f86d5101e07963e28c4c834f02e40068c4282f3319436a91db189902f626992d88173069c05e85e30b7e02e430083d907fe373a05cc5bf017a02e40bc41a7817200345af41798056232459a40bd82f202e605c885b017906460af8f02817b02f4006805503222b341ff81a720321c9ca2c8c94832300340c881a7026251340e7c0b707fe06ce6c68c7e834f06440068715119231fa0c8c00d00aa2b3209ac1b312b102f609a885b0179047e1fe8a9a817b015409a811f017a04c483380b710f905262ef92d8826b0034644811f001a015456683ff1dd2325208fd1df017b02f442d80b8820315fc65940bd81720034644800d017a1c5408f40bd8afe320a05cc055001a2b3402a8286801b04045a981010bb2015405e85f1026a003409885231f1220cc0a4857b098602e406e825d0391003602a8101026a003462b8ed3029320cc443413580aa040400680bd0a92087c62a40bd820218842ef803f001a1884080805507ee2af405e8131289a02dc8519345126a313461c8b9727664f0c1a88c0b0b661cfc11f40bd9fe6180a006c8990202015400680bd1dd617dc419888701724ebc1298c0d2836302205ec00d02020154015846d0be2226479f8eeb10662af405e8c4b01ba4ebc18d8c08817b11b41fb889f1186064420987f50eb61bd4387870d0d92001c39382ef06ee04d4171889f0faa226c4128bcd189a2c2c1ef900f03ce0904184400d820218842ef800d007d02e655d941b157d003631088991dd6069c48785df1cee227c3ea8101001a04c4a2680b70f8a2e3c6018417039e0b82006c10118ca04047f98621034e00ac26581ad0bbe227c3ea889b10f2226479f8eeb179a25b46268c5501ba4c3c3e2900f0b7a146487583c3016e02e405e8001029220dca26800d0d36130408a884d0a7a14ec39687291f6a188c37b9130839f0e740f941a780aa2af4080c05502022a240d383d91fca20fc7758f0b16d104061ed81010bc60ffca2b87f9107e211c77588691e1607940e785c12776329a0e7cf0b0c0632ac09883f70a92428c310890f0b0a30845d48c6d08260d440e793072785)))) (q (q (q (ReplayFast.packedGroup 6 0x401681f30bee024c2e083e10b0622c4065811311323cfc7a386c903422b7c54c830315ae418437c863883431704a0f829b1751024e000800500e2161c30188991dd62bbca258bb880c3024c08980610c7624bc56b41138b8200045db8aed080a0344653409395de200c5dc40619512507c597402d822600b400585f500c2000400280710bbe3b6c2c7821b27b2024c2fd889b1dea29cc77d8a76822700b400582f507ce0182080d039029e17d458390c3040a4e741ea86af0c3e044a016c02d143200b40e081010b8206820e0c02d14ed0686000810913d104064f5853514b500b60308001000a01c42ef92df02020b1c5d6857f005a2ee2080d2df1db6321416b8001000a01c42ef81c102020424300889f11862b7c53f8acd020a1b445528711074204bc36291fd0d2e06841174101800204048068aec83834b7c76d8c85000204245774195800204220a5c001001a29da030c061001617d4000800d0056090c2c7874327b216c471e406182f20654000800d00c217040a541958002003450b8a1b0bf2284a043c001010d05e6000800d080d052e000800d0e7a296a043c7210a6501864108a0c8003000403087970bee05348748318800317dc030814d0f2e00040bc8fa3004e021c3f985bf032a1e7c1ff8cb30662052c6198b7d073e21920cac061010e17dc0a68797000205e401391e3025e51340a5829d0329052e2fb8061029a00040bc8797247e1ccc8f187f307e209e481088ad062250fc163827527961d749fe408780c200040bc80270bee0534043879f07fe04bca2680b70295021e2fb8061029a00040bc83f10f2e175c3bd8733038247247d18027025e513405b8935058e10ec3c381e30c423fcc9fe874b010e302a0cac06116a505e65fe879f179903de2df85bd17b103866c68bea817302e41544061881a01843cb920b004d026e665888a80c31e5c0308001154a1b34005406180c20b4c030840d03d20fac43880e902f20b540008a29035e2f840df8beb16020374070809b178101860f480010f2e0b1c03091c910ca2f842df87050b0e193496f8a2880c30004163944b1dd622643f8881f01b6101420681e907d6178c3cb81951ffa1bd443880e901ee13d4514874b0b0e01820f4c0010b4d018603085fc832b000459d41898a2612ea0a5cd8d194d04ce1bd829081ab02242c8882c810b051c2c385df0bfa0a2444c889d01aa0212079c5d5277d021e201814b051d00063cb85f7000205348748797010e17dc000814d23c60bd40798195016e0a743cb879f189a17dc0a691e30d920c645a981891b1a1fcc0998280832b17dc799814c831316fc05f81e8826717dc0a683190f2e313406e8417247e478c32f83f70902026c47d87450d420b82079c001063231941ff8ca70bee0ad40a640878f2e17dc000814d0632021c3108f95026631945db8c3307b203ca043c001063217dc0a687970ab2021c8e487f3050e16fc0c4879f172e24d438280b70a8a3fca0c4cbb7126a1c1405b85450201021e2fb8001029a0c6404381338f3e51ac5cb4087800217dc0a683190f2e319404f8305186500063cb82f520b2021c8d8808705ea1e5c000819503122acc91f887102f21c9c074817313d606bc0a384c715da2b3456f81330e0213d43428db083131e5c0ca8001010e0fac17a85e310e203a40bc81891842296c0d785870aa2135463f882f0e960a0c64b418985ea05e443880e90bc60fac3cb818904ae282c99b81af0aa213544178b5f0e962db4141c11505dd062651b81890a95095e1ef923f0e4e0b9448793b30fda02dc412944d022a0c2c16a83628313037491f8727146e161c263829b184e166409988af0e0218b20bcc87101d21e5c8f1923f0bee4b7c0bc91632442062471441958002021c1f5840d0f2e06545448ab310e203dc07489eb0b0e2bb456b8a990df210020cac001010e0fac20682f50f2e06b40ca804910e203dc07780e902e6095c6108ba916d20b94201890f0296036c16487ec84af0a0c12b8b2e850703740d683df273e2e2c1728403121e052c9d987ed1992357413d83c6832b06b41f5840d0f2e2df45db8c3328961014172887101ee1fb465380e921a64c142ce82fa8003021c17a87971f2a0004156923f032a03a439389eb098e0a0c2408ade855b1e5c0008f95010e0fac20682f5247e065407487270506120404d80dd14b6131c64b42838f2e48fc8f1865f032a01247ca840d07d617dc289831122c650fc6e884f50e62354c1ab80b905aa4f043c28b15035e27e204dc7971f2a17dc24093d9013507a68ed93630f89026e91f91e30cbe3e5424086dd11f61d1412f82f11f2e0ddc165843d1fda360497c944c80031e5c7ca8339010e026c544923f23c6065407483df0d92197c4f581af15da2b5c54c8acd01be09ac37c86dd11f6097c28390470d1a0ab42cd826f10de21d479f8811104a1f6441188bf23ce0a0c1e288dd01fa0abc385800103d20842156c0df0b0e478c159882d158601f4351409b8f2e3e5410b8087060a48fc8f181950cbe03a43cb809b165e2da412bca0b0df2095a04dc1ad081a0f7c18d8a5b175206bc0a285870136512c06d840504d631fc72c8b1911f61674156431ba73e037450c81af053630dc5cf859b0fe21b743df947904bd0c166538b7d176e09ac810923f23c632449b2865f0dba) (ReplayFast.packedGroup 6 0x4a40048015000200ec1ec814b10ca05620a5c0010296056600689eb02b229920a5c5df00023c6c279935f0e4e04544298adf06063bba01dc01500022af462a803b0b7a13cc3d841399192329a094c015003e188438a802d11322294424810507b21c54000941d264e1c54000842320160f041e18acd15be23dc56b411f8002003450589eb10b6294a082c715002a007c310802d113200046218abd18aa3fcc0d68c4d052a4932030c5d30bee247c37c8061016e09bc228944d097a13da07dc0b70186133407d41018eb6500206bc16b177e033c25040c9816e0324061890101f502861ef80010c06227c461889b104a10640b58bbf0eb61fd41bb922f019e1bd4171837924921c3413f83088087157c004403f873a0dc4348815b1dc500ee00a8001001a277c8568f33016e2224924401f80020284002800c8013010c08083e100020c7c00f803f0076170400a85f704a600246139473192d002600081f307c20c7c01d83890bea002201dc5f50b8200040f985d9002a31542918f89189a131401d81d911363bd43b587270a9900fe00f80010086040418f85c105ea005431088b11132227c44e88a51e7e21cc3ea88c306ce21243bb801502f607cc31085870bea315406b803f032604a409c816d03ba19da01fc0150c42177c9af803f16a5035e00a8b970c42161c2ef85f503e6176462680d7187211440308c64803f010c08083e10002007c08285c1002a17dc1298ed5023e11c4559411f800218d4089c8c9184104162e08001002a17dc55e8c4d01a2094c140401f808604040828389042e007c00093ea820b170400a8c5d157a0a6c62641018002010c00a85f718d20f641c4810115de04140e682530e9630d4655800507f61c942f0883f1e7e23fc4de8de30282166c1c74105802a31a40008817197d0406021801518d20f6400085f70bc623bc31a8cbf04a630d2049c3ff023d00262e885231f1213140ec854f1f76045439380088087024c021811307c2170417a800110ca177c0828a650202075c2fa92d3002a29142fb935f0252052c50c81cd01564bb41a9414b87fa01545394101802a29142e0800113d6232452d40438002005404980050c42044c1f0810500860dd4080814b02f2320c9858ade82f3024c08983e1000200540028621020a010c080814b0b8217dc09887a9005a226c45285131dea21246d3876b060210920a5c3750bbe1704a438adf19660ffc02a4101800200540a5401f8b82007a021c09305ea010c2fa84190201010e0bc80010226005404980050c4204147a88bad00862b7a0bcc00102260054049814b800a18840828f5118a9044e0498a77002a00143108113029605e41ba8bb882f30f6400093ff108e21a44338f51196d040678083f30201052e0898aef029616fc2de8c95290e32da0a5c0010f71044e00a8c6881af037c29b40bda71e521c62b4093829600040068a0b14b618ec5394087800200ac06b8b3a802b005416980930a7e024c0438113000200340158a2b13fa289c31d8a22812700040158087012621c407480bd03e6161c0bc860311323bac5529469186e2ef205ec087000200ac0068a288127021c0ca80bd000200ac0494195810e00040de40bd800202f2049cb3b125e07aa043c015010e088c04940858002161c301889910e6177c1bf814727ae0212049c0870126044e0f980d9a186176421590388127044c0438001001a03641218070810f0bd404981f3010e044c0498195034208042e08001002a178c4978601113e1f545b480dd11d207020d0c1af00e2024c57780010bc6068461a855128d2050c3a587f11a6623ac3df859b046a32aa0d0c1f30bb21d6c65580dd034216340e48523196d068600a8001103a06820d7c1950126005400085df0b0e180c44e8367035e506c54481450c7a070616a8af6835f000404985870c0622741b38aef0126161c00a81450c7a068616a8b28832b024c0ca807115da17c400081f30bc6331c2e0831f0c02329c659889901ba03447c48f3f080612f428484411865065600085870c062bb40a28587002a22741b382d50c7a2c9a049c01505a6024c3d1923f23c6197c43880e9002a0fa417a840d000217dc0ca85130dde0c44a1f8fcb27fa02e4976907d065d0656049887101d20bd40bc8001001a00543d189eb0002003452d8a0b04ae28da0bcc7a323c61b7491f865f002a0fa4240825f0e8a0ae43fe40938126044e1698014812700040068a730296024c2f1817881b300040068a7314ee177c049c001001a506c50540878f46005400091c905e6003490082d5075900b62ef801f8002180200ac01f00160052012c001005600344fe8a212042276a00fc0250f4610341f582f5003e00560168025000207cc00a80ef0f460fac3d986dd0d92175c22d85f1239205ec0d7920111fa35e4349926d05b61214228852f095a3774116839904c6092c1308e17255619b40b98e471be23414018901f109a36dc77981850ec24cb2016c0250f4600042fb802d23620bdc289800d0e42361a00fc01f258e1a2c9009039218608ac1b092ed000a27bc8af905b0ef100b601287a3000247240068086804b00b40f9840d062e0092030c0010df2247c137870d016e12f4364937f0b71009603082c7005a05ec0128c010b820654552407f800201fc06c874c80c3018400280710bbe)) (q (ReplayFast.packedGroup 6 0xef441d826b16f23b6c16b81a5191a2c9408a8ef71e4e08f418640258b86476a004c009004e2ee2004c02715de00241ec8027004a024c2f387f91fd2027c3cb87f1103e036c61a85ed08261e4c37a8ffd1b7246f45bf40258002009457540278012009c015800107b22a542f380bb0f2e3bbc06e8ba4804f009c015c2f5001b1e8400640278002002457483d9004b179c00080bb0f2e1fe200fc00118c100567a882dc802350ec62640098012005476d83e9002210340d3401598d2002400084ff18c1003679991df247e478c32f85db0bda184492d914d0e8a07fc7d493e709b1002e00080ba80130024005800d0023483c003400da3620032005cc6923be470c00080ef0bca2ae46208b9318a6317c28981ad01ba12fc28c85c3013613e2004c00900160bd400680010de24b7c9078b77191e2bac5da8b7b0e860c3c06d80bf1aaa31f46c4400d8f4623d2005c2dd0013000400491b1241e3292004c00118921a74627400780023312002c38b1b9900060058007000200ac20b9301004e003400a800504da0fb42fb801f00124d0c0084009803e00240058007000200ac20b9301004e003400a8865004a3b6c2ef800100764b64446802c8077000444c88a51dd621242128e6300a201a2012c001000e002c168802a803f002c00380010056009c1ba8001000e00ac01380090016105c980800d002a0004015802710ca177c76d812f05a2513405b801f25b200ec45381b2803f00040158865113222947758849003e243c9ee401f914a212444c8eeb00024f7400f85bf1e16304200fc001022500463d481cd17ce3e7a004c00700160004015800906ea009a006c3ed072e212c09182e921be10a40fc4009800e0004015800b11b6005476d88650e2e00b444c8eeb04662af2003c00917fa00340038009010e3002006c007003e002c00488650bbe003476d81f300220dd432386d71441004654e86d7154d00364328edb003e0ffc2ef800d0b820f7402a400d803e0ffc2ef8007001200045f185bf01a209ca003c00917fa0054005801109e60004006801f001201845528beb000e18842748bf30b7a1854012816c800f0024000800d17d617842fa83f7002a28a459d92c90b0e226444d889f114a216443988790faa230c424816d1a0e035403f83c10786001c5f987270b7a23c491e921b02fe14049d8406180120ffc79980b701c100460f98009145200242af8aa507ee018407980b7003e0ffc6c6801080c3157c00f800901ee2a94004800111922faa012c16b0201007e00a8009179900460048bea80170024005802500222a942f18025002200040f9801f00120b1c76d87f907b62cea012c009004a007c163800b11022bb201dc00102922b32012c009058e007c01d80251db60b1c01d886500c24f3c0164061858e00ec0718864804b0024163801f00763b6c012403b8bc60004015800d0db627f2012c01f001200ec00582c7004a0fd42f183fd0002018406d851f06f20a7c38a40618b7e178c51080f701b636e405b80f28077002400582c7004a21940168009058e2264775800b004a3fa4432401f8012005400f80111799007e00f8009002a2f340008edb0055007e00482c700160054012806118d20054004800b007602f400f8abd0012507c16340618012002c0a5800900160412021c3cd20dd00ee00081f3271e277c0848a10803f000455d810917290026000801f03e6002400a803b0712010c76d806116fa10944238869010a2bb427492c90c4102161dd8ca680c300241fb801f03e6010c851920300760e2400a8f331fbe030c01488590b0e18842f88f890b2e130c12e4043803e00ec1c48001008632cc2c693ec8087007c01d838907b200040f9800907ee175c0bd82f5002a010c030841910b216347e18897084a20fc42088450e3e3cfc41287d50bc2185406b80c90b3a167c61383ab289a0b941fd811526a20c1c1e3872704d209ec9c587ef09ba3542030c01f0076010c1c4817b10b247bc44b83bb0e3d010e1c485f7000a090442c403b8002007c0f9800907ee05ec17a801518ca00ec02185f509d231346b986210b9a180c44c889f113a3cfc43987d511860d9c0308b9700fe302c0b68147032651341a880b7262e49243a580850a0615a203fd2030cee03ec07280e70301010e1fb800103e6428c00a8abd1e6602dc49a8b9700861d4c3018c391ae615549da4043802a04a201dc0150002007c0f9800918ca00ec5a983df02f60bd48568c550c06045c44d889f113a20943ea88c306ce010c03f8b970142302c0b682e50cde0c2c0a3872718ba4e2c14583b4814317d400a801f022e00040f9800918ca180c44e8367032e2c2c44f88c307ee03549c58727098e028462e40d58d921b8c36e870d0dea08fa03fc015003e05ec0008c6500762d4c8568603113e315408b889d06ce065c4618899103616f403f8c4d01be1be43b480d5055e100438786cf0421010e55e8f33016e079201dc01f1db607ca00fc04300760024000814b003e3b6c00689eb1e660ffc05b8186803f002401d814b0002007c6488aed0b7e04e200fc0090076052c08f83f7003e16fc5298acd039e03ca00fc015003e18842ef83d9000200b4a0e8151114a2a644248425070e0b4453f414b87ee00540008a45157a003407985e3290e02dc62192d90253227c3ea81e48077) (ReplayFast.packedGroup 6 0x27c004803700222a942f38c0117fa00d45f5409f801a00ca03bc011179901a603b8069002200cc00686f112821444716407780663d4c05b8f51001209540348011001a2f3455285e707fe035406b8f0b01ba1fb47e6886317be2fc41588bd280d301a40198011001a43cc37889410f2e027c03b80bb246602dc4c38fdb01aa03241ff8d7101ba035e5f4851d17ad03565f693d3154d01de008803300d200348798797013e002411c812d202602dc03b40bb806643cc3cb800d002202ec55380c995062a7c8e98a9c81770034879879718022cec0738bfc813f2f3c5e18bc523a62cc2034c03300223d4c05b8069179a01de6008be117fa2fac035c4bf04b501a68b2803302fa3d442be8069011e12cc19e84bb00ee04dc27081a880d33d447a980c10f8613240be801b0b9e1564303806880b317149dd4025879a462200ecc69189a2d4c621877f00d50046008879721e600ca008c033241e004401985cf0012156400685ed003a04c47a88ed1246640041eb80b7004a016405d80c915662bb4544837b0da6028404f8acd09d6154a064c5e707fe05546c68c208177016400e8033001a173c8009233016e3b441eb8f51026217b400880090ab231945a986d3013e154c22284eb28ca310a04fc7271f5a2384461870d0dea4e1c0404059803a00cc00685cf20020324012c03324663d44098800d0012156401b935923ae08e428890270936012c0788553068a48b200ec0330bda003400885cf001200740128059013e309c56f837b06ea00dc5b680a11905027e8e888e51092027c1ba80370e4a2d1460b91d31841027e3928ab280b30f842f3805902aa309a02cc5e7035a0f843af85190b8a474446c88e5106e212425e85b9022202aca2b8155168900960198011001a00740048c5523a2236411d8abd06ea00dc5a98c4323a6313200ec00918d20f6461a8cb7198e0dec1fd841f1082218c04f8aef06ea00dc5bf8c95195602fc36a8024802300cc00480bb00220354019919f00b22bb400e8cb280b300cc06a8011001a1d0c070919f01c6039c56f872b05c2467c56f85c50da617b4004840f0b9e156410a839d01b216e406b83cb079a10a47b782cf0dea0162073c6d30bce0ffc7e691c701ba171464b40e395122db400ec3ff0e560072070c5ed0012103c2e7855907e609b40be8f531db603047cb801b043a02dc29685b9097a454c264808105a20b3c313835b052e019c3b2893b164e096c58a40118066002400880bb826204947a88ed1246643cc1e583cd01760b82008c033233e2af42f381ad18ca03543af85ed0b9e00242ac8c55002214642e291d111b220dc25e85b905c203665738215073a397c29640d78b9e46240dc80af025a03342728e4880233d4c76d8011016e30f44798c4681ab00cc006919f019303241ec8aef0bce3bbc06e8caa81970e7417040c98066003463440bb881e08541ce8ee706de3b340d584370f020a941674033800200cc5fc404d8002309461991d10da622f2019c00101961d8c01992df0e860c3c00483e905aa0324550804d00a202ec06881e708624f7c73040cb800200cc6888006819300241698032809b002401980c900021d8c1f4918505aa0b4c550839b08124b7c2ac830f0e86032c2ec81b7216a048431782bd0852249c3c087830172019c02680d180022c92065c00100a21d8c35d86f127223992064c00700660e6c90040bd87c2107c8e6859f0d59028636c80bf10ba4782028c00116f100ce0008051006501863d4800a80670004004806106ea00cc63181cd029a2dac81c874b186205044628724813700045744061803e0004574800107b202ec3cb85e725fe328a004c0090136489c5c1809b241e026c2ac80610136489c004800d180202f405083fd244e3d4c05b8aa50bce460205ed22717990286050879b17f902861ee80a115062a8c20e8a9e8143179c3fc409b8012024e042808780020822042c00117f1005684a81d507924d1a004c559001201840008bb3000200541f087630ebe002417a8b6b017601543cb80d907d24b7c3a1830f010a0ecc5bb86f11f5a338446c92bd2045021600080bb0f2e30cc60a8673183901fe118811c80d316e4296871b2705005600480150ab2018681c814f0832430c2e785ef17124cbc91980b30b7247dc30f852c80ab00044734015801200042af8cc48013018402a8009002a3d44879879715da2a64544841d15ad0056030801500aa17b4004855915da210c54c8adf0f36146478c8069158611841388acc80d32b7c8e888e1102a237c43d85c50e5616044ca8539022a0bf42239013255a2b340658a8880c300541ff85e700aa00241f08061026248cc87980b70f2e108c41f88451dd61f540e3827d01fd018600a85e700121d8c17a874300c21e6c5db8cb301b61cac268406187fe0f843fc842328c22eb202ac009002a000420d80518ec610e201dc0db09a100b600080dd01b62e92013c00117650056013920f157a009c9078015004e002416e8c5518ca00462e285191ea602dc76d875f18861b44008402780022ba40008bb3000202ec3cb8009004e4b7c62f8f510059009e0138008805b2d3c20e8c48805708f477b40278002101406d85e7035a02ec3cb83e10ec61d7c17a8c61198232c418785c523a2103446c88df11ca3bac40d8827267e072c61781410736))) (q (q (ReplayFast.packedGroup 6 0x9e408b8d49006a364a01bc48b0caa016c017803b089a3ed426580370f8e1fdc04580f524fa07bc0bd8d4904f2045c9f48d93008e428201bc68100b600da01dc68100b6213401bcef31f66083c06f846e806b011c2458ccf199a3f9c13b84cb1b5644dc03f8063109900966e68dfd0c9e076c4688d4903da1fdc0128e010cb61aac93986851bfe000c35c8713138500964688d4919e200942478df8804b3bf46788177224d00862e79278803b074ca2b400d801203a4a338021003a01f40068049001203a42f585cf0c1e1e5c80d8011006a00ec0128037007e4054047828d15de2acc5448aa507f60dec05e403f8efe2af45e68c5516a6302c6348c4d035a0a041f182e50ebe474406e85e911b2237c4708eeb0fc6209c3ea81cb01f2050413d8565034900ee2e78523246601142718766806f06dc2e7819f0752404c0dc808d01860f2c0e840358fea3c1c22940258092002407485cf012a008600e80110131007600480e900920094064800d0bd6173c3078797002200743bf828d202a023a00ec00901d20124012801d0bd6173c80d8021225200d40fa80ef082e0dac80b8998806b002407480cd00910086008800d001203a40248025019200742f585cf0c1e00d43a1879705ba0b140408757066e008401f81f4804319441a38020806b057c3fa875b0895009600e800d0092002407485eb0b9e183c3cb901b0022118405a934707ae0354047803a803b002407480490bd60074008800d08c203240db8061008605740d483790e8602b408a85cf0c1e1e5c80d80af0752450c16e807b082e00942bc8795057202ec1eb8035006e0a34034926e806b00d45e640af801203a4008819105c102862f4869e804b105c2e787810ada0b3c1c88024807f340472184991c790076024801d01a500867728c3916b231ac0508c76803b0034024800901d217ac2e7860f0f2e406c00880b505ba02bc1bc80210282066c80981b9016e0f5c00e803b24de215c42085a30bd2218c6558c7f076e329a01dcaef159a2b5c8e98a888043004402485cf11aa002407485eb0c1e105c03081a3025a00fc01480cb075200ec010921e815f004402485cf001a002407485eb203602d416e88d50c1e105c3a18797035206ac0af8115015e46241eb80d5006e0a34047c3ff084601a641f88411dd63bd47858203195500de047803700d10356406801c81a7002407480cd8b9e025201dc00901d217ac00881a3025a06c401d40b58262148c8d58157093a15d2057c5cf001203a480d8011025a06c41c887ee804300842db80b4812b144480d400d801a0122034cab3151201a4552408f97d62da4610806987be04d2024c00b009202543d4800901d2488c0cc81f100d2023a04ac00b0f5202549118121009207c47998011001203a488580af2716034c79294670be21a1c344943f010211b47e28436815f012404a91df24b6034a04ac00901d2488c09091df009207c479985db002203349c580950336098c23a4095801203a4911812124ca477c79985db0352025423680af093e5144289856f08c503362f8914d0e8a09747d4811b015e10dc26440c98262406491991ab038a02b60db81a314e2030c36140498092002a021c5d9086e00a402181ba81330264170404980921ea204fc15f07f1012600092230092067c8ef809f049a31cc28a80768093488c0248199024249940088f3307ee176c00480e905c2023401480af015a514416e80bb882e06341894049a4460484008800901d201241fb85f105c2099c16e8f730576085415f88d6813f002407492230242477c79985f1013e067c05d8477086e15f40c440bb8972046425b409f801203a4911812124ca477c0088f33012a02bc061917b0afa0b8404c81a90ade12da047c0d31e4a141203bc5ab05323aac33c4069813211d201dd3e9019a02b43d74019800231ca008c01105a60062010c5f105090066008834d1db6002407492db0076173c80d817d02ba46cc288800901d2057400d8019023611dc047809501de0082030c12102a6068a01dc00100d200ec008834d001203a496f840d0eb6018403b8431102501de1f986bf012a00643574061800221c43a1830f00c101a616b801080770004008834d001203a496d92df10e21d0c18782d700c2046c01d8121005203bc1494061800250dc3598e42807719d41f981b9036a1cbc3b6402186be01ea008c03b04da004400480e90bd6173c0be8edb20360fcc00480e902ba006c20b80210f5d00fe0ae801b0032046c23b80950eb60cb41d4403b87e600442e7800901d205f40ae801b003219d476d901b0766008428880ef011e02543ed824b075100de06e8d74806b31546348259181500863ad811b0a210046030800b003e0044279800901d217c428991df0f8600849c586e50069008600085f10bb61f0c010857d07e603ac005837504da1dc438e874503e20b44333915b05421d6c05b8691023650dc9ba800115b62b2ca238ac0806b097404081e31e6614a406086de802300041f9800901d23b44008830f0e86519c013803b0135004600880338f2e002a008c001003e3ccc05b800901d2519c3c5801117922a52008c001003e002407494671e6602dc0198dfb084a0044422868315a500ce799800901d21d6c209803f05bd004606d87d6801300249138086801300cc907806900ee) (ReplayFast.packedGroup 6 0xf4694406199f6034467c40498276120c24d40198032000403085f5083240e486187490092198435a854708ae1f8413b8552809317d403080010e92146c024906508b202ea024c0610002172c90680690bea183486180cf0e92146c20c804909b61164062810f03ba188452d8a19011a024c70d808b19e901262fa806100021d2428d80ba803317d400080610b96018c2dc85270032035420c90392186118428d866b00de11642a0854304a2012416e406f800202ec33086b30a8e13f41ca827727a1018e00080610b6e04f42db8671098a00642e585f5083240e409d81fd00de04aca3e822709b641942a3806280df01bc0ba40198bea3e2400c80a71d7603b2049c6050df222fc79f809281ab483c03040d389b6150a02bc03100ae2c0c1bf8afe80af402402b40d1816633ca066cc4d01ba2af2065ccf5013233ca064cea91d6e02946a140c58bd63e22026c2a7009a3a0c2b08e92809b157402640c399e237e40c28daa817302e438840bd8f4e469205dc0bb1c3a38dc04c8e0c817702ec05680b31c0d02ee70d809f1c15005e24a801681731a6400b40b5892e005a059c493002d02c62c48016815f123c00b40ad891a005a052c48b002d027e24480168133121c00b408b8932005a02ac01300a901ee2e3836880bf05ec21f405b80ba01ea028c05d00f6201c45c82ab0cf61ae437e40478f360baa021c38d07120e0c57e4031870201444f9402f805e33fc24784951c424134708402f99fe08b400b84a309521a9c71d805f1c42384402d916b0062393c04587c71de63ecc33e80030e323c841278dec80133b6c000400798ca001c66383dd0706100c0628ca6800f001c1f88c65008e1e84021400798ca2ff404c8009000e2eda004c047005e1d2c0048ca681331e840234043808e12d40218bb6812b117c310921100e10226044801681274d3c00b407780ee12ec00b408d88ce005a031c4b900c6005a043c347002d0216865800481030a8c016407f87fa20ac96e8664803317b47c4816302d2029c3a340178032005c9078c38802f005c00c80810f2e1e8463a8c7700fe31ac28e92f707fa2d6412a8b98810301fc00b808121d231da040cc6b002e3e7c37a83dd18ea1e6c6ab401781022b0c00c920f002e30e2040cac318da17a406e80811872021c0428c76810f021c5258ac318da020461c8f0b1dd620fc1ff80190f4247245ac83bb248a2f542169430810f02040068018810b3f3463a4081a41e006203fc0190bda07d202bc3851775005e02b80190836003400b800080af31ac00c83ff18ea14742248c76802f303c00b80a50bd231b200bc0571732006463a8017082e129202bcc0f0032036c02b8797008501f62e7901303720b340338ff680df40e403790c2805b00b404d407b8cf64222012c0251be901a6522879b14ed018e1148eaf0932123c758405f9c7637fc0c78cfe80a30e048048a1e809b0b9c743404983f60cd4435402b8a4614ac09f402787de462401090c304ee40e200bc79b18ed00262f48550800f050c099816f107e16949c6400580be009c1698017015e0144002800b0f2e02b402482d3010e001c1f1804d17fa01ec36992df0012018c03888e111864f3404c86bf043e1bc403e8081005637f2026c005000e02b4043804903ce37341be82d301020184005879725be01a403f804c810302543788dd680ff02dc05f8f39284a023403e807f010204541604069801610bc00488950bb201c485a8121057a027a002c0ad00920b4c043808501260012031cbfd00c619a403440af802e0342049c05103ce021202fc7a3001501261698087001610bc5504017a41e0b5401340138816004c2f98b0725b60fa4024801705ae231a00bc40b002649742f981d501264ce41f48049033a06d40b192db04422c1c74d8249273a017c28982c3062a374416b8017046e0342049c2d30093004c12482210a1a0254378946c802f084c058831c802703a40048093207235bc205939b05a6005c04980e90012102c1f48013112a42cc17c81d4802f012485992c30b5a42d40748009012635bc00b40ad8862002a049c093207101260ee82b70091024e86180e9001205840b3862f000209242b1824501265094348902702ee0e4c056409382ce09142b180e900120584317800104920fa405680930425005e2fa840b2586005c0ea40ad848202b431f404988160fa402481d5021a0f52024c40b07d216b47ba90b48047008c03080870091024e05892f28047007c1c480928003000401140ad80020c3a04cc00105b102560008b76811b000464740818002305203fc001190101f60008bdc80f70004512406980022fba031c00117f501860008a6e808f000466040458002328a021c38302860ffc06d81c2807f02e4040403b8cfe426a006c5cf1e1a003201bc5eb08c100d62789038805f105c8b8402599e237346ef8267005e37cc1168df709523e04012402f8d02016c017822d091600dc6b28035226e213442a8ef31f661f3c107903f1fa2022c15183390ab205ec031909920f236aa01ac22d006e359432a868100b600bc01a8ef31f66083c81f82a30672122c7e885590996016c11680ef273a37dc28885130d4e1aa42f78df9250e213c82b8dab1b26000c00b93c901664c7c3048224806b122c32a805b005e1f1c3fb884d011649f40f7844d017e)) (q (ReplayFast.packedGroup 6 0x3534577851105c24fa4a22806f01ca006c13b818a804b00946638bb91956037c2ab8aef000a007c634807f16fd00962e380250da200bc5d4921716d200cc05b85dd003e2b5a017d1d30ce62cbc01980b700d600145cb4025994e2edc8e98b7d000a007c63280a915d900260448df919e224640044017805e009400b404f98ca2bb40338027198e10845fe404d80ba01340294041812600d662691d316a500ae0558ca6804b128c0124029809e2f82007c00f1e11006e04b809100510036002800d005e41cc05d401189d6019402f83ef01a6042a004c035001202c4061817b014600ac02a8011009a363c020906d0dda006c6fa8f09013230b2015c45f012a41ec015927b04ca018201ac0c3016205ec01a804d0c42028403840358186264c28880c302f600d4036906d1b1d018e03e80411232505c95b40538a46014c031404f8712310a01ec03d0b29012e025804f00bd018e03b8031002d018603180a6802f018400b808b016a382a00bce37002e3832026c055009a0272031c0631d22026473f406388ca027c052405d80ba018c291851109b60212053c0a71d0902b6002800c815700745be40a79cf202cc74140a59cfa02b473c400b83ee002c13340258d0e0092029c055004a014c38440359d1239ec04c8e80803f00d400f4015802a007a050c0bd003d00de01b801e80fb01f400f409b89de007a013c027003d0086010801e801b003400f409384aa007a042c1df003d020625a801e80f3118400f4075a1e6007a037d359003d01a6a08801e80cf184400f4065a312007a031d195003d017e809801e80bb407400f405b8e92007a02ac5eb003d01362e4801e808b17b400f403f8f42007a01ec5ef003d00ee3d2801e8063143c00f402b8c26007a008c60d003d003e2e7801e8013172c00f4003803e173c1f981b9003e00241f9826d0006103c7ba88ce80070b4400483f30006415431891771ee5002600f8011008a0b4c1688003043a00c41d3807500f200241f98621007e0132004c01f07e6173c0dc801f0006004401e800f00f201d4015915c8007007c0088009003e004400182d3075605b401d83f304aa17b407580c3022205cc976929d1eb100fe8f980ea807b007c1f9826d0b9e105c0dd8f750d2100ee00f800300220fcc01d805505a2231c033806d007d00c601e8030807f007c00882d300060e9c00f82d30c4200441f990f30bda03ac01f816d0f02013202ac01f000600ec00885cf0bd60114020802b0aee1bb480d4045803e0fcc8db403b803e00441f982550b9e4b5c3e04003803e0fcc2e78003037100ce7a9801e80070b4400f8003018e3d4a001cedb003e004400083f304aa173c0dd80c1052e00cc25781071fda059413b817100060d940554003803e09b420782cf0a5e0fcc2e781bb01820b4c008800100be0ec419c8279200211f40228607048e150c32180550006377c01d8dcc80ab34246878d1b1a46347c0328d18808b45c400f4033803e0b4c00883b1081e173c1b9836d00660aa43c087890c1d00ce00f83f30b9e06ec169805f00220ec443080c2805b108456f4023811203fa00fc01f00aa026a00fc1bf003e00169078013000a008c27d851305a600b46b540238a26021401182d5020500160098f39016e483c002809b080a016a011c0810009007e0118033003e026c050804480b736340224035806a430a02bc08919d5014e359800b1e4901462a3800b0d65010e07285928023489c008403d8086015a00ac5cf0bde0052012c6b30d56002e127800b004a098c32e865b0cb21aa402d86e10f020a8c01e805100a6018a028ce7b1d0209940284053845a099402e80c90fee0d0433f820c807b016c37082a300161e0432e80251ba2098c32d86590d521894321822d08fe4fec7b59139007a1564029806f00d220144048f7b111e07bc0498e8d1b7e3a3c33f871306921d42037ce671ce6344c6dd8e7503060d0c8be40698416083c33f8e8f067e371202dc65d004a3744131865b0cb21aa43128643045a01bc23f8337227200f403480a5014e016c6be8d8528aa357a053cd13002e39ba02dc05b1a7e005c76140a59cd63a9402d8d7e80d320147bd81ef00d220147bd81ef0126347400b8e8881270bfc718406f8cb61aa413280a680d3503c73d400b801617b401285cf0c15018e06282651a2501766e8803d00de44d473d8e8100a3029468e4025804a1aa432d93bd049e379c67780171bc100963548025277a189419b865b005f00bc67c8e0b014a386a017c0cb002e02bc70340258d52196c01293bd1ace338c00b8d6c804b4ef432c86a901b2430c181805d01b6098c32e865b0c4a08b40128f6b227206a4028802f1c26340400b8e3c80a337e467880171be500be10380d505524754031816c804b1aa428a86590cae0364861830304c6081c9de82d10546017432e865b045a0344034802501aa00bc33d805b100e22e40498051256a037454486d315dd00be0178e3a81ab1e040018fd7068219fc389874e81a3035406840db8d5214543d280d98d5250e428a40d7956630d46058c21007230ca06ac0d51a5e026469b40d5815e005c74e40d19d5a3af40528d46814f029c74f8d29015e3a5a062ce6b014a39b2053ccf7014a3862049c7a1219101be75a8d41014a3a9a034ccfd1c1e029470f4063a7de0bb201ecdd127e6) (ReplayFast.packedGroup 5 0x879700e90006001800107ee106c01f8081259d000e001800518c9000e0568003000a033400383f7010200fc29940078006001c52240038abe004c0008c65008a000400180ad002629146218c69189a430c76d80cf16a61eec37a90390832009c98b8083179a0024044806300a233dc0088086801301140568a45006e016c37d80e8800f011400380011db600146348c4d019a2af45a987bb0dea01e42f4808900ae403c14087d10fea3bac61b80e8800f01140008003188631fc0038acd01ba00ec517928d1af1001e00080030026310a000c0030836006c0048001000e325463f8039159a007c861801501361bc45af80cf00521b4c3dd8dfd0dea1f9a003c0450002002400d80ad1db6001c6558b6900162b5c861809b082200f45f58b0702c20e240238421086e2ea40218c968017011420d83ff207601640a28c970c42016c02640079db60004004801b000e003c209800d0015003e5bf801d15dd0036022805b01124bc476d803915122a94369841d07121ddc54c8db3108a033c3ea88c326c2008c05c870d016e29fc37a80650b26086478e400b800e3b6c00080090036002c80a800c80173b6c056841b1a2e0fbc01081270016003c68a8089016e09a407f87d10fa63bac4088f0b15de234c544400b83c23b6c17082dd042a217c1ca809100162cf2006c08f154a00b45774007808a0004004841124ba03a403c80068003002400d80ad14b629dc00080391db627ac50590c324ba00f420e804902c228640ee804b00d20032004c01b015a002452d8a77146e000401c83fb1db627ac505805900322992004c01b015a106c0018009002e0e0c0128c9518fe00e4566801f004e1bc45af83ab1e1d009602280790011005e0228c17186a035c01b805b01d2309c2c180271781002602280ad0836000c044800901ae018c67b80170022305a004c0ad08360e0c76588450faa008c05b806500be0fbc1d58008803702b420d80031922331c5398edb00562bb486180cf003630cc9c988450faa009404480fc804b01140568a730062016c0278cb28037011476d802b15da02b45398ca70136104492e8bfd01d21084003805b1965001e0588073011a386a001c4cb000602b40004003804a006c002802f006a00cc00188db016e035c02083fb0a3a001c5764041989a319455e807b243a4eba01ac03525ee2da4544803916f900be002801b004a024c0138041202a4bdc5be8b3b23f20e2499e401b800a32ac012801b0066000c46d8093016e035c9d98aee803701146638c691956009426586f116fe1b5405f801d1c5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30021 : (runProg 6 (evenMask 217) (s30021,get4 s30021 0) p30021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h40 h60 h72 h78 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z4955,Z932,Z932⟩,⟨(R u29 Z1564 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z7441 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨(R u8 Z147 8),Z3719,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R Z1116 u24 24),Z5206,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1815,Z5797,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z7697 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z4211,Z406,Z406⟩,⟨Z1323,(R (R Z5349 u60 60) u124 124),Z1323,Z1323⟩,⟨Z1990,(R (R Z6790 u16 16) u80 80),Z1990,Z1990⟩,(R u127 Z2831 127)⟩,⟨⟨Z569,(R Z4591 u103 103),Z569,Z569⟩,⟨Z1418,Z5515,Z1418,Z1418⟩,⟨Z2244,(R (R Z7145 u40 40) u108 108),Z2244,Z2244⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z4982,Z982,Z982⟩,⟨(R Z1629 u16 16),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2502 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z1146,Z5242,Z1146,Z1146⟩,⟨Z1848,(R (R Z5828 u103 103) u120 120),Z1848,Z1848⟩,⟨(R Z2652 u60 60),(R Z7742 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u78 Z486 78),Z4319,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1348,(R (R Z5405 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u45 Z2096 45),Z6833,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z612 u80 80),(R Z4643 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5557,Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z5007,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z7473 u16 16) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3827,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u88 Z1182 88),Z5272,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 Z1885 45),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),(R (R Z7798 u40 40) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,(R (R Z4412 u60 60) u124 124),Z512,Z512⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨Z2170,(R Z6860 u40 40),Z2170,Z2170⟩,(R Z2994 u124 124)⟩,⟨⟨Z741,(R (R Z4699 u60 60) u124 124),Z741,Z741⟩,⟨(R u29 Z1475 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),(R Z7346 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1032 88),Z5037,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1762,(R (R Z5744 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z7519,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z316,Z3877,Z316,Z316⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5296,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1956,Z6677,Z1956,Z1956⟩,Z2770⟩,⟨⟨Z550,Z4519,Z550,Z550⟩,⟨Z1396,Z5479,Z1396,Z1396⟩,⟨Z2209,(R (R Z7068 u16 16) u80 80),Z2209,Z2209⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2384 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z4962 u120 120),Z941,Z941⟩,⟨(R u93 Z1581 93),(R Z5659 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u8 Z159 8),Z3729,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1121 u24 24),(R (R Z5219 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1821,(R (R Z5804 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z7705 u40 40) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5361,Z1329,Z1329⟩,⟨(R Z2001 u40 40),Z6795,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2851⟩,⟨⟨Z579,(R Z4607 u120 120),Z579,Z579⟩,⟨Z1425,Z5527,Z1425,Z1425⟩,⟨Z2251,Z7164,Z2251,Z2251⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z4988 u60 60) u124 124),Z986,Z986⟩,⟨(R u88 Z1637 88),(R Z5694 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1166,Z5249,Z1166,Z1166⟩,⟨Z1856,(R (R Z5833 u103 103) u120 120),Z1856,Z1856⟩,⟨Z2670,(R Z7746 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z492 78),Z4352,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1352,(R (R Z5415 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2121 109),(R Z6840 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2956⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4662 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5014,Z1019,Z1019⟩,⟨Z1729,(R Z5727 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3843,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R Z1920 u103 103),Z6107,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z7811 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z525,Z4435,Z525,Z525⟩,⟨Z1380,(R Z5456 u103 103),Z1380,Z1380⟩,⟨Z2181,(R (R Z6935 u16 16) u80 80),Z2181,Z2181⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R Z7382 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R (R Z5044 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1782,(R (R Z5750 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z7582,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4056,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z6766,Z1962,Z1962⟩,Z2780⟩,⟨⟨Z556,Z4535,Z556,Z556⟩,⟨Z1404,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1404,Z1404⟩,⟨Z2214,(R (R Z7073 u16 16) u80 80),Z2214,Z2214⟩,Z3180⟩,⟨⟨Z901,(R Z4933 u120 120),Z901,Z901⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5628 u103 103) u120 120),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2397 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z4968,Z960,Z960⟩,⟨(R u93 Z1591 93),(R Z5672 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),(R (R Z7449 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z177,Z3738,Z177,Z177⟩,⟨Z1127,Z5228,Z1127,Z1127⟩,⟨Z1828,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z7712 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4235,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,(R (R Z5379 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6809,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R Z2866 u24 24) u40 40)⟩,⟨⟨(R Z586 u16 16),(R Z4627 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1438 u60 60),Z5536,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2260,(R (R Z7188 u16 16) u80 80),Z2260,Z2260⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z4993,Z992,Z992⟩,⟨(R u88 Z1650 88),Z5700,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R Z5254 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5844 u60 60) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u124 124),(R Z7770 u40 40),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4363,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2150,(R Z6848 u40 40),Z2150,Z2150⟩,Z2978⟩,⟨⟨(R u78 Z714 78),Z4668,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1465 u124 124),(R (R Z5574 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5025 u120 120),Z1023,Z1023⟩,⟨Z1749,Z5732,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3855,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u88 Z1228 88),(R Z5286 u103 103),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1946 u40 40),(R (R Z6309 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2748⟩,⟨⟨Z541,(R (R Z4458 u60 60) u124 124),Z541,Z541⟩,⟨Z1385,(R Z5460 u120 120),Z1385,Z1385⟩,⟨(R Z2185 u108 108),(R Z6984 u40 40),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3025 u63 63)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4723 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5612,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5049,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5776 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R Z7606 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4110 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z5315,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R (R Z6782 u16 16) u80 80),Z1968,Z1968⟩,(R Z2784 u120 120)⟩,⟨⟨Z560,(R (R Z4543 u60 60) u124 124),Z560,Z560⟩,⟨Z1409,Z5494,Z1409,Z1409⟩,⟨Z2232,(R (R Z7077 u16 16) u80 80),Z2232,Z2232⟩,Z3195⟩,⟨⟨Z908,Z4940,Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z5634 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7422 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4976 u60 60) u124 124),Z970,Z970⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5678,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2493 49),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨(R u88 Z1134 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1838,(R Z5821 u103 103),Z1838,Z1838⟩,⟨Z2647,(R Z7734 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4244 u60 60) u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1343,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z6829,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z593,(R Z4632 u103 103),Z593,Z593⟩,⟨Z1444,(R (R Z5548 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2298 45),(R (R (R Z7194 u16 16) u40 40) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5000,Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5714 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3821,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u88 Z1178 88),Z5263,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1869 u108 108),(R Z5853 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7775 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z503 78),Z4395,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1360,(R Z5439 u120 120),Z1360,Z1360⟩,⟨Z2157,(R (R Z6856 u40 40) u108 108),Z2157,Z2157⟩,Z2990⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4694 u120 120),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7323,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1027 88),(R (R Z5032 u103 103) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7490,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3873,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5290 u103 103),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z1950 u40 40),(R (R Z6343 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2754⟩,⟨⟨Z545,Z4496,Z545,Z545⟩,⟨Z1391,(R (R Z5470 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2189,(R Z7045 u40 40),Z2189,Z2189⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z776 u77 77),Z4923,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1501 29),Z5618,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨Z1801,(R Z5789 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2587 49),Z7688,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4195,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1316,Z5335,Z1316,Z1316⟩,⟨Z1973,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1973,Z1973⟩,Z2797⟩,⟨⟨Z564,(R Z4576 u120 120),Z564,Z564⟩,⟨Z1413,(R (R Z5500 u60 60) u124 124),Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R (R Z7081 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3206 u125 125)⟩,⟨⟨Z926,(R (R Z4949 u60 60) u124 124),Z926,Z926⟩,⟨Z1553,(R (R Z5644 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2447,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2447,Z2447⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z4957,Z933,Z933⟩,⟨(R u29 Z1565 29),(R Z5655 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z7442 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨(R u8 Z148 8),Z3721,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1117 u24 24),Z5209,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5799 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7698 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4218,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1325,Z5352,Z1325,Z1325⟩,⟨Z1996,(R (R Z6791 u16 16) u80 80),Z1996,Z1996⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z573,Z4595,Z573,Z573⟩,⟨Z1419,(R (R Z5518 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2246,(R Z7146 u40 40),Z2246,Z2246⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z4983 u103 103),Z983,Z983⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5685 u103 103),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3763,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,(R Z5243 u120 120),Z1148,Z1148⟩,⟨Z1850,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1850,Z1850⟩,⟨(R Z2653 u60 60),(R Z7743 u40 40),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z488,Z4327,Z488,Z488⟩,⟨Z1349,(R Z5408 u120 120),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z6837,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4652,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1453,(R Z5560 u103 103),Z1453,Z1453⟩,⟨(R u45 Z2303 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1016 88),(R Z5008 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5722 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z7476 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u78 Z282 78),Z3829,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u88 Z1183 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),(R Z5864 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z7799 u40 40) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z518,Z4415,Z518,Z518⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨Z2171,(R Z6861 u40 40),Z2171,Z2171⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z745 u16 16),(R (R Z4700 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1476 29),Z5599,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),Z7351,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1033 88),(R Z5038 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z7546 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3878,Z320,Z320⟩,⟨Z1254,(R Z5299 u120 120),Z1254,Z1254⟩,⟨Z1957,(R (R Z6733 u16 16) u80 80),Z1957,Z1957⟩,Z2777⟩,⟨⟨Z551,(R Z4523 u103 103),Z551,Z551⟩,⟨Z1401,(R Z5482 u103 103),Z1401,Z1401⟩,⟨Z2210,(R (R Z7069 u16 16) u80 80),Z2210,Z2210⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),Z5623,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z957,(R (R Z4963 u60 60) u124 124),Z957,Z957⟩,⟨(R u93 Z1582 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R u88 Z1122 88),Z5220,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1822,(R Z5807 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7706 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4227,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5370 u60 60) u124 124),Z1330,Z1330⟩,⟨(R Z2002 u40 40),(R Z6799 u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z580,(R (R Z4610 u60 60) u124 124),Z580,Z580⟩,⟨Z1427,(R (R Z5529 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2253,Z7166,Z2253,Z2253⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z4989,Z988,Z988⟩,⟨(R u88 Z1641 88),(R (R Z5695 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5250 u103 103),Z1167,Z1167⟩,⟨Z1857,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1857,Z1857⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7748 u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z495,(R (R Z4358 u60 60) u124 124),Z495,Z495⟩,⟨Z1353,(R Z5423 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z6841 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2965⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4663 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1462 u124 124),(R Z5564 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1020 88),(R (R Z5018 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1735,(R (R Z5728 u103 103) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3847,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨Z1924,(R Z6139 u40 40),Z1924,Z1924⟩,Z2744⟩,⟨⟨Z531,Z4443,Z531,Z531⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨Z2182,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2182,Z2182⟩,Z2999⟩,⟨⟨Z750,(R (R (R Z4711 u60 60) u120 120) u124 124),Z750,Z750⟩,⟨(R u93 Z1485 93),(R Z5604 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z5045,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1783,(R (R Z5758 u60 60) u124 124),Z1783,Z1783⟩,⟨Z2574,(R Z7589 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4064,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z6770,Z1963,Z1963⟩,(R Z2781 u120 120)⟩,⟨⟨Z557,(R Z4539 u120 120),Z557,Z557⟩,⟨Z1406,Z5489,Z1406,Z1406⟩,⟨Z2215,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2215,Z2215⟩,Z3181⟩,⟨⟨Z905,(R (R Z4934 u60 60) u124 124),Z905,Z905⟩,⟨(R u93 Z1530 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,(R Z4971 u103 103),Z962,Z962⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5674,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7450 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z181,Z3739,Z181,Z181⟩,⟨Z1131,Z5229,Z1131,Z1131⟩,⟨Z1832,(R Z5812 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z7716 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4236,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1337,Z5385,Z1337,Z1337⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6810 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z588 u16 16),(R Z4628 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,Z5537,Z1440,Z1440⟩,⟨(R Z2266 u60 60),(R (R Z7191 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R Z4994 u103 103),Z993,Z993⟩,⟨(R Z1655 u80 80),(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1173 u24 24),(R (R Z5255 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1866 u108 108),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7771 u40 40),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z499,Z4378,Z499,Z499⟩,⟨Z1357,Z5434,Z1357,Z1357⟩,⟨Z2151,(R Z6849 u108 108),Z2151,Z2151⟩,Z2979⟩,⟨⟨(R u78 Z715 78),(R (R Z4683 u60 60) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1468 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3324⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1024,(R (R Z5026 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1750,Z5733,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R (R Z7485 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3861,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u88 Z1229 88),(R Z5287 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1947 u40 40),(R (R Z6311 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2749⟩,⟨⟨Z542,(R (R Z4459 u60 60) u124 124),Z542,Z542⟩,⟨Z1388,(R (R Z5461 u60 60) u124 124),Z1388,Z1388⟩,⟨(R Z2186 u108 108),(R Z7011 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3037 127)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4724 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5613 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1791,(R (R Z5780 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2578 49),(R Z7609 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4111 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,(R Z5319 u103 103),Z1304,Z1304⟩,⟨Z1969,(R (R Z6783 u16 16) u80 80),Z1969,Z1969⟩,(R Z2786 u120 120)⟩,⟨⟨Z561,(R (R Z4544 u60 60) u124 124),Z561,Z561⟩,⟨Z1410,(R Z5495 u120 120),Z1410,Z1410⟩,⟨Z2235,(R (R Z7078 u16 16) u80 80),Z2235,Z2235⟩,Z3196⟩,⟨⟨Z920,Z4941,Z920,Z920⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5635 u60 60) u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2421 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z4977,Z971,Z971⟩,⟨Z1606,(R Z5680 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3759,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1135 88),Z5233,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1840 u40 40),(R Z5823 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2649 u60 60),Z7735,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z482 u14 14),Z4247,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1344,(R Z5395 u103 103),Z1344,Z1344⟩,⟨(R u45 Z2089 45),Z6830,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z594,(R (R Z4635 u103 103) u120 120),Z594,Z594⟩,⟨Z1445,(R Z5551 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,(R Z5004 u103 103),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3823,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u88 Z1179 88),(R Z5264 u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1870 u108 108),(R (R Z5854 u60 60) u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2694 49),(R Z7776 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z504 78),Z4404,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1362,(R (R Z5440 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2158,(R Z6857 u40 40),Z2158,Z2158⟩,Z2991⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4695 u120 120),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1472 29),Z5587,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z7324 u40 40),Z2329,Z2329⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1028 88),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1759,(R Z5739 u120 120),Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z7494 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3874,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5293,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1951,(R Z6541 u108 108),Z1951,Z1951⟩,Z2759⟩,⟨⟨Z546,(R (R Z4503 u60 60) u124 124),Z546,Z546⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨Z2197,(R (R Z7053 u16 16) u80 80),Z2197,Z2197⟩,(R u127 Z3044 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4924,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5619,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3410⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1101,Z5199,Z1101,Z1101⟩,⟨(R Z1812 u103 103),(R Z5790 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R Z7689 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4196,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1318,(R (R Z5337 u60 60) u124 124),Z1318,Z1318⟩,⟨Z1974,(R (R Z6787 u16 16) u80 80),Z1974,Z1974⟩,(R Z2809 u63 63)⟩,⟨⟨Z565,(R (R Z4578 u60 60) u124 124),Z565,Z565⟩,⟨Z1414,Z5501,Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z7099 u40 40),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3207 u125 125)⟩,⟨⟨Z927,Z4952,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5645,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u40 40),(R (R Z7438 u16 16) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z4960,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5657,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z7443 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨(R u8 Z152 8),Z3724,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1118 u24 24),Z5216,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7699,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z429,Z4219,Z429,Z429⟩,⟨Z1327,(R Z5355 u103 103),Z1327,Z1327⟩,⟨(R Z1998 u40 40),(R (R Z6792 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2841⟩,⟨⟨Z574,Z4603,Z574,Z574⟩,⟨Z1421,(R Z5524 u103 103),Z1421,Z1421⟩,⟨Z2247,(R Z7148 u40 40),Z2247,Z2247⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z4986,Z984,Z984⟩,⟨(R (R Z1631 u16 16) u24 24),Z5688,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3764,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1160,(R (R Z5244 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1851,(R Z5830 u103 103),Z1851,Z1851⟩,⟨(R Z2654 u60 60),(R Z7744 u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z489,Z4332,Z489,Z489⟩,⟨Z1350,(R (R Z5409 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z6838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4655,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1456,(R Z5561 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2304 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5009 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u88 Z1184 88),(R Z5277 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R (R Z5866 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z7802 u40 40) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4427,Z519,Z519⟩,⟨Z1374,(R (R Z5451 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2179,(R Z6863 u108 108),Z2179,Z2179⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z746 u16 16),Z4703,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5600 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),(R Z7375 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1034 88),(R (R Z5039 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1765,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z7558,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,⟨(R u29 Z1255 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,(R Z6740 u40 40),Z1960,Z1960⟩,Z2778⟩,⟨⟨Z554,Z4527,Z554,Z554⟩,⟨Z1402,(R Z5483 u103 103),Z1402,Z1402⟩,⟨Z2211,(R (R Z7071 u16 16) u80 80),Z2211,Z2211⟩,Z3169⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5625 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5661,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7447 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z175,Z3735,Z175,Z175⟩,⟨(R u88 Z1124 88),Z5224,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,(R (R Z5808 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R Z7709 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4231,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,Z5375,Z1332,Z1332⟩,⟨Z2003,Z6800,Z2003,Z2003⟩,(R (R Z2864 u24 24) u40 40)⟩,⟨⟨Z581,(R (R Z4611 u60 60) u124 124),Z581,Z581⟩,⟨Z1430,Z5530,Z1430,Z1430⟩,⟨Z2255,Z7169,Z2255,Z2255⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4991,Z989,Z989⟩,⟨(R u88 Z1643 88),(R Z5698 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),Z5252,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R (R Z5840 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7751 u108 108),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4359 u60 60) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2133,Z6842,Z2133,Z2133⟩,Z2966⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4664 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),(R (R Z5569 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),Z5022,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1736,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R Z7482 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3850,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1193,(R (R Z5282 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1943,(R (R Z6305 u16 16) u80 80),Z1943,Z1943⟩,Z2745⟩,⟨⟨Z534,Z4451,Z534,Z534⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨(R Z2183 u108 108),(R (R Z6941 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z767,(R (R (R Z4712 u60 60) u120 120) u124 124),Z767,Z767⟩,⟨(R u93 Z1486 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R Z5047 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1787,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1787,Z1787⟩,⟨Z2575,(R Z7597 u40 40),Z2575,Z2575⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4104,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,(R (R Z6779 u16 16) u80 80),Z1966,Z1966⟩,(R Z2782 u120 120)⟩,⟨⟨Z558,(R (R Z4541 u60 60) u124 124),Z558,Z558⟩,⟨Z1407,(R (R Z5491 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2229,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2229,Z2229⟩,Z3182⟩,⟨⟨Z906,Z4935,Z906,Z906⟩,⟨(R u93 Z1531 93),(R Z5630 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7419 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4973,Z967,Z967⟩,⟨(R u93 Z1593 93),Z5675,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7451 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3741,Z182,Z182⟩,⟨(R u88 Z1132 88),Z5230,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1833,(R (R Z5814 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7717 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R (R Z4242 u60 60) u124 124),Z459,Z459⟩,⟨Z1341,(R (R Z5387 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6811 u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z590 u16 16),(R Z4630 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1441,(R Z5538 u120 120),Z1441,Z1441⟩,⟨(R Z2267 u60 60),(R (R Z7192 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R Z4998 u120 120),Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5705 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3813,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u88 Z1175 88),(R Z5260 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1867,(R Z5848 u120 120),Z1867,Z1867⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7773 u40 40),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z501,Z4386,Z501,Z501⟩,⟨Z1358,(R Z5435 u103 103),Z1358,Z1358⟩,⟨Z2152,Z6850,Z2152,Z2152⟩,Z2982⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4684 u60 60) u124 124),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1469 29),Z5579,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5027,Z1025,Z1025⟩,⟨Z1753,(R (R Z5735 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3866,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u88 Z1232 88),(R (R Z5288 u103 103) u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1948 u40 40),(R (R (R Z6321 u16 16) u80 80) u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2750⟩,⟨⟨Z543,Z4463,Z543,Z543⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨Z2187,Z7028,Z2187,Z2187⟩,(R u127 Z3038 127)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4921,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5614 u60 60) u124 124),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R Z5052 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z7610 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4112 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1307,Z5321,Z1307,Z1307⟩,⟨Z1971,(R (R Z6784 u16 16) u80 80),Z1971,Z1971⟩,Z2787⟩,⟨⟨Z562,Z4547,Z562,Z562⟩,⟨Z1411,(R (R Z5496 u60 60) u124 124),Z1411,Z1411⟩,⟨(R Z2236 u108 108),(R (R Z7079 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3198⟩,⟨⟨Z923,Z4942,Z923,Z923⟩,⟨(R u93 Z1535 93),Z5636,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4979,Z979,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5682 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3760,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1137 88),Z5238,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1845,(R (R Z5824 u103 103) u120 120),Z1845,Z1845⟩,⟨(R Z2650 u60 60),Z7738,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨Z1345,Z5397,Z1345,Z1345⟩,⟨(R u45 Z2090 45),(R Z6831 u40 40),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z599,(R (R (R Z4639 u60 60) u103 103) u124 124),Z599,Z599⟩,⟨Z1447,Z5553,Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z5005,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3824,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u88 Z1180 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1871,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z7779 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z505,(R (R Z4410 u60 60) u124 124),Z505,Z505⟩,⟨Z1365,Z5441,Z1365,Z1365⟩,⟨Z2159,(R Z6858 u40 40),Z2159,Z2159⟩,Z2992⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4696 u120 120),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1473 29),(R Z5590 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z7344,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z5034 u103 103),Z1029,Z1029⟩,⟨Z1760,(R (R Z5740 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5294 u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1953,(R Z6543 u108 108),Z1953,Z1953⟩,Z2768⟩,⟨⟨Z547,Z4507,Z547,Z547⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨Z2198,Z7054,Z2198,Z2198⟩,(R Z3049 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4925,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5620,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R Z7410 u16 16) u80 80),Z2382,Z2382⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1102,Z5203,Z1102,Z1102⟩,⟨(R Z1813 u103 103),(R Z5791 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7690 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4203,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1321,Z5340,Z1321,Z1321⟩,⟨Z1975,(R (R Z6788 u16 16) u80 80),Z1975,Z1975⟩,(R Z2813 u63 63)⟩,⟨⟨Z567,(R (R Z4579 u60 60) u124 124),Z567,Z567⟩,⟨Z1415,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1415,Z1415⟩,⟨(R Z2240 u108 108),(R Z7120 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3208 u125 125)⟩,⟨⟨Z930,Z4953,Z930,Z930⟩,⟨(R u29 Z1555 29),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7439 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4961,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5658,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,(R (R Z7444 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u8 Z158 8),Z3725,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1119 u24 24),Z5217,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1820,(R Z5803 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z7703,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4222 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5358,Z1328,Z1328⟩,⟨(R Z1999 u40 40),Z6793,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2845⟩,⟨⟨Z575,Z4604,Z575,Z575⟩,⟨Z1424,Z5526,Z1424,Z1424⟩,⟨Z2249,(R Z7151 u40 40),Z2249,Z2249⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z4987 u120 120),Z985,Z985⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5690 u60 60) u124 124),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨Z1165,Z5245,Z1165,Z1165⟩,⟨Z1854,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z1854,Z1854⟩,⟨Z2664,(R Z7745 u40 40),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z491 78),Z4350,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1351,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z6839,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2946⟩,⟨⟨(R Z615 u108 108),(R Z4659 u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1460,(R (R Z5562 u103 103) u120 120),Z1460,Z1460⟩,⟨(R u45 Z2305 45),(R Z7271 u40 40),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5010,Z1018,Z1018⟩,⟨Z1723,(R Z5725 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R (R Z7478 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3841,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1186,Z5278,Z1186,Z1186⟩,⟨(R u109 Z1917 109),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u125 125),(R Z7803 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z522,Z4431,Z522,Z522⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨Z2180,(R Z6866 u108 108),Z2180,Z2180⟩,Z2997⟩,⟨⟨(R Z747 u16 16),Z4704,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z5602,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z7376 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1039,(R Z5043 u120 120),Z1039,Z1039⟩,⟨Z1770,(R Z5748 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7580 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨(R u29 Z1261 29),(R Z5303 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1961,(R (R Z6749 u16 16) u80 80),Z1961,Z1961⟩,Z2779⟩,⟨⟨Z555,Z4531,Z555,Z555⟩,⟨Z1403,(R (R Z5484 u103 103) u120 120),Z1403,Z1403⟩,⟨Z2212,(R (R Z7072 u16 16) u80 80),Z2212,Z2212⟩,Z3179⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨(R u93 Z1528 93),(R Z5627 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z4967,Z959,Z959⟩,⟨(R u93 Z1590 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7448 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨(R u88 Z1125 88),(R Z5227 u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,Z5809,Z1827,Z1827⟩,⟨(R u113 Z2614 113),(R Z7710 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5376,Z1335,Z1335⟩,⟨Z2067,Z6807,Z2067,Z2067⟩,(R (R Z2865 u24 24) u40 40)⟩,⟨⟨Z585,Z4615,Z585,Z585⟩,⟨(R Z1437 u60 60),(R Z5534 u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2257,(R (R Z7173 u16 16) u80 80),Z2257,Z2257⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,Z4992,Z991,Z991⟩,⟨(R u88 Z1647 88),(R (R Z5699 u60 60) u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1171 u24 24),Z5253,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1863,(R Z5843 u120 120),Z1863,Z1863⟩,⟨(R Z2677 u120 120),(R (R Z7769 u40 40) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4360 u60 60) u124 124),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1355,(R (R Z5428 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2136,Z6845,Z2136,Z2136⟩,(R Z2970 u60 60)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4667,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1464 u124 124),(R Z5573 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),Z5023,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1737,(R Z5730 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨(R Z1945 u40 40),(R (R Z6307 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2747⟩,⟨⟨Z539,(R Z4455 u120 120),Z539,Z539⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨(R Z2184 u108 108),(R (R Z6944 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z768,(R (R Z4722 u60 60) u124 124),Z768,Z768⟩,⟨(R u93 Z1489 93),Z5606,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7402 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,(R (R Z5771 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2576 49),(R (R Z7605 u40 40) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4108 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,(R (R Z6780 u16 16) u80 80),Z1967,Z1967⟩,(R Z2783 u120 120)⟩,⟨⟨Z559,(R (R Z4542 u60 60) u124 124),Z559,Z559⟩,⟨Z1408,Z5492,Z1408,Z1408⟩,⟨Z2230,(R (R Z7076 u16 16) u80 80),Z2230,Z2230⟩,Z3183⟩,⟨⟨Z907,Z4939,Z907,Z907⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5633,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2412 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,(R Z4975 u120 120),Z968,Z968⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5677 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2490 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨(R u88 Z1133 88),(R Z5231 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1834,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1834,Z1834⟩,⟨Z2628,(R Z7733 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z475,(R (R Z4243 u60 60) u124 124),Z475,Z475⟩,⟨Z1342,(R Z5392 u103 103),Z1342,Z1342⟩,⟨(R (R Z2082 u72 72) u120 120),Z6812,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z2916⟩,⟨⟨(R Z591 u16 16),(R Z4631 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R (R Z5539 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2297 45),(R (R Z7193 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R (R Z4999 u60 60) u124 124),Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R u88 Z1177 88),Z5262,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1868 u108 108),(R (R Z5850 u60 60) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,(R Z7774 u40 40),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z502 78),(R Z4392 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨Z2156,Z6853,Z2156,Z2156⟩,Z2989⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4693 u120 120),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1026 88),(R Z5030 u103 103),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3868,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u88 Z1238 88),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1949,(R (R Z6341 u16 16) u80 80),Z1949,Z1949⟩,Z2753⟩,⟨⟨Z544,Z4487,Z544,Z544⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨(R Z2188 u108 108),(R (R Z7038 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3042 127)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4922,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1500,(R Z5617 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,(R (R Z5054 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1800,(R (R Z5786 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R Z7612 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4116,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1309,(R (R Z5324 u60 60) u124 124),Z1309,Z1309⟩,⟨Z1972,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1972,Z1972⟩,Z2793⟩,⟨⟨Z563,Z4556,Z563,Z563⟩,⟨Z1412,(R Z5499 u120 120),Z1412,Z1412⟩,⟨(R Z2237 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3205 u125 125)⟩,⟨⟨Z924,Z4947,Z924,Z924⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5640 u60 60) u124 124),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2435,(R (R (R Z7436 u16 16) u40 40) u80 80),Z2435,Z2435⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z4980,Z980,Z980⟩,⟨(R Z1628 u24 24),(R (R Z5683 u103 103) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2497 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3761,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1140,(R Z5239 u103 103),Z1140,Z1140⟩,⟨Z1847,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1847,Z1847⟩,⟨Z2651,(R (R Z7741 u40 40) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z485 u14 14),Z4296,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1347,(R (R Z5400 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R Z6832 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z605,(R (R (R Z4640 u60 60) u103 103) u124 124),Z605,Z605⟩,⟨Z1450,(R (R Z5556 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5006,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3826,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1181 88),Z5266,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z1873 45),(R (R Z5860 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R (R Z7797 u40 40) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z509,(R (R Z4411 u60 60) u124 124),Z509,Z509⟩,⟨Z1368,(R Z5446 u103 103),Z1368,Z1368⟩,⟨Z2161,(R Z6859 u40 40),Z2161,Z2161⟩,(R Z2993 u124 124)⟩,⟨⟨Z724,(R (R Z4698 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1474 29),Z5593,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R Z7345 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z5036,Z1030,Z1030⟩,⟨Z1761,(R Z5743 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z7516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3876,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z5295 u60 60) u124 124),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1954,(R (R Z6601 u40 40) u108 108),Z1954,Z1954⟩,Z2769⟩,⟨⟨Z548,Z4518,Z548,Z548⟩,⟨Z1395,(R (R Z5478 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2199,(R Z7060 u40 40),Z2199,Z2199⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5621 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3718,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1114,(R (R Z5205 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z7691,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4210,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1322,Z5341,Z1322,Z1322⟩,⟨Z1976,(R (R Z6789 u16 16) u80 80),Z1976,Z1976⟩,(R u127 Z2828 127)⟩,⟨⟨Z568,(R (R Z4580 u60 60) u124 124),Z568,Z568⟩,⟨Z1416,(R (R Z5506 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2243,(R Z7129 u40 40),Z2243,Z2243⟩,(R Z3209 u125 125)⟩,⟨⟨Z931,Z4954,Z931,Z931⟩,⟨(R u29 Z1556 29),(R Z5648 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2458 u16 16),(R (R Z7440 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30021 ok30021)
