import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s39698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 936857583271591944) (lf 90117)) (node (lf 1044931881714614408) (lf 16644333688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 138002669043720) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205138888510980100) (lf 3506491) (lf 1044949472289554446) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 1135007172595253302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 131955086458956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174915757) (lf 1130485979774369812) (lf 16174915757) (lf 16174915757))) (node (node (lf 14161207443) (lf 3178857) (lf 127554355527716) (lf 14161207443)) (node (lf 31339772698647) (lf 12080021520) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 7527172397661583638574) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727329415221) (lf 1130512369261789222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1835200) (lf 138549404860432) (lf 1099009164921700462) (lf 1835200)) (node (lf 1466539) (lf 1144030862041055248) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 9298276005921082507318) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957162926262) (lf 114362498113606) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597587) (lf 3490073) (lf 936831195260567564) (lf 1597587)) (node (lf 1417261) (lf 900827139401121836) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 792718755963994124) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3162439) (lf 936845489448812564) (lf 42333143932939)) (node (lf 106114751783085) (lf 954873085252239432) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 139652204838996) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574767) (lf 1130531059751780372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 3482023) (lf 8781478938181588418608) (lf 117110136348821)) (node (lf 135802102669463) (lf 900814488306286608) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255881) (lf 9372062977818008420398) (lf 15101255881) (lf 15101255881)) (node (lf 139104933028069) (lf 1130511270421233712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274414894044026257412) (lf 918820090991370268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 136349911810076) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 963882476215320652) (lf 15101321431) (lf 15101321431)) (node (lf 16712114409) (lf 134154378502260) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 936830095883141134) (lf 13221568645)) (node (lf 1433647) (lf 107214061289518) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 112162400469046) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1130538755796418572) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095354028164) (lf 3539277) (lf 130851816718356) (lf 918820095354028164)) (node (lf 16308936883) (lf 138546787237955) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 7379481350381815316524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788374758) (lf 1130512368188047382) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117659959222418) (lf 3187075) (lf 107764488110136) (lf 117659959222418)) (node (lf 66524816023607) (lf 954862082686615568) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 1008905279020580916) (lf 761883) (lf 761883)) (node (lf 69827109511283) (lf 891813891691561016) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 9150666042126304673878) (lf 942181) (lf 942181)) (node (lf 1711436586065756220) (lf 1130538762373087342) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 7305703364793423233038) (lf 4765048839)) (node (lf 97318524510375) (lf 963877534721294388) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 136352327729216) (lf 13758980235) (lf 13758980235)) (node (lf 1925323) (lf 1130511268139532302) (lf 1925323) (lf 1925323))) (node (node (lf 95667109314694) (lf 3359067) (lf 936856484699471894) (lf 95667109314694)) (node (lf 101716973740197) (lf 1135039055815114819) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482325) (lf 8855446056262632734764) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 882795697320525860) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286299) (lf 89620666875920) (lf 1098992671441977412) (lf 1286299)) (node (lf 1116998273120780468) (lf 1135012667535654928) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056403) (lf 9150485880549023481910) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 891820488761327684) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15637815463) (lf 1335374) (lf 15637815463) (lf 15637815463)) (node (lf 1614019) (lf 9298113862040845713436) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 130852286586990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9408965512754617893054) (lf 78074452492296) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1107999866670202888) (lf 1138821)) (node (lf 1400875) (lf 16912769148) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 139649520484396) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1130538755527983112) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3375425) (lf 13959806990) (lf 1006739467)) (node (lf 62125695688749) (lf 900827140743299136) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 14227767374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980222125) (lf 1130494775867523092) (lf 16980222125) (lf 16980222125))) (node (node (lf 1946329107) (lf 3309929) (lf 936845490656772134) (lf 1946329107)) (node (lf 65424633258023) (lf 13690830864) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650899) (lf 9150503890549486485550) (lf 16577650899) (lf 16577650899)) (node (lf 68727597867061) (lf 1130531060959739942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 352291) (lf 10469531676) (lf 9003083092232709718120) (lf 352291)) (node (lf 2056363) (lf 94568469331996) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 9150539929242110165056) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 1071965573368102982) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 6789194529629104635916) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 1080958479508570156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1477220814650114056) (lf 109963242962996) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577781927) (lf 1130511268005314572) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3342663) (lf 101165002326036) (lf 42334217707533)) (node (lf 132504104607919) (lf 1117002669690388552) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430988) (lf 138552827412566) (lf 131956429430988) (lf 131956429430988)) (node (lf 61030076637231) (lf 1130538756333289492) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 954862087049461892) (lf 3277173) (lf 936857585955946544) (lf 954862087049461892)) (node (lf 135801968320663) (lf 1135001672419213328) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 9150404814656219037748) (lf 16711950549) (lf 16711950549)) (node (lf 136905641205941) (lf 138002669371440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12148056197) (lf 954848888547205148) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 9150548943038434689100) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 1703963) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 6124994650483552600078) (lf 11074183301)) (node (lf 61026184060967) (lf 1080959579020197934) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012101) (lf 123157516910646) (lf 15638012101) (lf 15638012101)) (node (lf 16712016103) (lf 675618011243266062) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828892453707908) (lf 3375445) (lf 6494001593950499291158) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 963886874261880899) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 7527082324569524437036) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144046262788341934) (lf 1130531059885998102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1543675913) (lf 3416479) (lf 1071971072872398904) (lf 1543675913)) (node (lf 8120639541) (lf 864791188308672528) (lf 8120639541) (lf 8120639541)) (node (lf 680011) (lf 9150548929844295155764) (lf 680011) (lf 680011)) (node (lf 66528440279127) (lf 1044936279022436408) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12282290311) (lf 12215148598) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047702576) (lf 9371765730346996776988) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 9372063014101892137072) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 1130538762775740532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 9002803819577788989454) (lf 13355786375)) (node (lf 131403519221903) (lf 1144013272338382900) (lf 131403519221903) (lf 131403519221903)) (node (lf 1495245658989871172) (lf 13422411848) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 15772246187) (lf 138002669092878) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175837705) (lf 3318163) (lf 108861718052886) (lf 26939175837705)) (node (lf 101716973625493) (lf 1144052856904466556) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 8264952088618760306734) (lf 16443416725) (lf 16443416725)) (node (lf 1085498367650955440) (lf 1071946881670430756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478020865789331144716) (lf 1597456) (lf 1044949476047650886) (lf 10478020865789331144716)) (node (lf 499739) (lf 1080973869248479248) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 9371864823832450269238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 1044942876092203076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12416589989) (lf 14227767363) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 9371954881531346681884) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130484879457419272) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 135249057988616) (lf 1138823)) (node (lf 3154468875) (lf 17046683715) (lf 3154468875) (lf 3154468875)) (node (lf 127007083520135) (lf 109962840309806) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1130481581190922252) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3506497) (lf 936831195797438484) (lf 11476770955)) (node (lf 35737416605713) (lf 954868679756505152) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232104501263) (lf 16643981390) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063197843628) (lf 1130504671472320532) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 5704687637) (lf 3457387) (lf 8560181054193896308774) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 15033171984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 9298113871936450363438) (lf 16577650887) (lf 16577650887)) (node (lf 112434528969722038816768052) (lf 1130538757541249062) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1400995) (lf 878296495806578716) (lf 135256305746036) (lf 1400995)) (node (lf 4362575917) (lf 105563585773596) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 9298276011418640646208) (lf 16980353181) (lf 16980353181)) (node (lf 13872496543863466164280) (lf 1107994370387132486) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 101164465455116) (lf 2483134469)) (node (lf 11879686315) (lf 1144021519279570988) (lf 11879686315) (lf 11879686315)) (node (lf 13490512069) (lf 117659824472116) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 138002669076492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049483) (lf 3457353) (lf 9076680871163843870740) (lf 95118293049483)) (node (lf 16174817457) (lf 1135017070347386952) (lf 16174817457) (lf 16174817457)) (node (lf 7718215763) (lf 138553498501216) (lf 7718215763) (lf 7718215763)) (node (lf 69826438094895) (lf 747680004065943574) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838659603) (lf 3342711) (lf 13960085552) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 95662746484752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475983060) (lf 7527172400960118521908) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664330421) (lf 1130534360165761072) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 1116978477548462108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 9371720694350722990108) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818524) (lf 1080981565829988430) (lf 193520556818524) (lf 193520556818524)) (node (lf 1007731) (lf 1130534363923857512) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1006706695) (lf 3522861) (lf 9002686725987477143566) (lf 1006706695)) (node (lf 25841409253391) (lf 1144009973803499566) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399305) (lf 139650191573046) (lf 14027399305) (lf 14027399305)) (node (lf 16712016101) (lf 738675560569667598) (lf 16712016101) (lf 16712016101))) (node (node (lf 43433863553039) (lf 3490133) (lf 6789194535126662774806) (lf 43433863553039)) (node (lf 31339638464533) (lf 1135023665269669972) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200348022960848916) (lf 864785691690139692) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 202317723713640) (lf 1130538756467507222) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 153933104447496) (lf 3539325) (lf 130854232637496) (lf 153933104447496)) (node (lf 136901614297269) (lf 1116992771199516688) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 9298167918430513791028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1130534360702631992) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875364007) (lf 12885450816) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575601) (lf 7822338307344378200092) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 85221681618958) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 16846340214) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 9002839848374808018958) (lf 11208417415)) (node (lf 131404458746023) (lf 918834390481076278) (lf 131404458746023) (lf 131404458746023)) (node (lf 1495245658989821964) (lf 131954818023496) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16980467917) (lf 1130534357884059662) (lf 16980467917) (lf 16980467917))) (node (node (lf 1225005488064806920) (lf 3473761) (lf 13959872534) (lf 1225005488064806920)) (node (lf 828761849185206420) (lf 864776894657298448) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426781003847) (lf 7896026214343152943150) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 11007123492) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 100066497314832) (lf 13960265798) (lf 85837127663780156267462668)) (node (lf 516123) (lf 1144026463994478608) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 9150548930943806783542) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 1130537660042870852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637880997) (lf 15033172003) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 882780298318929928) (lf 1908965) (lf 1908965)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 6124985642184786214924) (lf 1204363)) (node (lf 15772000427) (lf 819749701120606252) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 117659421818926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1130485979237498892) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3195205) (lf 90169885884436) (lf 13624500363)) (node (lf 11216124835161333678124) (lf 1144019869408149568) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12322920480632667160590) (lf 123159530176596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856929871) (lf 1130512368053829652) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670547) (lf 3375473) (lf 130853024677926) (lf 117108525670547)) (node (lf 105015777091751) (lf 17046683664) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 9150593962542034059310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 828759092217905179) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 55528894341157) (lf 864780749122306076) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 954873077803106376) (lf 8523620447) (lf 8523620447)) (node (lf 16712130805) (lf 16845946950) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 1107999866938638348) (lf 4630814725)) (node (lf 11879686309) (lf 864786796906020910) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 138550545711156) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 1130534357749841932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3391821) (lf 1107999867475509268) (lf 112710479093893)) (node (lf 3557187603) (lf 954875276826345539) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 1130504671606538262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 3449251) (lf 135251742343216) (lf 118209782145171)) (node (lf 35737953558581) (lf 1144009971319816208) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 7822338320538517733428) (lf 778333) (lf 778333)) (node (lf 9150688575524852891828) (lf 11812429872) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10846928735012479320070) (lf 11543273516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 7822230220953321111580) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1144050653250650190) (lf 15101321425) (lf 15101321425)) (node (lf 2056435) (lf 15570526312) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 936839991487938574) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 900827139937992756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 116561118134336) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 1130500273023090702) (lf 16712016073) (lf 16712016073))) (node (node (lf 9597698182) (lf 3424599) (lf 96767089967126) (lf 9597698182)) (node (lf 93089501971846011145191444) (lf 1117010368419266646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916741) (lf 918828887218683948) (lf 14295916741) (lf 14295916741)) (node (lf 16175194345) (lf 747687708499165220) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 3441023) (lf 8560181070686570725444) (lf 1269787)) (node (lf 12953526453) (lf 105558351282192) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 9150449851752004452406) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 12348489755) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11208532105) (lf 13423370312) (lf 11208532105) (lf 11208532105)) (node (lf 565315) (lf 9371864809538799108124) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 137999849668635) (lf 1925315) (lf 1925315)) (node (lf 1148555360443678942) (lf 76974940848136) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3522871) (lf 9002893891570336563214) (lf 1122313)) (node (lf 8781505959783715651750) (lf 1080963977066709046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 13690847308) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175112397) (lf 10403037198) (lf 16175112397) (lf 16175112397))) (node (node (lf 10134659219) (lf 3162467) (lf 135249997512726) (lf 10134659219)) (node (lf 1098979476296204436) (lf 1116978477548142608) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 65426780905495) (lf 864786791201767470) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075613) (lf 123156241842192) (lf 1071984268622545000) (lf 15101075613)) (node (lf 1564851) (lf 138546787237904) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 9298167919530025418806) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363734) (lf 13154607172) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637815433) (lf 16107044899) (lf 15637815433) (lf 15637815433)) (node (lf 112713432342661) (lf 112161729380396) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 891797947497889800) (lf 2007269) (lf 2007269)) (node (lf 3383707) (lf 936849886690082824) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 108860778528776) (lf 155659)) (node (lf 1044936279761125512) (lf 16643981379) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670170696942895236) (lf 131952938975276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1044920334828765192) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3522875) (lf 1071971070053826574) (lf 13490004103)) (node (lf 1450033) (lf 1144014371850010678) (lf 1450033) (lf 1450033)) (node (lf 14027432077) (lf 136353133035596) (lf 14027432077) (lf 14027432077)) (node (lf 16980418765) (lf 738675560972320788) (lf 16980418765) (lf 16980418765))) (node (node (lf 14161436819) (lf 3211625) (lf 134151425392676) (lf 14161436819)) (node (lf 65424767508519) (lf 12214255632) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 8855337970971087274030) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 64329148440629) (lf 114360350629926) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15033958556) (lf 138546787147792) (lf 15973613678) (lf 15033958556)) (node (lf 1466523) (lf 1135043453861691408) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 9372080996614564446262) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 138002669551686) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 6125057699778824273932) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 918828892922937388) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 828747552983023628) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582149) (lf 3211591) (lf 96766955749396) (lf 24740152582149)) (node (lf 132503030849709) (lf 963880284506996808) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 123159664394326) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856700463) (lf 1071941933398343700) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 810733704834072708) (lf 3539313) (lf 9002839867066505691184) (lf 810733704834072708)) (node (lf 100617327796375) (lf 94563234840592) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950551) (lf 7084369478396991160372) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028053) (lf 891809493645049904) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12148121765) (lf 918841536836894748) (lf 12148121765) (lf 12148121765)) (node (lf 95509714830349899516968988) (lf 138548935098396) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17114603743) (lf 7896161338824648720460) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238713) (lf 138005085552756) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 9002677718788222386190) (lf 10000375941)) (node (lf 26941189349415) (lf 954858789453594670) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399365) (lf 12214452278) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 16845471756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3359055) (lf 9076897043945958047764) (lf 918828891447050372)) (node (lf 12282388627) (lf 138551552344142) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 783720898397323308) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 114359612391446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 3219847) (lf 936857586492817464) (lf 963870385950048390)) (node (lf 8120639543) (lf 1116991671687872528) (lf 8120639543) (lf 8120639543)) (node (lf 778323) (lf 8265096207105371308084) (lf 778323) (lf 778323)) (node (lf 66528440377431) (lf 1130512370469748792) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12282355879) (lf 12080930868) (lf 12282355879) (lf 12282355879)) (node (lf 11806208975238779568176) (lf 7896026204447548293148) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 9372026971011221946454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 15973179502) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 936845489046159374) (lf 9597689991)) (node (lf 97318524510351) (lf 1116991674574110772) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 138551351017536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925291) (lf 891797947900542990) (lf 1925291) (lf 1925291))) (node (node (lf 9346855575561) (lf 3391835) (lf 8560172038198548529174) (lf 9346855575561)) (node (lf 134702591025331) (lf 1135043456478969976) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832803989) (lf 9372026947921477763116) (lf 14832803989) (lf 14832803989)) (node (lf 16175145169) (lf 891802896575283236) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269907) (lf 85766403489808) (lf 1107999870696734788) (lf 1269907)) (node (lf 516157) (lf 1144019866924613648) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 1130512371275055172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12416508041) (lf 639043) (lf 12416508041) (lf 12416508041)) (node (lf 1630403) (lf 9150548916650155622428) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 138005084799003) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 936830095480487944) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 13959757832) (lf 1204357)) (node (lf 3154485291) (lf 16912449603) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 98967723868206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 10402988040) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3408193) (lf 127552879132686) (lf 2885804043)) (node (lf 35737416622097) (lf 918839888039215168) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197556295) (lf 14362001486) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063198040268) (lf 792718756500865044) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 3556941843) (lf 3342697) (lf 96768163708966) (lf 3556941843)) (node (lf 65424633159703) (lf 638992) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 963865983540903982) (lf 14430134423) (lf 14430134423)) (node (lf 66528305913909) (lf 1071947981182058534) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 417827) (lf 13087506460) (lf 130857453863016) (lf 417827)) (node (lf 2056347) (lf 95667980976156) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 9298113881832055013440) (lf 14832803997) (lf 14832803997)) (node (lf 66528440295481) (lf 1130534361642156102) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 936845488911941644) (lf 2483101701)) (node (lf 11068316686594672508940) (lf 1116999921515298860) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12101532526851584983048) (lf 112162266251316) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15503777959) (lf 891797947766325260) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3375433) (lf 7305793440084505690132) (lf 42334217805837)) (node (lf 12953460909) (lf 1117002666804314179) (lf 12953460909) (lf 12953460909)) (node (lf 131956429430984) (lf 139652339056726) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826438291535) (lf 10403086356) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519248516) (lf 3342709) (lf 108863462883376) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 1144008871808172048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711852233) (lf 7822284277342989189172) (lf 16711852233) (lf 16711852233)) (node (lf 136905641074869) (lf 1044931880975925296) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15369412773) (lf 954870333855924252) (lf 15369412773) (lf 15369412773)) (node (lf 8523358271) (lf 774704903049543708) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 9371909871923351961676) (lf 193520556818524) (lf 193520556818524)) (node (lf 2056315) (lf 1704091) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 6493929531958414721038) (lf 13221666949)) (node (lf 34637904994319) (lf 1080971124630487086) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490495625) (lf 131953610063926) (lf 13490495625) (lf 13490495625)) (node (lf 15638257865) (lf 698140415144149006) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3391829) (lf 7305658333195195957270) (lf 1171471)) (node (lf 1482805) (lf 1080980466318344259) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 7527091331768779194412) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983726) (lf 1071941933532561430) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825393685) (lf 3441021) (lf 1107999869891428408) (lf 3825393685)) (node (lf 8120705081) (lf 918834384642424848) (lf 8120705081) (lf 8120705081)) (node (lf 1007699) (lf 9371909858729212428340) (lf 1007699) (lf 1007699)) (node (lf 66528440148023) (lf 1130531062167699512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15503646887) (lf 12214362166) (lf 15503646887) (lf 15503646887)) (node (lf 1441187619047669808) (lf 7527136358968959959068) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 9372081032898448162936) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 16375832692) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 96766553096206) (lf 10134610055)) (node (lf 96218744414351) (lf 1144021519816441908) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 116561655005256) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980517099) (lf 1044920335231418382) (lf 16980517099) (lf 16980517099))) (node (node (lf 10035244958226898321416) (lf 3375457) (lf 1044949472826425366) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 10469212176) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 7084369475098456277038) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1098968479434702884) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164980977407000588) (lf 94568939094032) (lf 1071971073811923014) (lf 10478164980977407000588)) (node (lf 1007677) (lf 1135017065582231568) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 963870381587415094) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 1130531062973005892) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879620745) (lf 14362632278) (lf 11879620745) (lf 11879620745)) (node (lf 46734412161093) (lf 9298275991627431346204) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1130485978969063432) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 936831194992132104) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 936826797213990924) (lf 1204359)) (node (lf 7181033515) (lf 17047249022) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 112161863598126) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 698139315498287116) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3522881) (lf 9002686729286012026900) (lf 13624254603)) (node (lf 62126769446957) (lf 1080969474624847936) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197523471) (lf 16912449614) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135035764260307116) (lf 882790749048438804) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 46732801187861) (lf 3506539) (lf 108862791794726) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 16107044880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 8855401021365870575662) (lf 14430036119) (lf 14430036119)) (node (lf 112434676543674628493180980) (lf 11140382747) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1466531) (lf 783715955829489692) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 109961632350236) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9372062987713613070400) (lf 1826911) (lf 1826911)) (node (lf 1693419988264484920) (lf 1130538759688732742) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 936856484028383244) (lf 4630618117)) (node (lf 11611234469) (lf 810743601377476654) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 123157382692916) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 1044912086343442444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479093899) (lf 3490121) (lf 936857584076898324) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 1144024267454660680) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839151123) (lf 139653010145376) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735787) (lf 747682760361295894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691175943) (lf 3375481) (lf 127555160834096) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 954858784151683088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136353804878024) (lf 7822320306140008218676) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298276040563618513108) (lf 1130537658700693552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 1134992876326379548) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 7379508363183486566428) (lf 12953575607) (lf 12953575607)) (node (lf 23623114846) (lf 1144031961552699470) (lf 23623114846) (lf 23623114846)) (node (lf 1007723) (lf 1099005862830047336) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 82472901722126) (lf 1543577607)) (node (lf 61026049810471) (lf 1144021519413788718) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012041) (lf 109964048269376) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803273) (lf 747682759824424974) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448974183116652550) (lf 3539285) (lf 936845489583030294) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 1135023662652096579) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 7896071249239915102252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 202317723713584) (lf 10066550806) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 153935386165268) (lf 3359103) (lf 134152767569976) (lf 153935386165268)) (node (lf 12953526455) (lf 1135007169977434128) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037)) (node (lf 113039213253971786519593014) (lf 1130537659237564472) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8486322024707295297670) (lf 13087801408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953526449) (lf 7896125283639350624284) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 137998641618964) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 6124949611188743929864) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355901063) (lf 3424567) (lf 9076626824669780443150) (lf 13355901063)) (node (lf 131403384938639) (lf 954863187500105782) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 136352864600136) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980467885) (lf 1130537656418992142) (lf 16980467885) (lf 16980467885))) (node (node (lf 1225005488064790536) (lf 3490145) (lf 127553416003606) (lf 1225005488064790536)) (node (lf 1098979476296319140) (lf 900805692213133328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 8264961095818015064110) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880275) (lf 16845668388) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312397) (lf 105564055535632) (lf 127556637229126) (lf 10537312397)) (node (lf 1007679) (lf 116553870327824) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 9298122883533751631926) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 1107993270875504708) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637717129) (lf 15033720928) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115943859833552900) (lf 100067101294636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882790748243132424) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 91268592222216) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 6789068428839538032652) (lf 1335435)) (node (lf 11745452171) (lf 878301994438541356) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 123156980039726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 738667307118845964) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 9002758786880050085908) (lf 7453250302387237781643)) (node (lf 11216124826914795126800) (lf 918844280247222339) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12322920488879339945998) (lf 131955623329876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856929839) (lf 114359612375060) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117110136283283) (lf 3408241) (lf 134151559610406) (lf 117110136283283)) (node (lf 135802505339063) (lf 783720896249823248) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255893) (lf 9298167915131978907694) (lf 15101255893) (lf 15101255893)) (node (lf 139104664576213) (lf 828759096714264624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773132750418740527108) (lf 900805692213452828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107765) (lf 117658213859356) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 9298113886230101524552) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554745) (lf 127557308735592) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 13959790604) (lf 9463472261)) (node (lf 11879686285) (lf 900815593925050414) (lf 11879686285) (lf 11879686285)) (node (lf 114912455614601) (lf 139650057355316) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 1098963530625744908) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835717) (lf 3440973) (lf 13959856148) (lf 112711552835717)) (node (lf 7717969971) (lf 1117004868713644108) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 138555109113976) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735727) (lf 882790749182656534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145159) (lf 3473785) (lf 7305793459875714990136) (lf 118209782145159)) (node (lf 3825655861) (lf 864790088797028368) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 7896125296833490157620) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 16845766704) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144912193109418018) (lf 13087637548) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114325175) (lf 7896017197248293535772) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 1144052852273938510) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 16846225512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 91268994875406) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 918833290969448500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181279307) (lf 117660629778496) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 828747553117241358) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95667109314694) (lf 3473751) (lf 936849887629606934) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 1135024766928781398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416787) (lf 7896125292435443646508) (lf 16443416787) (lf 16443416787)) (node (lf 16175194321) (lf 792723704772952100) (lf 16175194321) (lf 16175194321))) (node (node (lf 237595) (lf 3473791) (lf 108864805060676) (lf 237595)) (node (lf 136902151184565) (lf 954868679756480528) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 9371810780636921724982) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 12349300792) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15637733541) (lf 13691543628) (lf 15637733541) (lf 15637733541)) (node (lf 581699) (lf 963856087936253980) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 138000520839195) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678910) (lf 936826796945555464) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1140924423) (lf 3359035) (lf 107761669537806) (lf 1140924423)) (node (lf 8781442908838841073806) (lf 1116992774085738550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980237) (lf 116561923440716) (lf 13758980237) (lf 13758980237)) (node (lf 16175112365) (lf 9530466318) (lf 16175112365) (lf 16175112365))) (node (node (lf 12013707411) (lf 3195235) (lf 107763145932836) (lf 12013707411)) (node (lf 1499191) (lf 1144000075715018768) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 7822284274044454305838) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007157) (lf 882796796832153638) (lf 2007157) (lf 2007157))) (node (node (lf 1573020) (lf 131952334995472) (lf 1099005866386817128) (lf 1573020)) (node (lf 1564843) (lf 139646433083408) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 9371954895824997842998) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 13154345028) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637880969) (lf 16107462768) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 11543363628) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 1130512367248523272) (lf 1876165) (lf 1876165)) (node (lf 3178761) (lf 101164197019656) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490059) (lf 1044949471886901256) (lf 77978150488493595035746308)) (node (lf 1044936280432230536) (lf 16644595832) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412670172895966150788) (lf 136350985551916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3277117) (lf 1098992667818098702) (lf 13490004101)) (node (lf 35737416622125) (lf 1144021519950659638) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 138552156323916) (lf 14832738501) (lf 14832738501)) (node (lf 16980418733) (lf 1130493676355878932) (lf 16980418733) (lf 16980418733))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 135250937036836) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 12885426192) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 9298059828740921819182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867109) (lf 138002669289510) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 303139) (lf 139646432993296) (lf 16376266868) (lf 303139)) (node (lf 2056371) (lf 1144050653250650128) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 9150485886046581620800) (lf 15101304989) (lf 15101304989)) (node (lf 2039929) (lf 1044943975603830854) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3375389) (lf 6789149493632830849036) (lf 1089541)) (node (lf 26941055082509) (lf 107213927071788) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 100067638165556) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130504670935449612) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3227975) (lf 936849887495389204) (lf 24740957921293)) (node (lf 12953460911) (lf 1080973869248479299) (lf 12953460911) (lf 12953460911)) (node (lf 123159329734856) (lf 131955757547606) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438324303) (lf 1130534358286712852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954848892909928580) (lf 3178869) (lf 9076626843361478115376) (lf 954848892909928580)) (node (lf 135801968418967) (lf 1080958476085461008) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711868617) (lf 7896026217641687826484) (lf 16711868617) (lf 16711868617)) (node (lf 139104933028021) (lf 1130512369932877872) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11611185285) (lf 107212853329948) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 139648446742556) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9150539935839179931724) (lf 17114587351) (lf 17114587351)) (node (lf 16712114361) (lf 135253890130038) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 9076464695083194810382) (lf 11074117765)) (node (lf 34637904994343) (lf 954870335063883822) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 698139315632504846) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828892453707914) (lf 3457359) (lf 134150351650836) (lf 918828892453707914)) (node (lf 16308953267) (lf 139648916504654) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 7895990184446622285868) (lf 64327135158341) (lf 64327135158341)) (node (lf 1080995317913796782) (lf 138002669158422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117659959222406) (lf 3375485) (lf 108863999754296) (lf 117659959222406)) (node (lf 4362543157) (lf 1135006070465789968) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 9298113875234985246772) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 114361558589496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745419399) (lf 12080144436) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 8264961085922410414108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 9298276029010826690656) (lf 1892581) (lf 1892581)) (node (lf 1711436586065559612) (lf 16846274670) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 8560081961807954444302) (lf 10134560903)) (node (lf 131403519221931) (lf 1116999922052169780) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1130512367651176462) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3440987) (lf 107762206408726) (lf 26939175854093)) (node (lf 134702322573477) (lf 1135043453861691459) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416773) (lf 9372062976718496792620) (lf 16443416773) (lf 16443416773)) (node (lf 16175145137) (lf 1130512369127571492) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269899) (lf 1335312) (lf 13960249412) (lf 1269899)) (node (lf 499763) (lf 918844280247222288) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 7896125297933001785398) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 114362363895876) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637880999) (lf 1597518) (lf 15637880999) (lf 15637880999)) (node (lf 1663171) (lf 9371909845535072895004) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 2056219) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 81372987424776) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 127552476479496) (lf 1335429)) (node (lf 3020251147) (lf 16913031292) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 16845438984) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3440961) (lf 130851414065166) (lf 80396297311661228071944203)) (node (lf 62126769446959) (lf 918841539252813888) (lf 62126769446959) (lf 62126769446959)) (node (lf 43435743043599) (lf 15033172046) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063198040236) (lf 1130500273425743892) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 3557007381) (lf 3359083) (lf 101166210285606) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 14227767312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 1008901980485697582) (lf 14967038151) (lf 14967038151)) (node (lf 68727329300565) (lf 1130534359494672422) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351843) (lf 774708756574732316) (lf 134155988795496) (lf 1351843)) (node (lf 1126004372394033306) (lf 98966515908636) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980353229) (lf 9150548936441364922432) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 1098987171132375110) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 96766418878476) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 1135001675037114412) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1477237857281671176) (lf 12080234548) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9076870068535266164902) (lf 1130512367516958732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 3408201) (lf 936856484565254164) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 1117002671837872200) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653896) (lf 131956428636256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438291503) (lf 16845537300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3252619) (lf 1071971072335527984) (lf 1237015)) (node (lf 9076653869361651925158) (lf 864786790262095888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950537) (lf 9150449850652492824628) (lf 16711950537) (lf 16711950537)) (node (lf 139104664461525) (lf 1130531061630828592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 1080953531236483100) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 7895981168451274506268) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818524) (lf 1135023662652096590) (lf 193520556818524) (lf 193520556818524)) (node (lf 1024123) (lf 2056400) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 936831195394785294) (lf 13221798021)) (node (lf 61027123601455) (lf 1116988373153112110) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595131529) (lf 136351656640566) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 675618017685717006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43431850270731) (lf 3424597) (lf 8781397859094644441110) (lf 43431850270731)) (node (lf 31339638579237) (lf 1117009266760155220) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 7896026213243641315372) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1130534358420930582) (lf 1974385) (lf 1974385))) (node (node (lf 3825393673) (lf 3473789) (lf 13960151096) (lf 3825393673)) (node (lf 106115288719541) (lf 100060793061392) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007691) (lf 8855446060660679245876) (lf 1007691) (lf 1007691)) (node (lf 69826975260759) (lf 1071957873766367259) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15503515783) (lf 13087719478) (lf 15503515783) (lf 15503515783)) (node (lf 1441187618913452080) (lf 7822320292945868685340) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 137998104748044) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 16846323828) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 7305739393590442262542) (lf 11208351879)) (node (lf 131403384971407) (lf 864791194952532022) (lf 131403384971407) (lf 131403384971407)) (node (lf 1495237412451287052) (lf 117661166649416) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175161549) (lf 1130531059349127182) (lf 16175161549) (lf 16175161549))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 1098992668354969622) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 810733698323546128) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 7379517380278345973806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1130537657895387172) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606868) (lf 95668450738192) (lf 1098992671576195142) (lf 10478164998020038606868)) (node (lf 516147) (lf 112155421147152) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 8265096208204882935862) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 1071964473856475204) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637815461) (lf 14362001475) (lf 15637815461) (lf 15637815461)) (node (lf 97926090784102505085681668) (lf 9372062967922403770396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9002686722688942260232) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 9002650696090946486284) (lf 1335431)) (node (lf 11745468587) (lf 783720904101576748) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 11677581358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1130484879725854732) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3547567) (lf 82473304375316) (lf 11476787339)) (node (lf 62125695672337) (lf 1116998271643877440) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920488879339946054) (lf 17046683726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135039062795190444) (lf 1130511268542185492) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 83418980840616371454885892) (lf 3539307) (lf 13960003622) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 16643981328) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 9371909855430677545006) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028083) (lf 11141341222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351717) (lf 783712101566103580) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 9372081002112122585152) (lf 6510338135) (lf 6510338135)) (node (lf 1693419988130267192) (lf 13288824902) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 107761535320076) (lf 2483200005)) (node (lf 11611234445) (lf 878300895061114926) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 131953475846196) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1044920335097200652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3539273) (lf 108861583835156) (lf 112711552835723)) (node (lf 1466419) (lf 1144024264971190339) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 136355548954736) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 1130494776001740822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838659591) (lf 3408249) (lf 130853695766576) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 1008901980485435408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475983048) (lf 8265042163909842763828) (lf 136354475983048) (lf 136354475983048)) (node (lf 9298276040563618513076) (lf 1130538758212337712) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30239724199943) (lf 1135014318951071772) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575599) (lf 7527082315773431414812) (lf 12953575599) (lf 12953575599)) (node (lf 23623114844) (lf 1080987063388209230) (lf 23623114844) (lf 23623114844)) (node (lf 2072827) (lf 1108013062084804712) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 90169483231246) (lf 2617319431)) (node (lf 34637770711055) (lf 819754099167117364) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 112163071557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712081641) (lf 1130494775464869902) (lf 16712081641) (lf 16712081641))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 8781442895090918227990) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 1144030864524427348) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308434414017740820) (lf 8265042159511796252716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1657386792662138928) (lf 10403102742) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 153935386165256) (lf 3383707) (lf 135252279214136) (lf 153935386165256)) (node (lf 136902151184567) (lf 1144014369366392848) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 7379562420672666271798) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 1107986673805738040) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11879637157) (lf 13422362659) (lf 11879637157) (lf 11879637157)) (node (lf 106115624272048) (lf 9150503880653881835548) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 137998775836694) (lf 1892515) (lf 1892515)) (node (lf 140204310388959) (lf 6789032397843495747592) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 101164599672846) (lf 13356032135)) (node (lf 131404458745999) (lf 963877534855512118) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432139) (lf 138551887888456) (lf 14027432139) (lf 14027432139)) (node (lf 15772262573) (lf 1130538755930636302) (lf 15772262573) (lf 15772262573))) (node (node (lf 1543675923) (lf 3514795) (lf 130851950936086) (lf 1543675923)) (node (lf 1098979476296319124) (lf 85767141687312) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003799) (lf 9150404811357684154414) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880243) (lf 792724804284579878) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 112161125400592) (lf 134153707094086) (lf 14832345229)) (node (lf 417835) (lf 131948912164880) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 9371909859828724056118) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 1130538759554515012) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416589961) (lf 15033172035) (lf 12416589961) (lf 12416589961)) (node (lf 117111747322053) (lf 105564659515436) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1130511267736879112) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 936845488643506184) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 7231790286609372577804) (lf 1597579)) (node (lf 15772016811) (lf 864785697394393132) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 131953073193006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 738675560435449868) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3293509) (lf 91269397528596) (lf 1155085)) (node (lf 11216124835161333678096) (lf 918844288233209928) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085556937) (lf 136353669906516) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897071) (lf 138002669142036) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 3441009) (lf 135251071254566) (lf 99516339626117)) (node (lf 101717107859607) (lf 810742494416699408) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150857) (lf 9371954891426951331886) (lf 14430150857) (lf 14430150857)) (node (lf 139104664576181) (lf 1130504673351368752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348923200854310916) (lf 900827138327379996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4094009373) (lf 123155772080156) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9298122893429356281928) (lf 8523604055) (lf 8523604055)) (node (lf 16712130793) (lf 130855843618926) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 127552744914956) (lf 10000343173)) (node (lf 11611185293) (lf 900827139535339566) (lf 11611185293) (lf 11611185293)) (node (lf 15638012103) (lf 105565330604086) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044872) (lf 1130537656284774412) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552966797) (lf 3457357) (lf 9003056024455457079316) (lf 112711552966797)) (node (lf 12282405043) (lf 1135019264605519939) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 139654620758136) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 1130511268676403222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100065692762246) (lf 3506553) (lf 936856486981173304) (lf 100065692762246)) (node (lf 66524279136309) (lf 918833285130780688) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 9150503893848021368884) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 882806692436803640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10847144907794593103878) (lf 11678277678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 8264952078723155656732) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 9150593983432754987092) (lf 1843409) (lf 1843409)) (node (lf 2072701) (lf 1130537662861443182) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3178801) (lf 6789194530728616263694) (lf 2617434119)) (node (lf 91277957880799342247591950) (lf 954862087988478004) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5167996939) (lf 123158187999296) (lf 5167996939) (lf 5167996939)) (node (lf 13355992209000575352874) (lf 1130504671069667342) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11678113930) (lf 3490135) (lf 9076626829067826954262) (lf 11678113930)) (node (lf 93091568025198314593337364) (lf 1117024657037197379) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 9150503889449974857772) (lf 14295916693) (lf 14295916693)) (node (lf 16175194289) (lf 828752501791981604) (lf 16175194289) (lf 16175194289))) (node (node (lf 221203) (lf 3506559) (lf 1044949475913433156) (lf 221203)) (node (lf 16711622837) (lf 1080969471201902608) (lf 16711622837) (lf 16711622837)) (node (lf 1826971) (lf 7896107283534492270646) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 16845832248) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12416589991) (lf 13690830915) (lf 12416589991) (lf 12416589991)) (node (lf 614467) (lf 1008892084881047580) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 96767426125872) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 9002650693891923230728) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1140924421) (lf 3391803) (lf 936857583674245134) (lf 1140924421)) (node (lf 8781505959783715651726) (lf 1116992771199623222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 117661435084876) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517069) (lf 16845488142) (lf 16980517069) (lf 16980517069))) (node (node (lf 14161191059) (lf 3309923) (lf 108862657576996) (lf 14161191059)) (node (lf 31339772796967) (lf 11543085072) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996332616565440534) (lf 7896071250339426730030) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306159701) (lf 1130511269750145062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1835164) (lf 131948912074768) (lf 1108013065641574504) (lf 1835164)) (node (lf 1564827) (lf 1117009263874179088) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 9150666024534118629430) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957968232630) (lf 16845930564) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 828759099600830600) (lf 16107044931) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167502018) (lf 116559775957036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 114358336315400) (lf 1876133) (lf 1876133)) (node (lf 3211529) (lf 936856483759947784) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1106053) (lf 3195149) (lf 1071971069651173384) (lf 1106053)) (node (lf 1044936280432214152) (lf 16912449571) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630279) (lf 138550008840236) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130537656016338952) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 3350935) (lf 1107999867072856078) (lf 109960357789828)) (node (lf 26941189365777) (lf 900825489529700416) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758931085) (lf 139651667968076) (lf 13758931085) (lf 13758931085)) (node (lf 15369609389) (lf 747682760227078164) (lf 15369609389) (lf 15369609389))) (node (node (lf 1220629) (lf 3260777) (lf 6789194543922755797030) (lf 1220629)) (node (lf 30239992635415) (lf 13422362640) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 9371846805035894243374) (lf 14430134471) (lf 14430134471)) (node (lf 68727597867093) (lf 1044926383417786406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 10940022812) (lf 16510484598) (lf 319523)) (node (lf 1400987) (lf 1144052852273938448) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1144019866924728384) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 1130531063107223622) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 872488965) (lf 3391773) (lf 91268860657676) (lf 872488965)) (node (lf 11068316686594672508964) (lf 954870334929666092) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 882790748511567884) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3293511) (lf 9002839851673342902292) (lf 42333143965709)) (node (lf 16174686383) (lf 1080973874818842696) (lf 16174686383) (lf 16174686383)) (node (lf 131955422757064) (lf 136353804124246) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438324271) (lf 1130537656821645332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519248530) (lf 3195253) (lf 101166881374256) (lf 954862087519248530)) (node (lf 105015642742935) (lf 1116987273641295888) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101239497) (lf 8264961099116549947444) (lf 15101239497) (lf 15101239497)) (node (lf 136905641205973) (lf 114361021718576) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15369347237) (lf 954852741669879836) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 6641602571436743295004) (lf 4362592311) (lf 4362592311)) (node (lf 139653010940118) (lf 9298113888429124780108) (lf 139653010940118) (lf 139653010940118)) (node (lf 16712016057) (lf 138005219770486) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 81373390077966) (lf 13221601413)) (node (lf 26941189316623) (lf 1008901984982138926) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 117659958689846) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130484879860072462) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 3539279) (lf 90170020102166) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 139651063988302) (lf 16308920467) (lf 16308920467)) (node (lf 46734814781461) (lf 7379508371979579588652) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 1044920335768289302) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870385950048390) (lf 3391869) (lf 1044949475108126776) (lf 963870385950048390)) (node (lf 66524816023605) (lf 1144013269854748688) (lf 66524816023605) (lf 66524816023605)) (node (lf 778267) (lf 8265105214304626065460) (lf 778267) (lf 778267)) (node (lf 69827109511223) (lf 138002669436984) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15503581351) (lf 13087703092) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702584) (lf 9150404801462079504412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 9372063005305799114848) (lf 1925349) (lf 1925349)) (node (lf 139105000128732) (lf 1108019659154571380) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 8781442890692871716878) (lf 11208302727)) (node (lf 131403519221927) (lf 1135006073083625524) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 112163608428616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 114359612325902) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3473755) (lf 936857584211116054) (lf 26939175854089)) (node (lf 134702322573461) (lf 1144052854756982908) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295802005) (lf 7379508373079091216430) (lf 14295802005) (lf 14295802005)) (node (lf 16174948529) (lf 1044925283906158628) (lf 16174948529) (lf 16174948529))) (node (node (lf 1286173) (lf 548880) (lf 9076843027138708570180) (lf 1286173)) (node (lf 499755) (lf 1008916274136809488) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 9150503894947532996662) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 138002669535300) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637733513) (lf 14228414548) (lf 15637733513) (lf 15637733513)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 698134917183275016) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 6124994647185017716744) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 134149546344456) (lf 1597573)) (node (lf 7181017131) (lf 17046986878) (lf 7181017131) (lf 7181017131)) (node (lf 98531217821735768159698950) (lf 105564793733166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 698136016963354636) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3473729) (lf 134149948997646) (lf 9597722763)) (node (lf 62125695688721) (lf 105564055650368) (lf 62125695688721) (lf 62125695688721)) (node (lf 61029271330887) (lf 16107044942) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080992568731861164) (lf 828743699054944276) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 5704491029) (lf 3391851) (lf 936857585284857894) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 14362001424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 1116988373153202222) (lf 14967038103) (lf 14967038103)) (node (lf 68727329169461) (lf 1130537658029604902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 774704902311346204) (lf 135255500439656) (lf 1368227)) (node (lf 4362575925) (lf 100066027552796) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 9371909865326282195008) (lf 14832738461) (lf 14832738461)) (node (lf 1693419988264583224) (lf 1130537660177088582) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 936849886958518284) (lf 1409392645)) (node (lf 11068316686594672459788) (lf 1135014320024813612) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912455614661) (lf 116560312827956) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 114359612309516) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 3424585) (lf 9002893894868871446548) (lf 81000834017453136196747268)) (node (lf 132504104607917) (lf 1135017065582231619) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 136354475212896) (lf 5839167571) (lf 5839167571)) (node (lf 61029808201775) (lf 738675561106538518) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3691175955) (lf 3277175) (lf 1098992670099800112) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 900815587817930768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159665344712) (lf 9298023803242437673012) (lf 123159665344712) (lf 123159665344712)) (node (lf 139104664461493) (lf 1071953478740197424) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 1080949679992627228) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 9150359765465805717532) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 1144030862041055310) (lf 193520556818524) (lf 193520556818524)) (node (lf 1040507) (lf 1071984265065775208) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3506477) (lf 8781325797102559870990) (lf 1105927)) (node (lf 61026184060943) (lf 1135002774548742190) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638077641) (lf 138550679928886) (lf 15638077641) (lf 15638077641)) (node (lf 16175145189) (lf 1130485979371716622) (lf 16175145189) (lf 16175145189))) (node (node (lf 43431850270727) (lf 3473749) (lf 91269531746326) (lf 43431850270727)) (node (lf 64324987412517) (lf 1117009263874179139) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 7527136367765052981292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913457) (lf 1130537656955863062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825377289) (lf 3506557) (lf 127555697705016) (lf 3825377289)) (node (lf 12416639157) (lf 954863182198259728) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 9150593965840568942644) (lf 614427) (lf 614427)) (node (lf 69826975162455) (lf 1071957876786708536) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100617059360903) (lf 12886237248) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 918820091125661724) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 85221547401228) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 16510050422) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 936849887092736014) (lf 13355835527)) (node (lf 105015105872015) (lf 900827140072210486) (lf 105015105872015) (lf 105015105872015)) (node (lf 1495245658989871116) (lf 123158724870216) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16175161517) (lf 1071941932995690510) (lf 16175161517) (lf 16175161517))) (node (node (lf 1225005488064806924) (lf 3440993) (lf 1107999867609726998) (lf 1225005488064806924)) (node (lf 134702322458773) (lf 819740897712504848) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 819750794927980590) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1107975678689460260) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606860) (lf 107214061027344) (lf 1107999870830952518) (lf 10478164998020038606860)) (node (lf 516139) (lf 1117004865827602448) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 8855401025763917086774) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 1130534361507938372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416491657) (lf 14362894422) (lf 12416491657) (lf 12416491657)) (node (lf 97926681079912863791333380) (lf 95669054717996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130504670667014152) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 82472499068936) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 78074720927756) (lf 1597575)) (node (lf 11611234443) (lf 878300894926897196) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 116559910174766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 698140415009931276) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3178821) (lf 9002749779680795328532) (lf 13624270987)) (node (lf 62126769446929) (lf 1135012670153392192) (lf 62126769446929) (lf 62126769446929)) (node (lf 12322848423038629232654) (lf 117661971955796) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 891797948303196180) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 3285391) (lf 127554489745446) (lf 99516339626131)) (node (lf 135802102669491) (lf 16912449552) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 8855446057362144362542) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320661) (lf 16845684774) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29140078338053) (lf 810737553593761820) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 10469621788) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 7822338331533634011208) (lf 6510338127) (lf 6510338127)) (node (lf 136905775554793) (lf 13288562758) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 1098992667683880972) (lf 4630683653)) (node (lf 97318390243469) (lf 819750800632234030) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 136351522422836) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605860044900) (lf 1071941932861472780) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 3375437) (lf 1044949472692207636) (lf 95118293049477)) (node (lf 3691421747) (lf 1144024269602144328) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 138554572243056) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735783) (lf 1130500273559961622) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838921751) (lf 3424633) (lf 134152230699056) (lf 5838921751)) (node (lf 1515577) (lf 1080959575597105168) (lf 1515577) (lf 1515577)) (node (lf 136354475966664) (lf 9150485879449511854132) (lf 136354475966664) (lf 136354475966664)) (node (lf 9298276040563618382004) (lf 11811553307) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 56628540203047) (lf 11544059948) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114341567) (lf 810733700068573212) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1117024657037197390) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 1130538761970434152) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 6789149494732342476814) (lf 4764803079)) (node (lf 61026049777679) (lf 864790095440904244) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 12885540928) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 792718756098211854) (lf 16175145161) (lf 16175145161))) (node (node (lf 95667109314694) (lf 3408215) (lf 9076590800270807924758) (lf 95667109314694)) (node (lf 64324987297813) (lf 1144030862041055299) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509764628) (lf 8855337969871575646252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 202317723664432) (lf 16845553686) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 153935386148872) (lf 3408255) (lf 936857587298123844) (lf 153935386148872)) (node (lf 16711622839) (lf 900825483422728208) (lf 16711622839) (lf 16711622839)) (node (lf 1810587) (lf 7896071254737473241142) (lf 1810587) (lf 1810587)) (node (lf 113039213249465437307715638) (lf 1130538758749208632) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12416508069) (lf 13422362691) (lf 12416508069) (lf 12416508069)) (node (lf 1597507) (lf 9298077833243826683932) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 90170356359204) (lf 1990891) (lf 1990891)) (node (lf 140204310388927) (lf 936825697433911304) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 936856484162600974) (lf 7305658333200028598407)) (node (lf 7010555477762724118670) (lf 1008906383028650038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980293) (lf 139651399532616) (lf 13758980293) (lf 13758980293)) (node (lf 16980517093) (lf 9529679886) (lf 16980517093) (lf 16980517093))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 134150485868566) (lf 82814444134824463330082835)) (node (lf 1098977826827436180) (lf 954848888546885648) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65427317907479) (lf 9371765740242601426990) (lf 65427317907479) (lf 65427317907479)) (node (lf 16309182643) (lf 1130500274633703462) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 116553870237712) (lf 135253218738246) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 136347495546896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 9150593966940080570422) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 13153894427) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637881009) (lf 15033983072) (lf 15637881009) (lf 15637881009)) (node (lf 125907840344261) (lf 109962706092076) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 891787497707888648) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 96766150443016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 936830095748923404) (lf 1335443)) (node (lf 8633859947400709554314) (lf 900814488306475052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 136351119769646) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 747682759690207244) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740152582155) (lf 3342661) (lf 6789194534027151147028) (lf 24740152582155)) (node (lf 11879702701) (lf 954873077803057219) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 138552693194836) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574799) (lf 1044920335634071572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670533) (lf 3457393) (lf 936849889374437424) (lf 117108525670533)) (node (lf 135802102669479) (lf 864785690750451728) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 9150666020136072118318) (lf 16711868629) (lf 16711868629)) (node (lf 134706483601589) (lf 882802294390292528) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10773348927598900822020) (lf 918823944650850332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107757) (lf 131951865233436) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 9371909869724328706120) (lf 8523604047) (lf 8523604047)) (node (lf 16712130745) (lf 138004682899566) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 135249326424076) (lf 11074084997)) (node (lf 792728653582860428) (lf 918829992434565166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490512009) (lf 109963377180726) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860028488) (lf 1107970729880502284) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 774704907278172292) (lf 3490125) (lf 127553281785876) (lf 774704907278172292)) (node (lf 12148170899) (lf 1135019269370642508) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 139654889193596) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 891797948437413910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117657878806662) (lf 3539321) (lf 9076680890955053170744) (lf 117657878806662)) (node (lf 4362543159) (lf 98961281417232) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 954862082686828596) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1130511270958104632) (lf 2023543) (lf 2023543))) (node (node (lf 10847144912192639614982) (lf 11677491246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1144019871287656622) (lf 9150395794262824747036) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 843877) (lf 9298167936022699835476) (lf 843877) (lf 843877)) (node (lf 1711436586065756252) (lf 1108016360619688046) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4764917767) (lf 3211569) (lf 7231916388498450808846) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 954870335466537012) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 131954281152576) (lf 15772262603) (lf 15772262603)) (node (lf 1958123) (lf 882790748645785614) (lf 1958123) (lf 1958123))) (node (node (lf 11678113926) (lf 3539287) (lf 101165136543766) (lf 11678113926)) (node (lf 93091568025198314593222676) (lf 1135039058432458864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 9371864818334892130348) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192074449) (lf 1130504672546062372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221195) (lf 3539327) (lf 1071971073677705284) (lf 221195)) (node (lf 16711688377) (lf 1116998268757737488) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 8855337975369133785142) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 891820483057057819) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11879637129) (lf 13691805772) (lf 11879637129) (lf 11879637129)) (node (lf 680003) (lf 9150539909450900865052) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 16846028827) (lf 1990819) (lf 1990819)) (node (lf 1148555359906676926) (lf 9076437670186895654920) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4899086345) (lf 3473723) (lf 108861181181966) (lf 4899086345)) (node (lf 8781505959783715618958) (lf 1116999922186387510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432133) (lf 123158993305676) (lf 14027432133) (lf 14027432133)) (node (lf 16980517037) (lf 698140415546802196) (lf 16980517037) (lf 16980517037))) (node (node (lf 12013723795) (lf 3342691) (lf 13959987236) (lf 12013723795)) (node (lf 65424767508531) (lf 11677319184) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248672278) (lf 9371810776238875213870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415253) (lf 891803996086911014) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15033958556) (lf 136347495456784) (lf 15570960488) (lf 15033958556)) (node (lf 2056383) (lf 1135023662652096528) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9372026953419035902006) (lf 8389369885) (lf 8389369885)) (node (lf 9150697582724241866934) (lf 114362497417243) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1044936280432230564) (lf 16107724912) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7822338331541218279556) (lf 117659287601196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 114359612276744) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 107761266884616) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p39698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc20c530f8a2210520a2c5550aa60eec3ee4141828a004c0a04bdf8ec6497a39ec0f902451cde387870917bd1a5639e85c90e6d1a4634a85c70d214c363d6857b01524a0c115930b929a2136490884c9b171c243858d8a90a3225442853098c1618ea983c20b04bd4c1630181b0a6070ca419081fea6030a543fc52ff8dda1cd297ec5ff0e694bee18d831707194be61dc832aa5ef03e409f52f581a21a8c84151a984be1ebc8d452f3910e242a978c5fb23d94bbe07c8128a5db048417a52eb8cbe1a4a974c08f01ad1e0604780c28efb1df42e88780a5cf063c0e9c62903a511c61da8470a5cb257c441c377112a220a971c30f12b221ce49c8872a5c3174439d52df811e030296ec16502c2030225bc4b70df1249e4a18926a5b7023c06c52d98322085c01152b980ae4ae296bc303037d4b5612086c4a5a700542f052d18c2e4b3e1ed840aa59b0f6c030840c906f20dc494c91712514b2e15e838ca5930e1c11f52c780960492962c18f0c4a1782888c05500ae4442961c6c70ff54b06080850b09812d169608b450e0e2d02960c7090e162dfa419c08110664afe4a187fc90c324b443052bd8c7206f495dc6c7120121764a0885ca5730f6c20592b7810222844a087fa92a7254c4aa88c8a56b085413b52b39ea60b4475352b1899e4abe4a588cd927223328d2c7ad23494ab61f0844b0082100a955c5e10f721bcc2b44d5586860d2c6aa52a987520f123f7c7ef11da16ba953c94b126f1e3c3f8c7f1126d4a961ca87c0a54715c43df52a187b20fba94fc941114106760c2819c8f831eb43e0529d80ca021a94dc2770d894a663d6839b0f814a5e30c865aa51f1ee4947529585c60e32949d1b70d894a46118838ca51f1bbc2b4528d85a217a401a819ea5171cc43e340c981f20492062c0c5001203222c3c58707ea1222944c7b70b4a1dd43ee52878f6e1d643ee525187524942396c72d0e361782942c7af0e8a1f2a941c39f0f894a062d883c924ff23cc47a8890a4fb1edc1db85a30fba18842c1865f025549ee2d1927488e30854150827c88db11b429e8470a4f315b42d552778af6469293ac7b7076e1f7a939c69f230504ae3da87c70dda17e42f04127824e002c095527180960ffa3f4c019002603623f3c0050fd21f9a937c66508c549a603992688ab31edc3ac87dd0ab21be2936c5b10fa249ae8d088ea903f24e440f526987c6145c313841ca4cf0ef43f052658bea0ff2931c6cf0c0e18f2930c5e9033948d61f19234a4bf0eec3ed525d89d214c292dc13f0032036292cc1810b0a05ea92bc2c50719495615e832ca49f493c06b5253809604a2928c3950791493e00c813e97ab2504480417782c205da5d7cb2717aa02a45d7524d81f2050a925c39123391f863db87e0882f0f8c20b524987c206340268022a48f490c31d481992862062922ce711cde15a2921d23b12054906301804d08012276474889ca47f04f491ec01901ad48ee4a18832a4731bb43bf44178a2610dc20b52378c3a48aa91ac513086e106a919c0fb071948c607c883b80920bbc09447ed8fda20ea04dc165013548be04b80d8a45b0f8c20b522b87c61062914c623244f18ac13c522387c6488a3dfc7ad0f7d256e06c8019027923164ad88c4a44b197c36052238c561062910c18f03a5487e07f813ca43b03e409e521b823e0464011521982ce05f290bc5d70e69485610a827ca4270f8c20e5211a40216c2907c3e30c561072906c18f0c56074a905c581093a1222904c6970da5230e4aa88c2a40f1bb4399486d8b0212223fbc7f710d948164a1889891ab255446a5203904e23b23f9c7f31189212e4a4884aa403468c47651ff91aa25544a248dd91ea23728fec7f111b147ee15283d4a3f322744748838a3ef219c49c88288fb71edc3ed51f59132250c48151f382ca03628f8c297051a2cba8f7c70907361f0a8f6c65f0d1947668ec86d2a3d7219c49c894aa3d3085413c51e78c36196a8f2c5c50ef5478e2e885d70d8147862e285c70d81477e8cb894ea3bb18843bd51db8daa47664a989551231475e369891f8fe6247a8ddc39d237547568d08944a3a71ebc2cf869f0f95473e1cc91cea36706440c9838ca33b1ebc34f919c99af20f44a0889696d346cc5b4829119ad46b63d691aca3a301ac06c51cf8f5a15fc38487c2a35f0e9c8d751cda33e0f1a8e5c88b104f25244134813912203bc3fac7f5102547260d1823ea38f0b748e2c88b10cb252443251c387ca0f9c2b451c1856e0b728dfc4af09a546f625784fea37715fc3e251b9857a46da4a3c947129220728dbc215071946d60ad857f02d946ce14982971641467e8d1888a8ff31eb41cf86d31232246c3fc87ef1186251c3e28539233d46c63fc88d509fd46be15b830ea35b15fc3e151ab8bfe100a364c8310d8f250441e40df8d8e173c36440dd81ba004406f48f992be0f14449c7f71125216e3fb885a8fcb1f9447c85c2a35346a43e8495b9242256a8d4c95b10af248442b485392aa214a8d3c0f90045469636987c51236468e4a48946a34325544a9519f8a7a126a8cec3ab0b3e1f448cdc3c92333254c4aa8888a32f1fd4416519581de2dbe413894910192c9e5b78cdd014e2c9a5b7c0a501562dba1e6c5970b610f2e1e68363079516d614686a30da916ce2da85390b65464e19f83a70795) (ReplayFast.packedGroup 6 0x256e035924e92ab01ac4ad4949873e08aa4a1c3e12799250602893aa92730c0c9c5492f80aa4d32490c3e12651245e3d2937c922b01849bb491387b64c8a488c061271d243e0c29260921b1eb494148fd8f6a4a2a47ad27d24f523ce2ce928482db056c0b641a1830a06820cdc1850335067e0c2819e82df056c0b7417182b605c20b4c15b02d105ae0ad816a87db0f641f643f387b20fca474c339235d07060c381c08373061c0dc440d87b610320dec187037906ee0c381ba8f9b1ebc3e647d38f5e1f4a3e7c7af0f9d1f2e3d787ca91cf1eb48dd48958f5a47ba3e1c7ad0f85103e1ed840e8f8b1eb43e247d18f5e1f4243cc89510f120be44a882e904722544114815912a2052046c8f50119234647a88f2917f23d446848b391ea22fa443c8f51165208647a88209007221c40147eb91d21faa453c8e9114d22164908884917b248445e48b1924222c2408c921102122be49c88ae90cf24e443348819292220240bc949102d1f8e4a487e281ef252407b48b9929222e2470c95511c121f64aa887c90df255443743a3922e0e8a472c917125d201e4a18806800b2504002465d922a1972471c9130cb92386486865c910b244432e4881921e19722e1c8fd0b851546472855090ff239c2a8487d91c2154240bc8e30aa10e8e44283a286ef22041bb480590fe0dda3f1c87d06ed03de40b80f6811b201404640058fc600123f5c7eb00094f462eb868ca79f188c20a539380b64e4a9a8c06126a10cce1f18332a6230f8c9885305831a4c1225bc7b9096d4b061f392c0a5a30184968526f87ca49ba938c3e124e1105e0398416a4cb0f84932523580e648d2082c16302091be63dc86f8843f064410f47d98f6e1f623eec7b70fb91f7e3db87de88c70f9423141b1831a06c21ffc3e107fd10161f084048f8f1ed43e3441b87c6106a164c193059113061f384c0a35b0e848d6440187c210021fec3e107f94e76313939c84c70644131528987764a22906c075241949061f09240a79b120420053cb87020dec19653bf8d9a1b020dfc60d030e4efc0df53c980d248aa9e3c17302464f1600c80bea78710fc9bac06926bf188c91552bd887e0f8c288833297ab197c345483d8c1620f45ea9308a37317ec9ba48a1877246e2416c82d06ee23d44404847910e211a41ec18707b620f445081bf26be103295dc4ef0285236601e929c862b0c541c6489980c6021a265c00901b5131e0c382490d9e4af2205d2bb0c710fc6310865f0bc10fbe01b83db107e211c4a18887113222a41f783f1081a102c26584c70b3611642a888d909fd4f063c592d7277f4aec31d53bd8f3248e29ddc30509f23572987c627261d4ee647688cb9292232a9b6c79b26d94ede8e583c2a76b18a418f9312a7670f641f853b1830e06fa9c1c1870c1a4e0a131c66304c54d260c3939304ae4d229d7c0e30101074e038818f0652074a20ec3e308394cc60c39330a75b139c299441d80ea107246cc8d9127223929d5c60d26994ea60379212a74f179c30386cf0c714e9607480808fdf1fbc465536d8dda17fc9b653a3846a0e32907c075241d4bce40192f30c714e86979880291ff211c2e1888711fd4c6e039931aa73f13742b4441987c610629cec3e300e6145c20d4419883e10629c5c0550c2a1e249c5526d8b3249b29cdc3c102f520264a08808a733217414d429d830e0a729a7c5f5269d24ae4238711110e24aa9a7c4e7269d21ee4aa887b06ed4d9e30e9366a69b061c9a648018102185c1ed88031002221c47488a9108a103409b9350a72f02f409253958dda1de29c9c60f09264b3a9c8c5d70d894e3e1809350a71b00f4043538ba5ae1bac498c7551262211a9c4c4e90a6d100e1f0840281ab0354452c80b11494e1e2e386c4853b06f414e885d90ba20f29c2c03b010d4e0e18081bea6eb0f840239374a7030d640bd537f8a2a0c840a0537d85da13a439c52d7830e4b5a9bdc17302f54c6e30e83e3087a4c6a9bcc5d30baa008a9bbc3db06164c8c9a8933da67a229a219c3e30be2011c2199375890e10029b3c5f526cd4dce0b980430181098e1318231012a087a9b8c7590bc14dbe36c93629263221c49848fb928623ec2e15291a5221a3a9b6c4eb05da1ce29b5c18700aa4b5e30a92d6a6d3197c34753678866196a9b2c3d9005a0fc29b1c65f0d894d8636c86190d894d7e277935d85f6050a9a7c3e1269d4d6e36c86c4a6b34cbc3455357843a0e3295fd2bf11314d560c38615061606fa9a9c61d07c610f420c534f80964d3a9a8c1870c2e06fa9a7c44908054d3612381bca69709040705349914e4cf40de534782e6032602180c8a68b001c00b85ff09ca100a9a1c4e702494d0627482ed02514cfe3be877f0c4249ea99ec8e910894cee11d848701854ce63108783266f175c365450f8a1e142c2b453358c764b3c999d29f12014cc612481bca65f175c399532d8ef61af42f0532b80ea488a994c6ed0bfe1782993c5ff09ca4ab28d5c3e123554b7e021817325bd4c961859314a647184c27c840ca64323a440043338c4e01a420d433186620de4199531f80761e02946c18525194c560c39314a63b061c18181bf257618f2496c187048e06f40698841101724b4405531b8a26106a98cc00b000e04f298bc007027d4c56306805d037d4c4e376879b0efd10561f18414a623)) (q (ReplayFast.packedGroup 6 0x555e3a291bcaaab168caa9c3bd0fbd55468cc87ceaa9f0274237554d8d2e06cc1da8278aa97214c12c55498ae22252aa3c20b050e46eaaa2d39d25160cb2a87d50f1295550e1d9838caa83169493a549f84be527c24d553f820e535aa9ec7c728e317e4a38868eaa7715ec3e252e58f5e1d1c15b92e50f9d54e614494d0aa6f1bd4a4155358f1e52b43e755338ec61f728f5d1eb05b525664ac894b294e14e43e255318d421f32a97c1c304f154b6429825ea94b1664a52552b84160a2411555298af61f0aa93d1a129c554962bd890caa47224c460551b90962194a8d552186da0b72a8fc655040d547622c846eaa3708ac1ba82dcaa331c943e355178bf24da2a8ac3ab299b1a7c2cf94ccaa27027413c827f04124c7c116819504015446614870905b9543e46684d2aa1b073c97c550b8fd6170aa84c76d0ee6541e33d866f0bc153862ce94e0aa0b0eac3e754e38b3e538aa58c9512961540e068908caa030e6c38787c2a9ff526427f54cba99a1b4c2a294cb123553f6468893c92a712bc3a284d312a61f3aa74c5830b460eec3ee87df0ce653a2a7dc1a305e153e635087d0a9ef0af417a54f58bf6100aa4ec5770f1e52743e154f3878a53c68cf87c4a9df160c3e354eda92e11a2a75c45908d152ee1cd94bb0f8553a6310812aa9cf20bc46954e5912624faa71c69f0fa153863a287cea9bf0e842bf87c4a9bb068c17954db923e1b52a6cc70b0f1d535e37d82f49abb1d1c6ae54d588b2126aa69c06d0045534635094cca99f1d1ca538707295d53368ec87d0a99722e423754c987623042a63c6210ef153163138414a9874a3c39c54c18d621f42a5fc7470ea23702a5ec10d02d952ee8f582dca973255c8d18894a96f1f44462849aa96b15dc38387c2a967167ca5354b18e0e46b2a57c78f295b1fc44ac44db89b615a2a55c7510f9d52a609b830ea94f0ebca52c7470f9d528e15b887aa943526c2354171872e15d4055811302e1527e42d88c6a93b1fc44a5549b917a20aaa4cc8dd12b9525e459894ea92b252c3f88794a927118c2b45491929a22f4237548f847e0864345548d80964ca2a45c4e90d29432e096873f065d3fc60e182769fd301cc9164fe7a1963fa4030805f1fcd3fa68658ff100ba3fa2865c05300aa015c86553d78bde50ba220c44127ad469e03591a6a913185c0de5487a5961ce2a42d42f01d220caa41c0fb05915206a30838ca47b01b4a0b414780d648f40a3547f80d604faa3ec13726a151ee01580e9106651a2a3cc27301c151de2d187dca8eb01bc9af53ed899a4fb21f7c2fb07de4ec243fc7f310fd51ce3018443128551c62eb873884ab022406942518bd200ac30680510ffa1fec91d86c7121e067c4a0937727620adc1cb825104aa21ec424822aa72317449c854578c06515aa37c38d28db1bc4164546b91ae13ea1ffc04707fd4f9e21893e6a8d317a4a1754678c060134202526f812649baa32c60b084a00ac979c5e925e5518e10f838ca8c3199c10f545f81fa1302a2ec5d70b8e1ce2a2dc5e90c0e1b3ca12942ea75f009c02893aea8b3144c218928aa8af013420152f3a5e60202286d1f52541141e28685070ad151562178942a8a70ba409154518bce513a9edc04b27b5250e0238942a89f4ecc9508575095e513623788bd10fd4cc63089330a8971844497544785a6511aa24c5ef254150e630e9438a87b184401380e32879511e2f6819ea88b0af41975443883e5072a20c5bd095550fe03592daa87b095ca1dc081258606f2a1cc4392621132e2658086a86f0164364934ca86b13bc2de8534a8674a848fa8638a863019c9c2542f806208940ce542d806e0b440cf542b80ba0c049d854298a264f62a13c8cd0aa1509691d89030c71508e44f87ed033d50860b9817ca83f00fc043541d8bde06748fc93b2a8370064094541990e20c3a9aec6c726964d4400c935ca697185c03086c7269606f2a0bc273273f189491044e389c64e7aa0ac2cb024d4ef631493bca8271c542f053bd86524ef244dc8e5113508d611a94118cc65002a07c3b307a950362d7881711d9035602d9393049e0352a05c2bd05e1502616284b6a80f08742f044eb89d6101299ac60b0bce4cd2a02c5cf0d15500e33394018122087a98ec62126394ffe2d4817ea4b305ec92c8176a7fb0eec1c653fb8b5205f29fcc5a903014fde2fd868aa7eb019497b53f38c46484a9c1c05d27054fc60b981269243197c490411b823604129f7c5e50f1a18ea9f6c5eb27654fae6368137187d4fa609b840ca7cf139c20153e58bce131a9f1c04127c301a404353df8c361e5c9ca53dd8b7e4a8231fc293233918f631f85bf0c7900be07a802f01121f9a9edc4eb23554f66034922ca4ef1e2c93b53d780d24a129eac2c702094f4e230809a9dcb3b8c7728568a79b0e0419a53c78fd621129e0c065253a002c09f53ab812611e4937538fa692179c01b8903240a4eca9c5c60b259d4df602c93aaa6ef18340de53498bce18e2996d33d26a14c3698692d0a65317ec20053238ca21e743d086f90bc14c768f18778a52f478494b530d9152211c0de529185f60502945c62b08354a1630e841aa50717e4948527d8c424cb2496c059125949de306931ca4c31eb493b524f80864f1a263c60d098d48fe30693c0a3df183c9a451bb873e4c328d7c06b247d) (q (ReplayFast.packedGroup 6 0x3f3c02895ad1cd53f3e2fe936908ca197c36d8ef11ed215741be80810ffa1fec902929f254216fc2f58fb32b623e14aeb84ef0d821b143ee81c30dda3f3c3bf522780925622497c6c7125e39aa6fcc4671bf23ee27e7c5570f323ecc3e385eb0d16119495f4f798c321b026fcc387047e076c36d865f1be718645abc38706fa567241ac16502c6492420f935f1c163de42118f9488cf0e1c0b1816508ce20d45ab8df3249208fc7784df3883e4d7c6f98427084a21fa6f9cdf9084237ca5abcdff070e05940b184671f1a492411f8f3928ca38bc87f822515f920d6233816302ca2d5c41a92491f1b37fc2138f64906b2d5c2338f391c16058c0b28427084a51947b28e2f1f3a43fc7c083e10d9e0894a34883510c20a6c1248f03031e51640118ec300963ace0a48e9a96af119c20f8f3916ae382c21384251d66389c715847f291a578a759c1d30c5e57ba0e9c0e90ace15742ab85631dca3d847c482250bd251a42fd95c908fe012c1fe86cf0c0e20d491d8e9709ca21844818f8d0536052431b87870482092475f8f9103a63bfa5abc4671c1605940b19249084e3de2590c38706fa059407092272621119e79c816302ca382c7d58b2124922d5c01380e908ce3f3c759860b00ae02043fe87fb2642481494f89092bae13bc8f992351eda179c9d9863b098616f43c28530a46b4e9c9c98e5e9f9f119c7d58f39070e0df40b28437245618ac13c80e12b463042775c05100a648d47254eb381d2009c0b2816324923e247b093a70bce240c484920526424ecc04084c300aa014c7e78eff1d7e3a5c09e814f2b65119e7d584672b623e5243fd5b11ec1119e590816502c649247bc8e0b1e723eac5908b5701d2009c30592b900ae02043fd929f2bae166c99089090d8e1ff490286970bfa3acc2f393b3254218ec2618575095e119423391f310fe250432f868b1e2a1894360868f0f0a0e1c2ae837d0aae1f1c3ee86ed23921ce243fc1590936374443f4b5782ca058c9248f391c4e00b47758e372b624e845ab8e2b0c16015c95b95d69dd73ce436793a12bc12d5e01695b127423bac7154b219f563ce47058387047e2d5c3678b211c3a38dc01595b11c56182c02b93a101021fec94f95d71dd6389c778c5fb2bb13bae02b860b1b9e056495c80810b361ff48f992051c1e1234a284b219e723eac7058b21282e015ca3d8ef096af3eac79c8e0b0c5e2d5c01380e91dd6505c21b95efa4460802775c60b00ae2cbc0409321121218e49a485e30bca3b84775844308fe57b627283fc96af3ce45908b57274347ccaef4b21ab622c82759cf391c161b34adc94651c5e3acc9d094172bd72cbc87f55e9a3e63942a0bc62f0ace15742ab85631dca51eca2d805500a2014c7c48eff1cc63afca0b831d040d579e7b08b2f1dc14e86a32816302ca49247b280271f02182c02b93a09d673ce470595b91c5e18bc75986e8abcb3a4cae781491d753e862eb86929d671b34a3295e507c6009c0b181650cbe188c75987fd264248144848ef1031a17f492495e70bc23de49a493ed0c123e843768fa4abcf058c0b2818d0046012474d4eb3804e4ebc040805500a6573c75995ad1c955796112946928f620d4028805310c20a6c12095cf2b42392aaf0d5e107c6058c0b2818d00460124af1ce130292573c70b55e182c605947158b570c16015c9248e27005a4e869d09348a8cb03a47174b579c3a38ac597c05728c92c868f984371e720e1c1be838304fa577c59795a30c56488494592350a220cbc0eb8353047e2d5c1428b20abbf039c0748e0eabbb018426355db8112039406ac49301a9576623f9368abaf015c2064fcf82c6058402481249f873f2c7e785f90dda3f0c78a95d58cbe4b12ae9c3d502f557462fd95c6ab9f058c289813eab9b179c2f48f1f009a3b6aae5c1612b6e3c9aae4c5fb0886571e23f8400ab8b1a34ae1d5af0f8d57061818a54a6f3058c0b29378ab7f173c34955bd8be21b8c227865aab7711242ab86e308fe56bc3e38690ab730584adbc5bd02f956be2f995aeab6b47cc73555b3863a3d02ad8c623086e48aaa3cce6328f23bfaad7c7a10cb54afe95092bf010156b60b2947890bf48ec42f55aba3e609f279ecebb1e7a56a618e9318ab4f3a5c0a78f409dbb058c0a781491dba3abc18e813ca7434e8404055a581c24912ad1d5a3049e091c78555a38ace15742ab85631ca6092492255a182ca0382acfd2c301015676362959ba3e609daa12d425121d23f62c488fcab3302ac0b755978cda19e42f055958ae247343e255938b221f1c38a9582ab2321cc446558f8f7619942b4558d8322063c13b558b8ae652f2ac4c2ef2ac5561e10d827cab0b15bca8e55838cee19ac2f055818e3a1cbc2f0557f8b325294abed26b0b5d46a610580d1235155ee2e885c50e7146a614383b10d6246a2abcc5732ae552961d794a4aaef15ccab992030b6155d62d980ef06cf205447b422f817205da114c22f06ce08a2ab5c2a72ad555ce1ce80a502dd55c68ae9005084645a29b4c6db26d155be2c5956d8e461f1aab5c1c304f555a60e48330aacf19842315565a4de15a2a94c57b292254a2aaec391050a5572ab1c601036155863b0827f8b4a1f7213dc27f06f609eaaafc56f121b4844486555d841608aaaadc1c30661556635d9552a9b31f3ca56834729b1) (ReplayFast.packedGroup 6 0x15741be87dc89233e0420f84272b6e3d82246c921167a038402780071bce3ee4212860b1f9e01c4246802701024ae43fd9321253e24246e78e570922399c73795c9246912460388e4b0d2e12426e7c0e100e2124c76a8491809e244c0d9860b002e12440eb8f5a89234fbc7e1448d8c1610940ac8dcf1c1e4e643fe87fb240a4a7c967840d091a124471795c916ba514471353999c2e4ebc0a68e229f9f03840038fcf25232d7401395c91c5d3f3e03c80e100ee182c212804f1bce02043fd86c7253e10342778fcf2522394a7e7c4250c1603840278de701021fec94f840d09de1b1c1be838704ee01e403b8fcf1dea4a4694893509f9f10942ae837d26fa3f3c781865f0db6523295fc5e725412a9e0e286c492432cf4070804f1bce0e1c1be8aa703a602043fe923b257e24840e28276a57f3e1479192bf121e3b8a490c0e100f208040e68de7009e2a9c59e81d301021fec94f89212732512c597943d28f61b3c71b53998cbe1b1436686db2bd524860708079040207340388de7009e2a9c59e81d301021fec94f87fd247600547958ee71c6a39ac76393d7290a576c4898f690bda3ebc7da89211f65074e96480e1000e4e640e995cb884a571eae38f9a83a7107c7c28e2b084e3e047b08ef103a5571e21284232b923da2a25ce5127263ba2a1ed3991e46395c7958f2f0c0e4f9624992b8967b038403c8075167a0802217c42f2ba13ace3089331037a095c72b4b3d86fa0384037838700ea09dc039804f000e379c03c8205167a3aec95b8eb31e5e3c7c77a8e571e563884213943c9d673acca258e6f1cd6394c9f28e5ea8974ebc3fd93210d8e2424ae1894128963ebaae1cf071e164e9c77d52b7885e56da75dc65f0c461b6c3624eb3883e56dcae184271d764adc0a48e92967b01e40708075040a01cc0038de71e722cf420f80792b863e3476194f509ce3acaae1cec7256e052474f4b3d800e013c03a806f0113399c7178f03275e02241238b3ca75f02049d79378ab7748443e255b788fe4902ad9cfcf1de956be038813eab571b74ad5534380964d0aad5c62504ce4d8aad4c48325b9569637285f10d1d56762ab86910d1e17e43e3558982c605942ec85db0045523606f87dd28cb18843625459807a0492a0bc12f0fcd2cf6a0b87fa963b2c740558b3c974f17fc5d354538d920672240c04709024b72a20c423259d50be0b18165031e01d401148338bde00e4419819ca82f202406953a19e4e3e749988f02a7333cac2128f22964f21344474af9964e2be26ffce671c5e038c6ff534382c605849a1538182c205ea42fd46910be0a6a0bfc5bd02fd4da6124939926614d7e9c081b0853b4e6c14e4de7a6be572c9b48de72b7251929bcc16302c200a455394531c254da69af95cb02c203a4adb8dfea6bf572c07080632b72399c0728e2ea58730640688c8a92df00e42f7896f27ad03860b0817d0b7a0382223c5fb0082111cae3496fa3f24a82070c0e112de05841be81e32ba54afe2b3855d0aae158c71582251dc937e632f936096370e1c1be8df892df38bc79c896f01ca47cc733496fa3e63c0c71780e11e720e1c0b1837d02ca09dc733824712de25b4011803f047e43fc1128b1a81c303847d552238be2197c36c861916ae1a32701c567070e15741be85570ac6059413c95a4965b47cc9224b2183b63bfa41acee903e23d3a233c16102fd106604092c3266103d638a87c681c3119c79c8835165a38d47d78e03004e03a407080f524463c1c02a9331107e211491d93210102107c5908e6b08324de402580491ed24f5c773522387c6058c0b2818f0c56008c02580491ed23b9c9eb8839264256d420cc419275d03d60708b2d02c6059421b80f5249257ba07acf3908ce2cb470180e1106a10dc5908e351cd63ebc74f8f6901ea488c78340f587b202240288027030e4cc441f87e7082e03d476340e188ce2cb441a838706fa3e14ad580e0a56f058c0b0804928a50426ad48ec681c3119c5968e03106a3ebc71a8f3902ca4adc0c781091ed2108c07041099e7238d41c3816302ca0f842fd924908fe008c11f804b174e0422070d5db01c239aa5d3c4432bd9042674f8ee7044a061402b83db004e05841c18fb305ee17b416b942f19922e9c08488310142001295bc83508ce2cb47d7860f1c06015c79c8e3501d2009c0b181651e0e09240de8845264202042118f6924920802596cb2d1c153f3e70f8f0b1dfe576c7294b2d906a47cc79c95df070e0df413e816502c62cb411f818d034a076c01195a312dd37e613c95a096bb009c0168e26965b3f3c59686e328812cb66fc85672416485a592cb2d164a2c7c1448b5c964b0a141468b24a42f05840be5111a42e1a327e7c6e30aae1a447e787c6965b2cdc58d829316593f3e22786e30be21a3c2e795ae9bf31b8c2f8847f0d1e173cadd4df386a20bd2544c6c9037920d66fc88350cbe1b6c2f8868d0c322a2420f8b578aae570a553c02b004e3872544c65f0db637cc0f2844f0cbe1b6c2f8868d1be6063c30c8f390aae196c3e3868d06fa1c541ea85e114422a241498aa6906b37e477884671e7238d47018f69004e03a441a8ee727ae17bc41c932116ae52149d780551cd656b47834b57883e108c9af8f84906b380c41a8b570c0a188c31291111e0e02043fd91f3125d2d5e32f86db16ae)))) (q (q (ReplayFast.packedGroup 6 0x566c75d448f84a2179c1f481d300f2123c79395a9008a0802247d1f32b46123c0288af301ce0202579c7fb26421b1c48493772b85123e729848f10030154263425180020f8c0e9942f008a0944400807500f20e1c0b0837d23e609f4906820706a605ea400c0752b5a56c479387ff81ce399a3d8ce8b01ce3912128c1d300020f8ca178045008601d42f382510f623a2c7418e9b274e120c751865f2b5a1b6c722805110660884ace47b18002074c2f387b10ffa481491d93b300ea0f8ca1780450bce05623d8c62b00ea059404080d900a23bac733448f8ace15742ab85631659094600389031212481491d93212766020402981592b9e39fa0acc29b1db903567708e930bd23db43038639120648ec94681491e7903267708e930bfa08f40d882e9040900060e9800101920564012802d01a905660b0816502b20304ad480bf091e088411e889f04a243fa247c4650f61120611e80be82b3001c02181590902119424792050f634afc20c4159808a010c0238007013a159c2ae85570ac6088424792052476243c7728ee102b2039caf4448f891e058c3fe88a30102039c3d8860b081a13bc8f9813f1c8a052472547b1a3e6398a247c16500ae0154028947889030584062429b8222067a0acc5e707b2056402b860b01024ae43fd929f081a373c3d887b31bae06143f240c99e46015c0b081651002032414d42518fda243a064c60b1bba02740ac8161008e0114ae68f1f1db603240628221121e20c441c929f113a4b3c20692a108b2166ca2840c989063c9a000c1d3000203247918f2f00ae0a6c0128250853756a479342518c16377404e815902c2011c0228f1f1db63c9c24180c50442243c4188839253e2274967840d091e122ca2840c98ace15742ab856301ce032412892451f3a1234ad442518c160584367825108324b740628025008e01141108ee10bd25092128c60b00ae02740ac802d274e179c4818901240a4a7c95092cf081a1194247848b25ba514400392db1ba103260b08f891f02120cad48481018a00940228f6104423b8c9d39243121d00060e9816302c209440c7829b00022bcc7c486070d9e1ffc9d385e712062424902932127660204261804f00a63afc09e831d1e82053c0648e968fff058c0b28f6107c2011c01187ff009e4bca579c09d02b205840b280570c164ae404087fd0ff64c84902923b253e24242068af31bc2380c6e78f6d167a121c4878221018d373e2cd85e71b9e4a82701cde10b3602740ac8047008a3db477485e72892373e22c944e95e71b3c9d380d5008e0114af340d588324b72000c18f02c605840b28025000200b40158b3d0d9e1ffc06a8af300da008c1f095e7047a031c2418f648fff159c0b0855d0aae158c0b28ee50ffe3d8259ec16102ca3db43ff8ee895e705840b28e5f0ffe394214dc25103a605840b2829b287a20060128800853701b48f94251870e0df413c829b00aa09447918f2f23de037472b4801805a00ac78f8edb0fff121c248c23d018d123600391f284a30a6c02a81d3013a05642468de10922001c012804501023ba41288e02892356a47ce848d80aa05840b286cf2662131c9b488450bce08849908081004a031c20cc483090e3d9214dc1d302c2059477a8eff1e161b3c5978ed9047a011406384831e05074e0708de7000e013c59e848d00da0a6c0e984191dea387c01380811e064c8448495c92b851066070848d00da0a6c59e81d3083201ac2488b5d004e00a47108e2b1c2e373c71b8e132bba05342f28e2326da38ea248c60d01c2013c0038de701021fec99086c712124ddc24882491e464ae479386a32b924d2478f449181c2013c3068de701021fec36393b105f64a7c1be806b0aba3e247658915081a05347df84ef1e9e1e7c3ef877c883303840278de71e5638d47838faf004e10620e9c0e1000e074c24895c71f0912462128490853756e414d865f01c21234035806d167a1ffc4008af31f0a3c1c763891528ca3ed2579cb3d0ffe038402780071bce2bcc422932125220202579cb3d091a0a6c3ff88010cbe0384035806d28ca2bcc77f8ebf264a3e42579c0e1091a01ac0368f031d8624547d2480181c201b41208f8101c2013c6f388011c6a3c1c013861728752006070804f1bce38bc78180272b3e4dda3ffcf9b084a3e0214dc65f01c21234035806d167a013c0038de70db6389c71f8f9510020904ae580e1009e2cf4246806d00d61b347ca85c9053638d470f8dcf0c164ddc37686c71c7624042f2863885371b34070848d00da2cf40278de700f2159c0b08557004e02043fd87ff0d8e21841008e6f091211545b28af301560a6c79593771de939be6f38b0701c21234036800700f205841028e6f28ce1a049af4e6f8a4e485a71fc0e1091a01b400a801700f217842fe82009c4f1b6c36686211f02373c0138e272b8e3c1c76389151f69389e3028425165e02043fd9321253e242431e863926921e142f28ec312263bbc7b98fc7029a13947aa82eb2af5373e71a8e171c3e38fc212891490030384246806b000e20040138e17029a4de471148019bce03840278b3d091a01b40358f95000e373cae38f0710023b1a707c6c7253e4fa49a84dcf8ba21b3432f80e1009e379c2ae837d084a182c040932112121b2c31c87dd0bca1bb47e5448d967a12347ca49218256) (q (ReplayFast.packedGroup 6 0x35402880890002074c30f841f1e7217c41be81db16ae07941ea8251038a0a746f392c916490a7620f91b9125d094620f80e12b12094212ac41f0be2197c36c87b116ae0384128c68b2372120c40041d38002014420f85f100f2094436c86190f62488c32d81d301c1094606a80510112095479c80c90492094212aceff08463becae48f0284a30354028808901920e1c1be8279083e56e440091b91bce05fe06e8b311cce124c7c040c99f12108c7b695c91f390226028841f1e720354000838706fa0f8c30e942f011203846f3804f00de09dc3ff817f082a568c2ae8f0306fa14443f08b3904a2210440580c916620584308869f053905fe00080510be2187420f86e30cb60df43d383d502c205fa044cfab01aa56a2028cf3901aa00041c3816306fa0594028849101120f8ca178439287209dc75d95a31476008c02795a92b46379c04087fb0d8e20240648eb31e2903262b3855d0aae158c71b82552489022600080d500a2124422286e301923ce42f88f612b5203846f38017002a013c04087fd0ff64814363808900da3bfc9988f890cbe186436086c512420904345887f037902262ae80c90aae159c2b1800101aa01442228f612b5238ac79c84911bce038402780810ffa48ec9eb8ee50ff61b1c41a8f891d662c82028c0c91f2a022441992db07c60354a17841900aa0144729441986fa0f8c06a942f070e09dc79c88332b12022400084330c3a4d6c20c48338112000421983e301aa50bc79c838706fa013c037827708321ffe30e936e88331ffc7b293a1005a567a044c0c91e7203540708de7009e005c7c0942f00e601bc7618089029a3d12064c0010832009c01480c916ba4d3c70940c981aa1064015802d10660324770483381aa16fe0b0816509011246015802d02c205942228b5d1dc2120c248441981aa16fcad484190b7e015c79c8833154e1ffc04087fb253e399c9c98f9c954f01b496d4833870e0df413c80dd1cce2bcc78144198b7e3ce400085f10cbe1b64553868b0d1a120c110823d21fe121c24186190db2197c3628241083209cc3ff88328833120c23280571e061064a448cd728912a9e2df80d5154d20ce02b88331ec92a9e0b0816501821a2405f4941802e4b4a490c65f0aae24822dfc0e1000216fc41a806d0c32197c36c80571bce02043fd86c70d8a0904a448f14906b186432f86d9070e0df494d86190db2197c55380e08b7f2c6c02b8de701021fec36380e11e72000459e894100e237442df860f1c6e3b2ca42814d1069374695c8dd1089e3e726e8c493089e399a59ec0571bce02043fd86c701c201b459e9331089e3c0a59ec0571bce02043fd929f01c201b459e840d00d61b1c785947d1d952cf630786171e152c6e6f38b069283101cad995a329111ec600a80170be2197c36c86190bc2196c360855d06fa4a1a246d2a123f20672222c4452ba1074e3d3823d03f9035679c800701c2010c012800101aa12340e9894116360794ad38b3d029e001c0708043004a3a8c3d88e450c1e4f9259ecf4f1cb6183c6e84b1b800e4b6c07041d38002123430f800701c217c432f86d903a5123624680d5000e038400085f1167a001c07080471df63bfc21180251e162c6c3078e531ba3039c9f24b2d8aba0df43ef448d81aa001c07080010be225042468b2d167b197c36c861903a72cf40e94dcf8c2e4c3259ec65f001a003c2ab89210d812cb60d98025000e2c6c7338af380aa06cc07380810ff61b1c9d0448d800e0384227848c9283001c0708047083e24be24688019eca108c7c0448d8dc6120c2534251a66206f430a8fbe83a71a2c05d868c81ab035400041598bde50b2084c111021e2bb206ac00726a5000603c81d30002107c8dc80d5084a109c7c68f612b52001c02195e481ab00040e9841f23723da47cd95a908463e1400380431d3e0524ae78ec68003074c0008f2b01aa3da401681091e0e05647c28251000e200430b80550102123449787fa84a3000412881d282b300040e98159000e094243fc46527b905661f1800103a6058c0b281591dce123e0c68045004505660e9810900023c1c795805501aa3da4016880101021ff491d92050bde09449d9819f0086044474f41098002074c795848f07c650bc03a80431d3e20040a781591e92014c084480181ce56d20acc00103a63cac06a8f69091e0f8ca1780451dce17bc0218e9f00ea00b404087fd240a48ec0ac93b2891f05840b28f85091e3b9c11e8045017d123e06a8f6904a2001c0218e9f091e039c96d8e6a891f17bc02b802d0102053c3fe87fb1e92481491d929f27664fb40cf84c31f660b2c2fc87a50e721bb47da891302110946ad48f9a81ab011c064c48725b900060e9807902c2059400083e301aa0094016802b005250bc20c80c9018e2bcc11e90fe81ab00040e98251091e0354596848f07c6101ca17804710fe3d9206ac1d3000209441f18801285e011c02180451e3e3db436780d49003074c0008251091e058c0b2894124922bcc87f8f9d1e4e3c0c2f4880092833bec8f980551e3e397c073894101012bce2fd945492833c7cad18af2891f106400392dc84a300040e98251091e001c027806f2b523c9c4a08f02891f0944000848f165b2cb47818055167a2cb48f989419cce039cacf8940965b0e1c1be8b2c967b0e1c1be8f27165b) (ReplayFast.packedGroup 6 0xe848da882f296150ee31a86d4a87313042b4542fa9ce46faa16c3b129c136d63588db4a84b232c8df542181be4232a0ec1ad023a0bc2a03c2bd0ec60cb2491c03b047d205607886d5102a248a9f6c3b507a94fa60058142a7cf0de41bd82f1284247229f2c41f0c754b9e10381ff00ce4b9a9cfc067273d4f761e08180a77b167474953af816e08fa785c58b1e154dbe15e92d311421ee49b74837874e0cfc1e34711906e1c429d0c2bf05e54e661c082f6a72f0e543e147758eea1f829c3c7251c7d4de6065956aa6ef40b4071906aa6e31d1ca98425384a61f329b7c2bd11420ee43dd8edaa6db3aec0e38278a6d3038c7fd535f8e5206ac17c4ff198363fc4656535b8aea222c45c951ca6b3037482e535381ba41aa9a6cb272ab947be8f78832a677470c095533583520bc28cac0a723294c3e1c98832a61b167ca604a8980ba2a22982ceeb12bd4be60c98fa4a5e71f148ef8840a5bb0de417852d58f7608641c652d3835e1ca417952c99d063232184c30904b51fd63fa80f0a5732524600529b8416089a7c0c0bd1f014a462048496a517195415681a303fd094e1ba825306194a1e8d187c4a4db15fc1d091ad02d949ae383949ca3775494a4b91ba845f0474117524983fe019c10351ada3be46b291ac84d1055488e97480070f0105d60ba80bd2ac948561d492510416552c44451f98e660bd27c6c20b1f1a3b827cac117023a008a2acc3bb057a194c2ac8bdf0ec63e5494486b30d6e0cb41978941258a008409f51f3814e22f4a8e51efa3960f228ddc57b1de946a6159906a9fe31a8c6464fcf8b8a4e1a7e3c1b324a93f0e09b81529f7f1a2c02193969f730e041c38f649f6b0e041794fb385821be27d7c8211121156616087190ab13e9615f80229f3b536c4474f958e521ea27c8d1b723660b042f04f8daa5a20927c4c7070f1d3e062c781769ee71bec17b4eff8ee63bfa7b6c38d041208aa3fac7f511213da622f8461043d3d968d9940707193d868e583ca9dcf0a447734f55834608027a7c6fb0f813d2632986e89e8b0ef490a4f4185820e3279ec5c90b8a1dfa79ccc1b01a23232797c04708093cae00c81429e4f1bcc2f04f23890612a278fc095043d0b86170838c9e1704840bb4f078d7e1782781c28b24a13bfe3b685e09df703440784ef581525472777c3a723993bae44983c69dd3209c4194ee7872a54948dd895106de224c1e44ee592a2224c59e4ee3824202f40bb4ee18afe55ca76ec8e70afe477cab94edb8bc21d740e8832c8ebb1d743b385e09d9702a41154ec784be3b0e4298888918f20544634ebf8346081a75dc6b50d721782759c3b12a713a8e3d7926c9d3f0e54aca4e9b8ada134a74bc421266937ce3958df29d270ec4a7c4dcf8546373a21cc5e5087110ce2f684329d17015ca204e838b3e46a2737c399297939ae01c941c9ccf011c99d48e180b24d323d9c7b311c1238e3d988e2910b1ecc442465d8f661972440c7b3110103de0ae80f6811b057c0464e37853e38da731c39d1c5d382e1d78e0a90830e844204e5f8072512272dc0612911395e2bb95009ca700dc9f64e518a2a4ef2725c04b27cd39161f1930e9227017c48948098bfa20223ffc2e70ffd13ae2ff84ea9c7f16443e3407580ea4a2a71dc04d26090fc61db927507e21f7271bc3bd0d7e071c8f44e358ade16c2717c57d2b3138ae2b983990b5e480cac54e27a48246e411f4e238392018c100411f823e05da6f9c2bd024237ca710c3a10afe209c8d1816d2a7e46b270fc577021e0e840b64e1783864be2705c59d2955380e3ae87672b2d379e2ce83ab0e8a554459e4de18b460eec3ee4ddd87220a441e148338afa20ca6ebc5990b5d37466e785e10f720b048db4dcf838e1ae48f44b5d8b2a2d5e2b985ae967b0d2c1e54309a3421f443e68547061221ea592c28d25512c861d78c3e963716bc93587ce95e70ee47f8492f8a7614e41d5874529fe1f3a490c27904fa023ca69487f872a52d2420c57f02dd20d6351908c9067029c0b7480b877a1aec3ed42fd8ebe4dc212cc3a7050a082c1e1837705fa0962404c045047a06c2242c477090a15a2189c5f92ba90c46189836d062120061de80dc8fff03eca3647b180aa4dda275c04b09d516fe032924c8ac704dc626448f82c6059424745578a221df2248c65f091b188c36044818bf24d6221cc6090f0e18ea219c2d7033d10669a2922a881707a417a4255881606f20e9c301037d05fe23f868a80a317bc12a402f8bde00e40e94001800200bc034843f087100be000817f087256e47c080631cf205fc02895b91e4e019c032804f086605840b2802f160e379c8dc80bf018216fc7b2822108ca1062017c3db08423d947818ec30bf64ab48dc818726fa139c717883f005e3a6a028d5b900a23e6a21cd38501c105fe028800108961144219817f1f3510ce003803b01c105fe219816102ca12040bf443382fe107c0b081650182119405f82211eca10662f3825521fd0a760308dce84ab00e4246425180c247ba0e9d3ed05ae508a0bfc08301c1035630b80610d8e4b540de40018002382a064c0390bde0672044c681018101460008e0b06fa05840fd95d280030e1c0b1837d02ca000406a8f3900a2107c04481d3031e187c12a80c904a21b8c40083e12372008c6f3806d04fa05fc1278e6684a3))) (q (ReplayFast.packedGroup 6 0xaacb1a4d179b6a345c34f8d0c9b6b1a846da56478b8a1b0a971c13725c55916161832e84a71ebc3a38252ac870eac1a383c6ac8322248d094e0a78f0f6c9e3481390260f2ab12c1ff2c4a0812b1fc6ed0ef558f62be951cac770a9413d5639876a0a94b1bc35f07a91dd61dd8774a82716343e386710d06504ab1ac3b32c670d4c1ea5631852a338468b562f8e160b72b16c61d0bc138be00380da9af754ac91a8e2e99e735ec67983af1a3934661a48d18a78f01849e38e5aac571964102562995e60e0470b4b27964e20a2b13c3a71bb902561368094ac4b00fcab1425b865a06cc12d5623850e449ab08d6112c254b8e1d7875125c6382ab10c33b069235dab0fc9510f8144462fc9110ac3b1bec3d4561b864609da8f9d1f3129958661628717096d098613093caac2f1a848a8561581be4542b08c82f12a2473a474d61111d1584e2bf8e6eac2356441e1560f873215e4089816cac1b0e9c1e3560b874215fc9435609a8fa477ca9d5607928a2252b02c3af29c5580e15493ecac0317cc39a55ffa3ee0b72393c7270bc157f600d800d018157ee022804305e157e68178ff901c641ba783c3ab29c5102e20582f68d7b1af478353e9abd64fa406155f78bd2067aafac391045557ce425822aabe34b6c037806308a957be0038124abdb0bd402482f2abd7004400380c2abd3007400780beabcf107c72f4faf9f5e0552a30d3192539028e0c09461054a028aaf2c52b09555186a308180abc717e434955e1874e464c3a395df8b3e5542aedc3ab0b3e0f1c8cc94a6abb304dc65155d3820e05daa30c35928c157462eb85cf0efd573e2fc868caa031904a8055cd80e209eaae5d3050fa15186a308180aa1b06440c78278a617073ca86806b04f525261cf829512924c2c3e055c78b4a1f82553c27d154e09e2ac6c0d92b1956d603192daab3b17f43465573838e09eaa99c6970f9552c63a887d2a6af1eec9ab54a98b9e1a32a30d3ed014540ae6e383af1aed3d063dc8f40812b0254a304ff59fea418c071902aa66b18bc36b422f8b1e08ba051c0a306b20602964c8272ae54ae637691e50e65488e3a594a8a053526427d411d823a4cd27f8c39107913f1e39892ec9d6319640434b27903e054a42dc07f1df5215e37d8107237d215639592ec900b25143e1465d877654ca184c2f10c020bd212ecb27045506d61d880d10d62167c22c949e814706040be816101461ed447e8e3f0bf21c9438e81b5076e46cc4fb83f10b4a14c20dac0a302fa38fc38e87250bf2164447e87b502c252c460d81b519c227cc6568cb313ee32bc35083090cba0af4a4394110cc6087c0bb85e10022097232eccaf196631241a1959c86130ecc62483432b8d09760e5944f065a1ddc97b41b582fa306c0518e3f0e3a1c94a58867d180206d415883d4836b0a1c1d989f3196627dc6578c7f18921d1cac180a9068640a491183d1224a41748ee9121224a095c3149106814732c460d95b529624b240be8309076e0f5414187b704ba05841cf8f391fe2028c15e92ed1f8e32644268577129a1f12051c9f113ea0e7c3d6820b02c20b2c62483ad04be215442b885b1096573c95c929b1f8e027404f80a3032a17b415a8f0b05f2067c4028c99106220e42a7815d0dfe19743f581b50fca013c0998605243a48847584fc785e60e340ca8209044d0c2665894b102fa4b24600825d073e306c143820b195a32cc35095cb061221244a292b92b9a1f12184d5310f5a468442983090f9a096c624873f1f8d572e350820b073e1eb41bc83b305e631240ca830910924a6a12eccb102fa4b24ae583b707aa0a0cada86fb29620e7c60d820b1fe23ce4ae7885504be09741d681b318924a24a27895b211a17e48f655cf9096468c95c87c32b9b02742bb8f0b1931572e96494b11802306c6588cad19660a1c1cf86a11e9e475c4a655c787a2449aae1c39f296956e60ff820700ce4882964d5b3259156de7b4838ca593306cada92c9196556d6a588c00ab670ac4a9c55b1916611baad6d235045556a62fe91ec86130ec44298308ab4f195c10255a387560f220dac1b7036a542aacfc06b027956763a3915123ba4552acdc091017d094e1d691a110de094c43d55998c3e4882acac763065d56262cd88c311aa126e24d854909fd55968cf83c8aabb15e408784d6aa9701e40a84cd580fe3352a1ec10f287935ee1d683b11af540a61e89028aa7f18a43bd4ce1851e0a1c67051ada35a3b82a9cc3b707a954c61d88cb2905b056c4165249816208ec9248022aa5b150c46584d2a6d318649b4552781a203baa80c6290f51472e8e583c6a9970a3c1d886a129952dbe5b780f2a98315e4a6054f980aa4ec2a6dc0df0c5952de2cf94b6a9a715e41c994c1821e05b2a5ec06300ce09daa58d3e7030152ae3a3878ea93b0bbc11e8176a7cf0aac1ac83d503460d6415593e6a6e30eb49b853a38f6a164471f82ed05c64e8c0bb5497821e46faa46c3b505420f52491c5d30bb21b020d6c1ad12455226053816aa90b15dc3df547d874220ca8dac3a1236951e625d875b0e323ecaa2ac3af2a4d40062109000a8a30d641ea544f857a0caa9bbc07f02a94bce1d0857f25e53fde9bb8ff68113022411f544ba342382aa24c6450bc14d6679c9358a6d3186c3f04ee38b163b8a818d3692061510630d877aa87b) (q (ReplayFast.packedGroup 6 0x536e004800701b152c696a94649e4f470c7938568a473154c2d292390f8d25064a0801d01ad52b60c9801f002a04fc19a541b8dea0b22686c59f01a23432747ce8f2c0d4db647c8e0aa6b352b43c95337abe6246a08fc58b016e047a5b7c0a716de20ca90fc071243d4aae1d794b09a871c1c6a14f6d813a3db23b4c769027d4a6e1d99648a533095c88551ed871e0b72106c20d013e08aa8ecc049047d23fe0c388ff0375448611d82b2a0cf20241034197a7ba065a7acc3950f893a3e1cd8e1ba34259542a394a699e712ec2b44c5d8eb61d94a83495982220b7249bd5eb27090c3e28a878285b3147c39d42cd8c4e4aaa0cbc2cd032e0602167c03f2539096e08891be84a71f4c39f825a832f028c619817d056258d416782530cfa19fc16c9603066e0ed405187b502c246cc3358e3f0bf227dc6598c49195e065c104838d0de24db42f041978cfe30041cb867d18fe02a415b83af0f5e38fc2fc819711721f8c2a0951d1919065e60083970e8e0adc1d787af13ea27c4120895710e224d4187830d00ba04bc0d9893710f6151c0af87d30d2e184413d81bd107e1f9c01281972ac61e0470d493798020e5c4fb87b502c246cc37d85911092218c16e8107022205dc64c87910e3618bc75d951285b332cc60d8c7f1802082c14381b51919094e0be8253056258d405182cf05b2580a129c17d05620b3cb1a80a304a60b6619b8c33196632c46248caf07361c244ac8747126d094e1589635059e028c60d8c332c420b64600868104a5201638487c084a732cc6588c49195e31fc1cd8709056e15ec7ac825310090b660518c1b18665884b1142cf856258d4051963906be1954167867d0b2238fc33f8c5d02ee489c10381ff007a4e7c03382d898bb195440495eb040e07fc01d939f05b3021c22886e8859f0b3c158835f0caa58dc1bd96352c72028c74787a925ce1a0440482d902ee162c6198cb118ba1c3c64c42d9859e0ac4b1a96390caa0d7cb1b837b1d1e1ea49738681032a1cfc67980a3020e0b627a6c45127190b666198cb1189231741cd833b056e1c3c16c8c9910c6147c43795d9061d3a3e16782b106be1954b1b837b2c6a028c37d868118b9371e03c81549a1b1ac4a6a4ce187361f0a62ecc331962312463f839b06760adc2bd87c31296219c16e82db0222065464c823f040e07fc05b80672cc50b3e158835f2c6a58e416748838ba24cda167c0a31866300460d8c49050e220a166c2cd18ba05f471f85910f6a028c16782ab0ce658d46708d0d1a2f0aac2fc8161076a08548d9965d071a1bc43ff85e102ee071c40491e904ee1864ada4d0d996631246568c1b0d420a3c65791d926e133860be82cf055658d4b1c8cad014630cc1af8c1b18920a3c441c33b26b10b3e4418cb3195a30046248295075e0b3a441c88306a658d41528cb3195a306c3508d0d195e0d24b0a48839c7e16443da96392ada1c5468b8cb319e60d7c37d816101461ebc6568d0d1b8e306c35088831802326462483970416044419d82dd10c621ec7478f4d0ffe197c833838c910732b4686835f19c21a844fb83d11105427e19d82dc9107326462481110676220a833d411043e05dc815c0092835371e15b8c489a2f32cc1d981611c7e0d7cb1c85f91b8e1a3c32f8d171e72037425490828b4f169c2b44dc78bf2028c33889f70f6a46ccab6875d282619240e583312d0e03fc68e851329b5347609f852f000e020cab182029107448484f865f0626489c361864903fd0b3662e82cd19620aacb1a80a311060ed4b1c83d5186632cc19b8caf18921c243a383af056e4a64a579656910732b460d906719650b3665880a3059a0a94b1c96351866300465682950146444489b87091b8e40ac6008cad052a0b3ea668c8c859b3004b188cad059a33cc6248883059e3472441cd0d056e30043d69631073e32b410591ed07a60d7c79b8caf11061c24b0f51ed9a1a0cec8f642cd859a34360518c32859b0d4c65682cd18350b3ea668d0c844f468c3e0884b0fc60b3c11342cd980258c4a9891ed059a246c65986a10da50b361cf91a3059a15043e251eda3da585c65951eda3da197cb2342cd84160e7c3d6884b0fc60b3494d4f61868a3d84737568b83ae08faac8d60d2b220c4205dc1a50175563600d80152b195a2634b9672acbb59741c6568786ae0cb2474c33911d151263279448ad0b08fc32f85fd0d1557fe1cc95ff2c1d5a0e00d801501ad1a7634e86310da95a0604b8462acff006400980daa533251494c567d86760c3ab3dc70b237d36fe3858dbea9470eb4a51453f8732056c431886b10f6465c29f8e6ea3ef47dc73756098742582205dc0bb047d59e61db9636acef1bdc25e82c8aceb0b1419655b5847e56d41005673853e070c1dc91e8ab970eacae55671897e1be2b37d0892262039c8054eb19d6207f2b36d1312cd740ec074900aacd30a5c8ce5667a016599685d814921e1598e2958086acc31ee4163838cacbf17542ed86c0acbb177401082c8acb7006400580c0acb30064060565790de1f341868697036647a2a5dc70f0aee0444a5d5067851e1a8479c80dd01be419aa58c59d2961595615b8252aca71d143c75651851647be1c991eeac9f0e6ca9d564d868a472c737564b831a063c0ff564986aa0f52ab6c5892ad9096e1ba82b504b557fe08995fe9b6b) (ReplayFast.packedGroup 6 0x4b961d792e4a647192499156998ae256eaaa2c0732a8953661d594d899d70ebc675568d87265a32b30c1632cc1587e289961ead2f0eac1d483a719ed55961f1818f2ac95a5617993db05e15a4e1cf87c2ad230064092416f873a05bab47c395250d5a368e5816eacc723ac8d094a4acbb529462356578b3216546555655904e387ab24c5ff0809591e27282f4ac63166458c562380e24bda7ebcff501ce03947eb5621877e0e32b0fc0730835585e0088007017d585631585e09e5f121c797560786f20bcaaffc59907564a02af9c5b324fe0f2aadfc0190016030a25cc0fd0249046e25c811a896f0b0425b55b5aa4a3082ad1c3952b45559631595969aa3354457e556380da0812997c5f9265e1a4aa94c5f30bee0bcaa8bc5f50805544e1ca8391180d36363a387511b19520690087c2917f133c45f8890a8730ecc1da920ca8231d1c5e153fd8fe21e4a9b0c56f2afd2c6e2cc8b1aa5f30afc97c4fa18b923e82989c6770cfa101297cc385058250e291cd2f905ea0bcc0c68f94a42b06340c78202a3f347e457e5137831a44da8fccaeb1cc62c228e6c0a71711285650a896d050a25aa50ac2910516285208dc2bf02352f5e2e295be8e3f010420044e18ae215cc2b78bd6896f1c7c25b44db89c2136a89bc18f03f94446142921487fb17ec1fe4f2f8bf63cba87bc37905ed41e615f82f6a0e702a40528b94a0e33bfc3f0506d8f6e0af49fe4fdd8bfe1cca6d3cda71fb9415e035806d289d2ea60538ba8a08b15c42b78c8499fb0a1c67e4fa5a3663e941c65043a33e0f2a7eecbf5181e0a1c5824f458ba217143994f39872a55949cb4f2b90fe0e548e64da79b4e2fbc1458afc9b4f0a141488afe9af7277c4dd952514193546a928b169a9b15c42b7856d1b4d351e17a86ed1a4f0c248fc4d1d91a216ca594c391072a2ca268dc07f08511fd63fa83ca9a33165427d4b4986862d2268bc0111e5533a61cf95288e4f17742e9877e8e2f1c5c39348f9875623e4a704cad815635ea3ead5171c7d17062c4872d0f8d0fc638595fe832f05846a840eb83021704075828302fa065c3db83b707aa0d6467485911c7e0fc43ed865f195a0a541478c1b1a2e30021f8c17d19d238fc2fc859101d60a0c0cb83b707aa0d643db8161236617043768cad07e20a5414787d50b4a4ed460d8d1904f533a60758283032e0edc0be83d506b259e42e081610f6e33a43ee87db0b4a050466a8d1b195a0a546578cb121f2347438490f71a4e3004829821501ce09dc0f18fee9a4f1fa4136946e9a3b349c3a58d469a3717040cb83b719d21f742d28d1c99d303ac1418197076e05f41ea83592cf217040b087b719d232b414a8d19180238dc10a8f45071a1f5437a877f07aa05841c68277202a075c25e9043180134661db87b70fd2506c1c68215180133a60cb80eb050659e42e083b707aa0d6465780dd1e723464656828f19d2346c384908e8b83065c1dd80eb050658cc0c040eb830203ac2e08197076e58d46a687dd0b4a05046578c492bb2435c3a58ca29a9b03ac0be8197076e0f541ac96350b8235347ee8359076e05843db80cb1e7211c471b82150faa0e3413b86f52836075c3bf84bd208705d411f4fdd832e0edc0be81610f6e4d4c10a838d2836006400980fb01b23e0425490629aa3164499d4d4d81d605f40cb83b707aa0d643db8161236658d42e08d4d0b2238fc37685f907e21f542d29239276a186c7ee8f391aa13f7613d82790436036400380632ac608026a8c14101ba3124aec904a9a9b03ac0cb83b707aa0d642e08caf1a9a1a546a191369a9b17040758197076e0f541ac8caf1866353489b87091961353607585c12c6a065c1db83d506b235446a0c51d2a2534666a892ff0b4a1dc42e386c524e903ae051818102fa3f7471f85f90b2217040b081970f6e0edc15582a523660f4c68c87db0fba197c2d286c50d1e4d8479c95ab0ba632bc29a925d02ee02744049411017202cc101838d00f2020c0758023101e0b0c40f8c492bb20d0c0aa4d19832e05f40b085911c7e17e43db83b723661bb41f88f3901ba1f546579075211a35346a086a31a3233a26a0c3491a8135361a48d4c87e31edc8e183f09fbb3f7415281809b7f180439a4d518dda1cd42e293129a87350c6df8d509a871c246a14fdd83020f4c15580dd1fba028c2e090431e72113c8445043995e3ce484590750f1a44448474fdd81ba3ce47ee501586a60d641644941ad0625042f044cb80c6132a2e0c1970b8259e40c04fdf8bfa06c27eec4ab211117060c08197076e0a94ab085c11a3b03740a08f3920a63356aec8c488b8305f40cb83b706be0a9415581610f6e1d8c5ef87530b8256ac198475380320b0ca4045c1854a065c79c83b706be03743b180a32ac20aac09f8007009e072403280730b821d4c32c852b1a3a1ea23a9c4ab20b117060cb87c905560d7c05182fb0ec60a9406e8f3920ae1e147ef861525ae20fc421920511ca1d4c2e086eb19aa56d4821814f1fb933561528f3902fa037405182ab02e604a426184e709d214ac83c90151fba335401980a907e53f7e7ef814f208a04a4af29086a0af1e14839905720da18549a8884311ca1d4c37590712b6b558c3d08202a6bf0d749af53af834a4ebaa98c14b217540c6818907491d30e9c4745513895644c2717c0091c5d))))) (q (q (q (ReplayFast.packedGroup 6 0x24a649488428e031e2c9c1884311ca1c0427c8d7382963a62380c3030f6a052c6b98d250eaa1c047534e65849233c2727c6031c9533b67ae88e18f163f4228bcf8308423d9a246c5e52dae111c7d1443b8d9e3f12217c1f31f750c3e02f8069083e507a167c7bb0f6e50a20ddc05f083e0b3a02fc1f300be06ec1878f868377017c0f993a70d8e07bc7a581d91e1207ac79681bb1d924a7c3db80610c2e396c9a892cd2662238412082fb1cea13bc99c8fb0861f017c0f993a70d8e07bc7a581d91e1207ac79681bb1d921ee43db830f1cda091c02c88e103724b5c30282fb0a2e3eda187c1f303b207ac0f7805f1e5a4e9c3638f4b1e1206ec76492691ce106ee3dd87b700ba50ac18093310c0a06e42468fb080bf4e9c94f86c703de07ac0ec837f070a3bdc187832b00be4df4306842f1d72393c21d8ed106064d440dd8ec1049210fca3a8ecc88771edc95e8ec100c2396c9669331048213bc99c8ecc885f18343dd87b700ba50ac99281bd26623d447ab8241247d017e0ec838506fe07bc187832b03d64e9c77b929f007e1ee43db8eb5085e5b9c780805f1226103478884ef0f061884b6c8e5500c63c142288086885f00fc034843f010d0c3e0ec81eb03de4e9c77b842f1206481418786050c1a10ecb73430f83b207ac0f793a71dee1b1c3dc87b7061e33b49be81bd2762090417d8e751cca491631385178a2e1e0a732d29f0d8e4cc49d882fb037a09049be85650f72156c2aa87b70ac239943c18621235e4912732c4ef081a46bc7324e7585f607bc73a91af1cb939d69d386c725ae46bc73a4ced83b20b3c2288f048b7f144c7f4443b870a0dfc0ec81ef257a0cb41f187bb0f72063430885e11dfa18047878e531d12144c2df430f88764af421d81d903d607bc9d38ef70d8e1eec3db8ced00c25b6c18796df049248fc7c556df83760bec8d7430f87121ee41bf87b7048209e40dd862105f60c3a676c1d9087607ac1c4837f19da09e43108f0100b6395403287bb0f721edc0c680d90d8200742fe8eba99db3c0402d80dd1ca910ee0ec81eb03de4e9c77b86c7087633b4b6d8f0100b63952b6dd37d00c23992676c38506fe33b29dfcf4300c23be221dc43b1ce30e141bf81d903de33b61968954887733b40ec81eb03de4e9c77b86c7007e10ec9be8e750606397221dcf0508764a72676c38506fe07640f7832d03d64e9c77b86c70f760e243db93bf04ee33b4b6d937d049250a473856db8f761edc72a824f28523c32676c1bb2db633b29dfc38506fe07640f7832d03d64e9c3638389277e06ec8d7827928ea5b6e21d8f04a853188c36553bf84820e141bf81d903de0cb48d74ef78d8e3bdc78e93831d6e4efc79a830326a23c9421f9428a77f1b1c78e93831d6e1b1c3db92bd0a2a3c9472d935104820bec99c8f3104a24d7472c53a783de07ac0ec81f30f6a225c48093a71e5a3bdc78e860d27de3ccc30093bf1e6a4c9c3cc8f21240e179c26193b309d200dc74653bf8c1a4fbc799878b0c76179c9938f20a74f07cc0ec81eb03de24042178fbaa47f188436546118f761ee40c683e10c061782246c2410d9510be01f87bb0aca1ee41c5855b0aaa063430883e3091a180c16685e10c0a188cb6f93ef085e1e2c9938fc8885f498c2178f9e891b1eec3db923f1df23cfc30693a726923d44366848ca47f0f8c3dd85650f720e2c2ad8555031a17f416685e10c0a188c91f8f6f1eea1e2c931523f8bce4e9c31d878b1f81184601f87bb0f6e1844b6d96e72dc609047ae923f1dfa5b849a48621277d48fe7cc8e5b108a229c96684ef1efa01843db85e726925b3c91f86cd0f0a4c747e856e3adce1edcb728f3f2dc64d22b73c60b0c1a3c02b72c7bb0f6e5b9431086c30d9a4d247be56e59fa21edc3c5863d2dc71b3406f56e19e023bf4788878b2d9d5b6e01f87bb0f7206341f086030bc2181431096db2dbf3d5c99384391ea55b6e9f7844b264e100423f8fa28c230e241bf82792db63d0c7808f8b0c224e9c9f78f63264e3e3ab6dcfc50c16498c36793a70c72178c2f28f7d0f0a1b3cb6d806104924cc442288a7259a13bc22593270802340c7d184a10a695b762238f46adb74c9c787429d84920a72b6cd29f0d8e4df478693931e013dae7c38f6b08463812b6bc5e70bca3dc2b6ac61711c21b2406456d380c20952b68c35b2c055b3e2f3842126115b3630c862504015b2e306863a881f017c27c840e84ab183412a561b8702586ab64c6a11d455b1e1cf9698a0e30ee483856c58b065462b61c3412c195b0608791b516bb480c5ae56bf876e1f72b5ec85d05314e9601393a4ad77015404052cd8c2e4b32aa8c3ab0b3a5544ad15305a60a5412abec5992afa5412b5cd1d52a095adeb0383d4abdf004caf756b586f60f52b59c56d0b2a1fbc8df56b18b0a05da971c2b725c55abe1498ff0ad5b4a9c9cb56ab8e0e15ec2ca927911da468c3df56a9872a0a4ca788ff0ad4f1a7c1e696a58da6247c47856a385260f12b50c3490f1d5a7e1de87da927b237449e569d8c3a1052b4dc5950b5d543e72b870f2a1d59c61d88b1aa80f0d44a0354898afa52222acc3510ab14a2e1ae928aa61b0ec49864433806a10caac5c3992b1554f6163967084b3216412c483d80c220f2a86c5832a794d76035935c9243543449049538b3a254aa8dc3972a35) (q (ReplayFast.packedGroup 6 0x6ae1f78f5d03a6179c21388e519ee06ac90289030c765b2cb7392691e2106ae0e98f5d07de239467b8427035637940df8f0f1ca63a220dfc4270bce1ee43db8055037e0bec0a792451d3106ae2f3802d084e4a8423293650986074c3dd87b5009203e409481ab03461a4a67bc4270bce0dfc1c2873f0c120cb431d890312024814363936b1e023c3c0398e531d12144c92648e5884e179c3dc87b50c0233dc304863b1206240490286c726ca4dac261873b05de239267bc601084e179c3dd85650f720e2c2ad85550f6a063467b83e30bc20b34302863b120648149b28de509860bbc39d4cf7884e179c3dc87b51e023e4cb658903240a4d942618d5e87df1c047ae81d30f721ed43db818d0f0a1e2c3c68fcd0c021ccc6df84c305de33dc1f78d75084e4d9444b86c71bca14543be877905f6181431394f91e0137960a78ea89aeb1eec2b2838b0ab615547ba8f631ae70f8c1664cf78bce3df21f7c1d30e021e147ae878d1f9a1ee43da8dbf05de239421280570f16182c3c2812d0f561edc6768f7d1d5a379428a83ef0ef91c063808f1691cb053c744470192721c0430886031eba074c3dc87b519ee188428a88e509ca357e3cc873291cb18443028d5f11ca10941288d7327de24049ae814f1c8d35ce0a78ea69abf109407c84e728ae110c7cf8fa304a217943c68e6900d620f267bc7011272017c31782051eba3f44212805719eb1d5493b493980be3832380c1d31f3201cc38048e5829e3a92380c513086248b2207c7b71245074e02f87b906fe1edc1c2832b081e07b40e98def1df23d2c75c860d0e023d5c47289391e7e33d453a85e31e8533d63aa934894eb183402a8e0f120124e6026892bab923d1a472c427084a3cfc7a186270c211c0602f81d31bde3be475c840f03da3d2c1c293250d8e240438088e5083e109c2128f3f1e86393c71d964728ad239621c8f53244e052474847018472103a0e9c40f03da074c472870114e9210e27287328e03103c0e987010f162394366892b0c7a107c2138f7d28ae0534421492b92021b1c9b5892a8e031eec3da870091cb07b402f8e051bda37ac3aa93250d8e240402e878b0c1a017c93b8637083e179c2f28df51c0e1394a2b47558f761ed43668701847256720e9c40f03da0e141bf832b00be1ee43db870103a638242f1c6270ea9074e49581d30c4e23920e9c05507c61eec3dc87b7031a18442f085e30c0224e453a87551da23f243c681d294eb053476449398f721edc49c87551f6d24e63dc87b7084e3dd43aac5110f051c0620781ed070a0dfc195805f0e02184449c8f6b0eaa10942138f628eab017c3aa8dfa92733f9c3dc87b7127229d47028ded1c1237d4180877b0bce1e140df4a75829a24e63dc87b71d923b447608ebd2dce1e0c3bd84ef0f0a103499996ce8e03017c3808ded1257053475a470180be1c043108e0911cb0534768470180be3f9c20781ed070a0dfc195862d0e020c0476b4843829e139c74047018c0a07b402f93b1108a229c38084ef10863b040a68dfa9087017c206841f0eaa10947648f6b0296515c2738ea08eab107c02f8e051bd610840a58df51bd2139ca2b47019f321edc3be87850c0a4ec4363890103da017c76b814d1c0a5b3c6fa8e01085f0134ae4440f870a0dfc195805f0ab61584102830f085e181432486450c96186430e85191fa23f9c1c4837f04f20e1419587011086103c246875527763ad23aac7b7060624546b18d5f0eaa1a84766484387120dfc13c87b71e4a3c047c5830304921d52207c38906fe09e43db840f1d6a3c3418284f90eaa35d43508d6e881f1edc96b8303108a229c2078ecd0eaa092475b475599ea33c43a28cf6881f0c0c3db84f9081e35d46b7814b0d3e4d3c752470187120dfc13c838506563c7477c8eb91e863d4418584f91cc912367cc843b9efa108c706442f831a0e141bf832b00be08142fb830f0f761ee42ad85610c2217841f1851908761e8432c842f0e021d547cc848d08463af479f8f7109f224e2246cdef1bd60c0c27c8a748877156c2b083e30a320e141bf832b087610bc380848d0eab38247c984231ee912363db848d06060c2c75c47019bda3c042118efc88770f8c1c2837f0656107c21d8f170ab615841f185190f6e3f44181848d950a29d43a28a7e88773be475c8f43122a3d5a217c55b0ac20f8c28c838506fe0cac3db8a6f15462adc3a88f571e220c04768430f8f721edc0ddc61b0f3a1dea02fc1d903d607bc02f842f03760c3c20f92bd0e021844a2b84e708763d0c6b98ec088774af438084e7264e123421d96dd0f1a3a9c0a58ece8877188421d8f1d1d1a052c75b443badce1d54363890108751d5642187551d6a052c74448439df23d449df93308eab01844888eb726623b32380cf9908423df228bc4e90e6510ee21d8636861f06ec217805f083e07bc0ec855b0ac20c3cb7385190e02145c4958f99083e108475e8efd1e7e4e0c18084f90f1616f4421814b0a5e239474a875509d21bac7b8492b9f2610847ba47018ab6158428c803f070a180ca2b8401264e130c27382f503623e043808f571da2052c7544701870a0bd41bf832b0e023be475c8f431d220c2c27c8d25021a2f0a380d6e70e023ad47808e891e1e0c1427c82d51a491c063c583030e023b3c7408ec10bca0b54375892b26a1) (ReplayFast.packedGroup 6 0x3aa43c582cfad9e3a5c4818901240a4a7c12192bf2bae15d425784d308b2166ca1342cd8c021ee43da8dbf0e761e1426196cf23ea090a0f6c12f1ee2053c0a68e951d7a13a4918412f884a182c04681d7025e3cfc9f78901253e575c2778f3f029e053474a96231d7904be04681d703da1094305805703aa00b412192bf1ca6131423282cd1202242494f93212bae4b3c040812f059e3c7474880e901ce389496f8e5c859f11642cd8575098602340eb81d503b61eac0a682cf1bb63a347948eb710fa012407c85bd11d604a42d680a2859f053426180e9059e374c6ea93471b990b3e22c859b0aea1bec3d5855123fa46f439f87a8825f10943058057253e4b3caeb859b09de15d426187ab07160b3c0978f28859f03a4167438b825e377a167c459289906ae3dc87b703550b3630593ef1eb907b62f284250c161ee43db8897240a4a7c48195d708724c249f784ef1eae1e140d5c6290ef102360468f16825f16f429840f78f721edc3cf80f6811b017c0468e0c81ef189c2888778811b07b40d5808d107e481407b82cd03da02343638901025e10940d581e901ee3cec422932100aa4e9430687bb0f6a5b5c31c86cd059e10e41c58e3c859f07b404686c7120204bc212860d0c721b34984878500aa06ac0f48f3b098e211499093a5114e4b3427787b7059e0e8c3be8621069e202471c43a38f761ed4720838b847a5672167c7bb0f6e1b040e98fc081ef06ac0f48f3b035607b4046884526421b1c480812f084a03dc45392cd09de01549d282cf07161e14308840703da06ac0f887b7069e068c3fd877d0f0e18b47788fa6871710bc47242cf83da4c242f2842f1f450b363dc87b505d6180439d84c31efa090e2f3842726c904be04686c7120207b430681ab03d2063407b824307c2180c308812f085e1eec2b2838b0ab615547948f831f460b343118fa71f3e1e1c3678636848706ac07b808d0d8e24040f681e92dae090c16784271ecd0b3e30686390d9a01543db8f291f06131c2488f9e848706ac07b808d0d8e24044229321107e481402a81ed0c1a07a43dd87b50486107c21b8f251ec64e9401692bf1c5a11942fe823d0d25090eb6b8f7d084e4d9431d84c30f0a16f429b408d80aa07b40d581e9011a107c213842504863c842178f2884874df49988243085e3d8c2228f6e84873e7c7c194751cd104be2f28fa3256e3e3a07bc7b90f6a0bac3d28dbe811b07b40d5848d011a3df40168700811b01540d581e903da123479d933126fa18349d882fb0f62090437e80f7011a3ef473982cf1f1e46bc53a8ece81ef01540d581e903da123479d890926424e94480933126fa1ec41208f6f1cc238a404780f7264a3af403582cf26963d8a07bcf6f0f761edc91f8f74811b01540d581e903da123479d86fd12124c849d28903240a241cb6b87b104864df430693b1075a061c19b87ab07b200b495f93651ca6132426296bb0eaa0a2c14387eb11f60aec37586ff0e06023422e87e7025e03dca0c408d811a11bc1bb88c1074620bc0b547eb835607a40f6848d1e761bf44849321005a240c90280552dae4d9426492bf274a1ec412193310fd50236410808d282e054a3f5c45b2b62238a37ed6d700aa4cc430693b105f61ec412086390c761b343c287eb087224e401683d90f620a3c146824300aa4cc430693b1030e5aec3fe9321240a4afc37e936492731ee43db8f7523ba3dba3f5c7b701be3ef237ec7b50f6e1c2c38386fd0b86116c440895726e236541ac8d528e03179c3dc87b505d6180439d8dbf09861e149d991f52d9512360d581e91e760154998842f1f3e10bc0f686110f6209043068055276206ac3108701091a4e947d387eb08721fec472c8091c611fee30187bb0f6a0bac0d18e3d090e1a4a3f5c1ed0356183402a93b126fa10bc30886210e021ec4120848d1f4e4c949d282fb0f6e240494f92cd09de1d2c3a887eb06ba068c1ac8ce5050a364a3f5c7eb028e202470847eb90123862246c60d0f721ed43db87fb26424a7c48492cd01be1b3431e86390f0a1d2c2f2848d1f911c0630886231f0512361758dbe888b1eec1c4837f0f6e188ca3a82770d9507b60d581f11f75074e3dc87b70ef21dec27782fb0e0106fe3f4947e835706ac7dd8f5d00be0dfc1c281ed03a6192430d864b065a06fc1ea8d551ac20cfc6c2440f8e8a3f420dfc18d0bee06fc246804d088a3eb20e9c18d0bee06fc0f689391eba074c3dd87b90c2217847cc837f070a3df421187eb065a103c472865914de0c0c78b48e5870a0dfc19687b71e2e0c0c5428a7f0e8a1c02207c38906fe1edc79a8f1111ca28f432b840f04f23f04124829d14a61a7c5254a3d955a0d0c53748e59e223cd41c4837f0caa196420782791f82092451e47eb8f3a1ee43db83ee8e034cb496643ef8a2a1de20dfc7bb0f720f8cb1641ab92721c0402f862f040a3d740e9812d0f560fbc0d583db0c16015c21281bf005a179cb678e9712062404484814f240a1b1c94f932126ca4a842068081098615d425784590b361d542a8881723fa23b427f85ad26d63a2478285bd009203e405181288eab05740af8dd9030e1faa0dfc42500ae3bf467a8f75037e1d5431e41bf884a015c30587b712021b1c94f81bd2762103412082fb09de4ce47b78251028e39820d5c70103a606ac7b184171ecd))) (q (ReplayFast.packedGroup 6 0x27944ef89c101a25352520cae902f928d61589678940b05842c791c2938f0d6c1ea49a38ae615bc4d1483b876a058401085dd054a0f541ac9015071a08244ff8969002e008409e85931376273450289c7052a0e5c86c8f3711ca4b942d28a1281af270441d868901ae00742ec821f02c21ed42e58021001e177451a938703620b241c6835f07a2361251ac83b0d1226ec574883b0d12035c4ff801d0bb2087c535859302c21ed401080170bba27345028eb3142604f41db85a511ca0d0c1c6901521bd035e57489ff1c7e2ba44fb883b2c6a0d4c1d987b502c216443448a35001e008400e85d9043e0e3415e956d025205dc2418a4b05060f8c1f087a108aa14bc9448a4101ae25a2520ca4514a629046b0c56d2d4d035e2e985d90d86005c00e80d725ea2792525c021002e003c04381df0f32149409f8330946b00742ec821f071a0af41418017001e292c0438969140a01e46b08a35069211448a64d618b6623c440880f101a22792525c01d0bb2087c1c682bd002e035c4b48a0514960d244e34a4ba29a120c818483b95d216440b087b50bb2172c01085dd0d1e0aac41d8177046a08f45258d6125360b241c683cf1b0b005c2e99221001e3ac4adc4d618ba6172c00b8d6107aa0ecc91095b903fa35d6229865a9ac300842ee83cf202a0e32525c59102ee08f40b08917079e4e8a48bd2dd07a920ee57485d90b961a3c1558e3f02e6172c01085dd09d2245c41d8a4a95d30ac471f867f0b222ba40bb92270ba63584b0183d5076635d432b95b89aeb008400784e927124e1c0944d619c7e164457481770b96177448b4d5f88b252426a9d60f29ce134a67bc157103e22341e34cf5868a0f1a672c6e7091114fe104853e94df0eac5374ae9801e007456dc67d0cfe030a56cc34d281d2a8e2c69518953b0af41dd959494df0e3cb20964294d71ed40b085912385299615e834d05e929861ca883694bf0af41a68a5987660caa51ec35d03460be24d5d2030b6526764ce8a9d01562882354c3b11d4506860d091c307cf05841ebc7eb131507063f589aa83430f847be80270f6a1edc1c285d30042003c2ee81c109861334756812905e606841ae87791fa20f5c3838ae90e8a2b6a1ebc7b70bba174c3bc8fd107c63e64010801715b213e409f8ed6834307042618021001e0f847be84cd1d5a04a467a84ef004e0e140e084c30042003c1f08f7d099a3ab409482f319ca17ac1f18f9907ae107c1f38fd10c26068445192cd2bae3c5c0f18e0c83430f847be80271de600e43da85d90b96481491d8e5f03421194110869287cf1edc2e985dd069e1dea1ebc7b519ee2ac43838aac83830f847be85eb038233941eb841f19ed0f5e1f08f7d004e3bcc01c86a88383297c1f08f7d004e3bcc01c85eb070a0f9c27681c105960bcc09083d7083e1aa6a1182ce87af28f41f18f9907c23df4210843b03f63eea0e0c1c107ae147467b8a5887af1edc5358a650ba617743bc840f14c107060138ef3030a0f847be85eb07c63e643db85d90ba60f5c01080170bba0b4c7ae8a6f083e14741678779112e22747e886c7253e184c37589130b863b5c0a1831d05f63c5c03081c125a2090435486cb1f8929be3da8cf715621c245564a5f804e3bcc3db8a5f0a56147c67a8cf7156e2a8c52c82d31eba4b8c1ab8a6e99ef0f8c7cc83e1002e003c043843a99eb009c1c28cf494bf009c1c28ce514be33d61ae82f299cb009c7798021001e0b2c16b81291d592a161f283e71f963f342b44a7f91da468c72b4a758776501a525d6b5047d122e0b08585091528f63f5899c93df475443f4939876a4ad2495c017003a0362483cd1d129d239609b89ee91c720fc99848e1a9ae5a4a3fdd4c1073a1a0451747eb8c0648622dcc5b90ad11eae211900a8f47109c800475583464e648e44701898a46d237fc2bd29f51bf614b83ca8c7b0aacb3c4611802e003c04341898312062c3f146038b7a16dc2dd8fab1f5a470a2f2c0a72941178eb2a88ec8aa3041c8da44eb9052233426844c987560f1a262d1df29bd123637d810724d9122e3db85a32385117604e92f286331e8c39a431586320c52222c5c50b9e1a3a217c5e90c710e8e79784eb02ed0e2e1cf85710f890c7e02091aa859f00e49d942cd8a3a519a0f6c6250d9506ae2579427237d05fe245887c828f1ee43db8629063e1dea097c00b000e0c740a140db9f761e1c7e6408d830e4f1a02fc7b90f6e178a013c0271f32063404685fd0f761ee41f19614809b0f8c7cc402780be3834013808d03b63eea013c08d03aa1eec3dc8425025e0f843018611258a18a4026802711c21eec3da863d0d9a036c931817f1f3d036e3dd87b502fe3ca2013c04d011a04bc3088629039a072c0e387bb0f72180c1f092c5084a182c0ea8901253e575c27780271e6a3cc448993931d6e051c72c4027884a182c480929f2bae13bc484932100ae036c013802903da04b40a181ab01f251cc74e41ed83da39044898e1883db07b448994731f4d036e040814f029a03a407381ab01b607b6a398ec481b7345c0a180db01f2391a0d5ce15249a3862026c08d025e01340eb892a825f02340eb8f5d025e10943058057011a1eac0f6802d059a378c0a7814d1d9e0b3c3c2878b1f9214540d542cd811a0b34177802d084a182c02b87ab029e05346e98e811ca2) (q (ReplayFast.packedGroup 6 0x1de24e0c1b31eba0dfc1c2803d253a3b5c1958301187d26ee0ef8f1682d7043c0b549b5876e571a4d2c38105e1217e112885e9347003c2fe95d4933b002c98b4991830a17bc01c950a92a70eac45dc2911fe1180e3a294d88b57233445d417f8b3a1ebc257856d0b5623ac8d088d50f9e1f2c27d837102fd003e007860292471c1c2bb895291cb0a5c36b483b852e57ca007c5a9001e060241ac3ab0b3215c44e647fb869615cc6eb927f07ad1fae1c78cf48e4f124c8c143e78b461f621ebc393099100761dd87de802f0a3c1d894d0801f0f9c00783d7002e007406c84710e4e27fc4e0883513c91c9e49189e480430ecc0104693869a49522ecc5991d25174e1d896c88b9741ac94c91348b0f0ed415091e887cf161c2e583e713ee1c9c6f185b111d6468400783d7002e007406c84711426279498689c08b97003c1f389f70d02294a2c3c3e71481031e1589634809b0d9c2d6400f87ce003c0be4021869a5112007c5d307ce2ba42e580c70906174c0078587004216440bb8129270e01322e9c5d31af6253c46883e70b6627da2e9ce050bb2161c06385d30042005c007858f093e021c24186e30dce05dc94d81292da20d6c91082048bb30f9c4fb8e050b0e031c6c285b311da468c2ec849f1af517665108ab1155a570c55045cb8952031a2c3c5872ada01362e5804c8b0f0f9c2c389f68b970f9c4fb8ae90b0f26944dd40d785620d7ca8f404d94d601341f380d7054a20ea1f2d2c911d90f8e908889487c30a5436b41c1876e1f6a063c0c70bb2172c0e0899d13bd070606381c107c60f9c4fb867d0e4e28bc51885710b321fac4c889d9145616bcabf88ed1436468c44a92a3142e1bec38382bd069a4bb451341c187c6031c1f389f707ca0f844d184890b0e23942b5858f0b1a1c9c6f181c10b5e23b441391a30d261fec4da49d987ae194c4e9c2b10dd1268e4d183e713ee031c33e89a58b6623b48d1838b1419268e007801d017e17642e5899d8d1a26742ec85cb0d1a0f9c06b82a5018e17642e5868d009a28141f3883b01ad26761f3963901ad20eeb1a883a87c70f8c4ec498b838658ea1f1c98b07c6031c2ec85d30b96277c2c795c51b99262e06383e311ca005c9c248e587ca0f84472848892570e74a6046938f8a537c1cf89908c23480493c43e38d2618441f183e10f551a4e1f389f70e4e031c33e8a21156e2ac42cc96c68aab15c42d840c78aaa24ac1f385d90b96003c349868f0caa031c4c581b111fa14da063c3e70bb2172c34786930aaa569432a892b15d2031c000804d0042003c1f281fb06b2361429a81230b12143cb33498b8bb2172c34785d30aaa5694b1a892b002e580c910861103f9031e007801d018e267481d45558bb2172c2aa868e925717642e5892b0d1d25a61da91fa8aab0ac42aa492b8562195c2aac3d70dd106861d886b101a252da026c92b009a39f42ad85550f6a1edc1f389f712d22b1c5618a250b3215c42d588ed23465a4c37d81a092d30f5c2498fc487cf16ec2de83d702f2005c00e85b701b20f9c8e189a512d23e7c2498e6892d30f8c7c14923938203444b443d787ae180e30189f68bbb15dc25781112a1d06860d08a8487af0f5c49185dd0ade347454645dd87ae1a5c4e98e0687af268c1eb83b51bd23eb42d492171c0e1664491869713162ba452996030b6217748db8dde9a3b381c34b859907561f444aecd1d12b9145e28b82f08f5745943d591709c0f0f5c3938a129bd31b6c1eb49a387ae1c9c2ec85d30d95248e23283d70e4e1b342ec85d307c60f8436c89a322ca45c48bf8de90c16179c49190ff286600b480581d90d96445412096d293470f5c36c849f0c2225a44ec83e307c2268a4e9cea30756274a700d28711d9268e03f8fff1346400a491c5e7007250ca245c48b1246463c3c4914e92471e1c3c691548917454c8c8878b23190f5e491848b1c020f5c2ec85cb0d1e382470389f69c13122c9ff49a388424032472c5d90b96268c347448b89160f5c2ec85cb11ca1a3c703c5bd13bd38162ec85cb0d1923960be848b92460edc1eb87b70bb2174c24589f711ca381450286c5054a58cc41d4e058bb20f5c2e5868e8bbb00842ee901487af248c3db85d90ba600842ee83d702c238141db86c5042a0a841c6901507a9381649183d71c03122c0c04dfb87520f226fac2ab1d7d37beb5285b29bdb0dbc1b1822a9bd70a543694de987c60f848b29171084245fa6f2c3632a7532b61ce8cac9bc716645094ddf91da468c6bd4ddb854224e24efc5d90b960f941f095e90912268e2c6868c9317268c2cc8ea30b620d8c476896913163ba44ef4dd9852e03c26eac3952a7527361ca928091cb16a40c08dd9076e55843938021002e04fc6ea89cd11ca0f8c00e80d913ca43d4874849320a5376639385d90ba658e43624dd58bb2174c3b18bdf06aa4a6c19882670d8937361f183e11b9a55c42108dd3884a3ff26e6c3e307c2455c3d191689b7f16b445e88f08e4f1c9c6cac3c127f1361620f8536957f49fc1e349a58fd62692525c90711291c9e39382b113a51c9e4b4872727f1291632b80868e4f0edc3db85a900421774b3c95392c6a405490b838d0e4e1aec39386970b5229042ec801d043e1a045258a4514a715c42b78abe8e4f0edc93a87db0b4a1c9a525c59713c929162d688eb1186) (ReplayFast.packedGroup 6 0x14c7cc805f1c1a10940138ef31fa2182c2f4862f01aa3c5c0dd9309085e1e1406d86cd01ed06ee2128057004e3bcc015860b12022424363929f26421ec4aeb938b010213bc068935d1cf903de0138ef30f761ee43da85f92b9e1ccc11084c309ca39ac7be40d580a63e64027831d01aa077479d40d5801e109430580271de617a431787b901aa4c2421780db0d9e0c4c7e240d5884a009c779805728f6390c015860b1206240491d929f121e575c11084ef1a2e4fa42418fac80bf3f44027805f01ee078c06a40f783ea013a06ac0531f323c5c0308065009e009c77985e90f760e2479d80f7098e3f140dd8f7d1f5a4e14721823f12de4f5c36d84651062111406a41bb80ca009c77985e90c5e4c9c7e680db087220f448180f9247606ec75640f780a63e6421080f71ef9017e7e880531f323b5c02f8f17122a09462108f7d088e3eb202fc1e3009d014e027805300be3eec98d934f1dae3ab40fd81491c19017e7d6804f00a6009c77985e904a23ab40dd923b1206017c7e8847f0c12009c77985e90c5e1eec3da8ba701b618dc36693f684a3014c2fd8e4a8377009c77980350f721ed40cf843305963f343d292fc80a7017c7e8804f1efa09440dd8e0d1f5a0c0c7dd8053082e3b5a029c3050c12009c77985ef0072014c2de808102923ab416787850c76240c902923b254203240cf80a904420b2c9278e42859f009c77985ef0a6e4e242618fcd059e47d421c43058c12009c77985ef00721ed43fe9321240a48ec48482cf033e10e431d84c305963f343c28694860718743d395bc837709440dd8fbb00d2013c0138ef326ea4e140fa8fc51c86516c79d42519efa013c0138ef307120dfc1288fbb084e383403493751f8a4e1472193c90c563c5c0fa8f3b04f21b3c12489bb01ca217a128c04f0c3a1e9cade8fac837707ec02740f780824a7202fc0f7009f3d740dd8e0d00be09441818fbb009e0c147cc939d09010c160138ef30bd200ac2129309120648ec1f7404f804e3bcc1818fbb0bd2017c128804f1eba06ec7068fd10c120c149958f99084a4c240a6814f12023b5c756929f01f24aecaeb43058606009c0dd82028607017c181830f1fa10c0e0078f5d004e3bcc0dd8e0d00561eec1c2856106061e847e6944710621b1c9b58f17031e4c8a181c00f1eba276402f82510376009c3dd87b9070a145c1798d371a52298c18183051e2e3b5c30f961f0bc23e642fa843a84a33d743c2825113be3f443c485171f9909463c28f5d004e1ee43da87b7070a3eec3c68ced1f9a1dec95c85c51381017e02f82511f3218ac0dd8e0d1eba0534b0f8ed684a3003c02f818f0f761ee41288fbb0c3e17c42f042519eba06ec706825109010fbe41c819e84a3182c0138ef30bd206ec706842500be013c7ae832919da4c240a789011d5a4a7c07c95d709de04fa02fc2fb1eba009c77981bb1c1a00ac1bf87b7070a3c5c196832b273a3e649a8883f2476511c7e688390a2a067c9ef85e91f75013e7ae80271de606ec706802b06fe1edc1c2804f05f6017c1288f17065604ec0398f9926a220fc91d94471f9a4f7c41c95f71f7509460e4804e80bf0dfc1c2832d00e20cba027cf5d0376383402780710901013e0278fd104a2017c7cc4251809e3f4478b8f5d0f761edc30b8251108a396ca1582411dae01ac73e8257247e3f12128cf170c2e013c7e88f5d004e3bcc0dd8e0d00561ee43db889d04a23f34a2388310d8e396ca158ed700d6145473e878304ae18847e242518f6a1edc3cc92b9268a277c2618f7d04863eea027cf17009e3d740138ef30376383401587bb0f6e4b5c41f923b288e3f342f9806b00e639f47cc83ef04a23f147d682030dbe3de22f9cf5d03763834240c14d1dad0fbe9a2843a83773d741c4855b06fe0e142b089111e760fbc031806700d2019473e82771e2e3e6476b832b048e0c040dd8fd10a3213e467843ef9eba0dfc1c2848113b217cc1f7879d03ce0cb21f7cf5d090227642f981e70f720dfc3db8385065a0cac30d83ee8a2f009c3dc87b5070a145a4ecc0271de61ee43da82cb05a63f343d096008be7120401387b90f6a0e144ec89e50a2f17cc28b960093cb277c7e88f5d004e0e147e682f303ce3c5c3c483031a51277e3dc87b72881276624080271eba0e143d082f3001e1e747e887bb070a15840f393232b823c5a240cf5d13b220e424049c1a5fe13a41784839804e3bcc3da82cb05a60b447e68ead0f32522a240cfbb13b24af47cc860b004e3bcc2f487b513be27049938f7d007210840cf88392476227448182cf254218e426184650d9a12024e0cfbb13b24af47cc8f5d1f9a1e344e049df9f76276495e8f991eba1e144e049d9804e24440ff8fbb19da3d749958f9913833eb44e0923b12065b3c2238f7c9383009c779928d271a3ab24ddc0dd1cf906ee01387b90f6e06ec9734911922207e47dd81df1e2e26ec7ae80271de60dfc1c2938d1d5a4a3441886c727063b5c94e800b00823df42108f99257a144c1968142922307e47dd81df1e2e26ec7ae80271de60e14009800700d201947cc8ed7084224447be883f268a48ec179928d1d5a139c09449bb937627040fc8fba938318340138ef30bd23d743dc87b50f6e0e144e08ead05e24a34418923b0d8e240c9c193ef2d963b5c7e6878519da145497f89cd8b8a)))) (q (q (ReplayFast.packedGroup 6 0x82c9724a6795a258dca288a67174f270c3848a0094cf51442e685df14ce1ed4b1b87351f992b4653387b514112b361ac964a95771c2455d4a678322064c070838c94c7298c5718a670e162b42531cacd14ba1c1c5314acd8e121c3c5664b67801a00542298086948b2914b2540e1801a005400d8161017e0382574c19103262b6e000838c8ed30d543b44089801a06440c6801b055e0222563c10d134d296600a801f027d27ae4f589c2948354ec4ed4a2985220a5c5144769831e005400f819307661da452c499f877256323b0c99f0b9a00340c8801f0bbe064c3b08179024614a439d8ac707a60f44520838d01ee270a563c76106be063c0068015031a3ac4b254ab389463d2252cc18f032629624f5c9eb15660e3c1a283c7111246840c78a0f13f64b8c2ce93bd139254144de873f077252b2561c6fb05b91d863b0852913cd2ace1d58a0e8ec32acc006801f098604a42e685df133e1cec4e189cf14121c3c3b08a0f07562ada3b0c18f2136005400f88f5027a27248498137061627ac3b090c2956f2a3472b4ab38222270a4cbc10f0222265a4cfc99f14d655bc71f89c30b06003400f812902f205dc55489e7139e027437d83a5071e25944fd8111068a0a5c1e1888b2a3626dc11d90a29553003400d8ada933f2aa44c3498d931a02a44cf4aa992ca007c006812313862acc5548ab1032206340bd8ab7055608fa55bc3370bb617340c7817b29de1a3c32a82b12c492aa6559818d15621a2455b8aa90f6a06440c9817b0676550c4e44ab7814a26da559cab3021a42a2559c35f02f52ac6006801b017e1a24afe4aad852e0f0a554ce1305a23872550c3992c992a364a888930fd52906006801f02c22a340918aa11386007c00a8a41027a3d6c0c7818d15520b4475783011db12aa674383011cfd2a864e48a4186fa063c00a801f03262902546c00d003e064c0c682f305e21cac0924a85854e195cb254a6b82c21ed48d9432b8baa063c2ef819306560cc41dd877894a701fc0ab4a3b82c228ea520c32b0ed31da41964a3b876646ca518c2b72cf928be2f9925e94571dc449049498772085413e8161071a0b0c1628949016202dc0114a2783864952512cff51fae3f6c0749012944302a40538bb09437286c7f590db029e424250dca1b1fc605348524a1b829605247fc4a1784fa120413b4a1381462d9a506c011000e0302502c57d014e5a324ffc14f029a42524fbc6bf2d3d279614292a893bf0d9c07849d992121f724e0c59524f126ee00c80131005268e3b8876b05390f5e1d5834b29c246641eb4979872a53c41e4496f87561faa378c38d0de21f1a4a4c21504ee268c11f49438b465afa490c5a50fb124562d185830fba24243ef491387260d2c8e594c0868f1c241a396ac822715e40898d5280ab00ac02a9453276108ce119838c922303ac4bc490f81ea1a14339829c9213188432f812a91eb1d8c6f048a980de48b244ec65f0c460a7242fc6550dd121161ca94b5233e2982421c4af0b2a13f241ec77f20da1de241cc6610126118a007c00f234d20c600790709007003c91c47b1801e3e922e0c00f0b811e260078f948e2f003c38b475d801e3172396c00f28251af600786bc8dbf003c924463b801e3e4231bc00f1ec918260078fb88bff003c9b745f3801e3bfa2f0c00f2a11156e00789208a2f003c6e842fd801e0bf2263c00f1c05123e007848e8903003caea447f801e541a223c00f1db510ee0078eba8873003c3ae442f801e564a20bc00f2b05103e007959687df003cac0437f801e486a18ec00f29d10c6600793228627003c93e430f801e4b62182c00f25890c0e007872c859f003c47a412b801e04aa14ec00f0bc1008e007802284a3183421742238b4a1d843ec41d389ce494a0ddc5710b322c6c2d78363290106ce2b885992b75066e2bb950e828f1eec3da85f10d1503de01380f71dbe3bb416a8e8481ef4acc16982d71d21036e3dc87b50bfe210a06ac60b085d017e31282730d95014e029805f1a261a7c68a405f8d621a8c6e140539b66342c3508db0809f013c0298f9900be3eec0f28f170c2e014c7cc806101aa017c7dd804f004e3bcc3db81fb03ee383421d8f3b005617d49a78fad12863ab4721822501b620c436381bd266209047e286df01bd036e0138ef30f721ed4219819b1f9a0b2c18c40d580be3eec02780db001e013c02f8fbb01aa1e9c3dd87b90f6e03dc7e286190be2178455984ef0f721edc3bc840f155103de00786970366017c7dd80531f32013c3dd83890f720dfc3db81f71e7609e4124829d1476341c34f94491a05035602f8fbb00a63e6402780d51f8a03dc454884703ca3c5c030933103ee3cea07bd2cd01b7079478b40d580be3eec0298f99009e18643dd87b703ca3c5c30b8061259a22a442381bd04821b0c36f8fac80bf014c7cc80d51c1a094406a8e0d009e017c3cf81471e2e009c77985e900a63e640e986211f8a57740fa8f3a81ab013c02f879f028e3c5c0298f990c16009c779802b084a074c2e28fad01aa50d4aeb40d5804e3bcc3dd87b51146229c91d8909121e10bc11086cd0d19017e0298f990c16013c0138ef30ab61ed42b08fd100be38340158057084a035476b851909f2244c48a8d9d114622a44538f1703ba48ec40189091e7651a44878081087210bc111894881ab) (q (ReplayFast.packedGroup 6 0x6340c7800d002a19fc3408797149e28fc1ca857b0f8a254444983c7066e29140fe4797831e003400a818d05060a2c4c08975072a15ec3e2879712a2224c1e38337010e07f2371c6e30dcb241452486e512d92416145828d12f521863da838c8dc719fc34086e3147e0a2c4ba46e3850600040c88193071a0a0c3db804f1a2e1e5c3718a4e8f2f0a0c14589810dc70e542bd86570f8a592c4a883371dd5131614189871d45094604e80bd25e626620b8ca6b0b960a0c12881670dc605c454b84c503220634420809d047d05c60c7858702e202243db965e8dc71ed40b8879684a327ec2e5818f032200540c6828304a224e496d823e84a329ac12085cb0bb617340068191002a06341418973133208fc05e868b0d9a29ec14c8861120a1b8c0fd8087083e09440c7801525b633b2128c6cd031e06348bf911504a243fa371c18f031a080432b86e3150e2a1603f900a94f70a0c0068015226e2a140434a6b94d6172a3cbc67f0f2d29ae141958d050627ec9cd8191031a08fc05e83b9139328244ed89c9144729842bd8a19ad1e222a4fdc0e112c926361de838c8b970a0c4cf446786ba1d8219cc339056e47b2195c9e101a226f20b8c3b505422ba2070c0e10f6a05c419591b308ce0aac574432b8b9605c42ed85d5031e005400f801b06560f3c1e883b5076619fc5b386892d061b0c9b9813d131a261c68e90f5029643024c6c3b51379172e070832b076e172a372c297051e28e20b8c00d00361b9405f8a6b06560f440b846e5865603845b383d10b9729ac0be432b830203863da858318ba26340b085cb0cfe2aa433e81771c7e27ec07086e5143207d468980150b424bdc1954a19831e003400f818d143127ee4c685cb0cfa160c33f8e3f155205dc5118a6b02c231743da818f001a007c0c689fb0b4603843728d1314334d0410149fb878217542ef83bf0ef6283c4fd8a01136e276c3a380a9207d27ee5388a19052202a4153902c8b97288c4c68a6b18ba172c4fd83b9077a29ec14b83cb111246845078ae313c1172e4c68cf51446317453583bb1562160c2ed85d50d8a29ecb4183c1031e34741b082ed02ee44842e589bc9a3b063c886915120ea095c4de4cf5944631744c68a6b074a28041a589fb141e0a5c1e588892342538c4f045cb8516172a558ce3f13192a3e1768360944726340bc89ce931b4e6c4e7898d15622d9c5118a8f18ba17542e6800d002a33d424e865b010e4852547c1910f6a064c5588b6707a20e342b394ef131a160c67a82a509125a0c9938dfe931b2ac44c682b116cd26369cd89990cfa2a2c33f8a1d1cc620ac45e857d131a54745474a2387a62d9a4c6ca231319345e1d583a914a1344e2ed800d002a007c2ef801b010e14842938d0b8982524a5d8d195261d1e5e006801b17621e5c34480c099eb176c2e682ab0d1d33b636d86e704f53176b628760976306440c6828316ce08fc3cb4b678322063411f817095c73c1c4fd4ad5831e0f4478b8f1523652b460c9818d05e129ee1a58a7a944702940538a22822712bc0894a27869e289a566c2f3091a0bc252cc18f06a229641984a7b867e29ea563c5a32ab12ade1ca8eef0f8529ce2bb87072d59299e900969a94bb4364185913894872adc1b694ba945b17342ef834f06ae1cd250ac74b0f1d270e1d389c8933f267c4b249a78e96435a4cfc9a702e203841ae8761030103864d3899f142a270c070817102f6048419b8a0105da272471f89e7074e3cac50440e19402267c4e480e1145a28540c9818d05ee1bec4e189a7066e05c4006801b148616440bb80c314ba295439f87470f6a46cc2ed85d50302283c2d183bd0fb219f43624a5d8cfa1e5a52ac78f29ca0f2a521c17102f528b64d383371386267c52a8a81145a589c44687f1142a2b8c5218171031e003400a8193031a0bdc37d87950c5e080404385270301295650089c3072a28544cf89a7066e064c0c68a5514320a441e5888b23463d3c17b4a55942a290c4e183952d8622343f8888b2346269c50a8337031e003400a8193031a0bdc37d93970f2a15c431780a30402149c0434a438b9a177c0c9818d0e660bda514c5d50b9a063c0068015031a021c32d8200942b267c4d3817106c1267e4cf89c382e2273a4cfc9a7069e267c5004997932e2b1c52e499f9386267c50a49c382e205ec07085cd0bbe28a4535873514d606440c989c314121c24799838c94530eec1dc89b7137a283c74189e0934f44dc5b3964a92d716440bb482d878e53943c947978f2e28a44b5829312f51e5e4b98a93052a28720b8c17106b244dc0b88b67159905c653383b5137a26dc0b889c30766007c00a813d0f2e0a1c4b247978766272419d83b7031e0f3c88385d52c964344891830b224a1e5cb1f417182e220b450449878d2e172c127824920b520b641685710f5a299c1da83b3076e0e940c789b71386283c4e489bd073e166415b820b130e25143e24987a34221ec3e88f3704923c4a416c9a70ec227ca0b8c6fb134e38fc53387c70b1a55b41da83b3076e0e944db8a0f13861ebc1cb89db13ce27244de898702e20adc105882c934f26dc5d88a6714021beca7783b507660edc1d289f30f8e38fc2b5858915aa16644d38a550e8e2c6a4d3c3970e16269c5218a7302b62b4256aca690e162b525d8cba714112aee55d8a5a95a3) (ReplayFast.packedGroup 6 0x17cc0868111179917ce5d9810f1a65016612380590371092e16b8711033d0036006824a8b9700342e545e1801a1b8a2efc00d0dc9176e0068a2e8bab003444e45cd801a268a2e0c00d1211145e006890e898f003448a4487801a2522007c00d001d11fe006883088cf00347934447801a170221dc00d0f11065e00681968873003438b442f801a35ca20bc00d0eb9103e006872c87df003435e437f801a1b7a18ec00d0bfd0c6600685f2862700342f04303801a25ea17ec00d0a2d0b3e00682fc853b00342634251801a11fa0fbc00d088d064e006843a8323003421c418f801a10ba0c6c00d082d04ae006840e824700341f740f7801a0dfa070c00d06390306006831881130034189405d801a0c0a02ac00d059d0146006812a8047003414e401f801a008a00dc05d26a9005622c8938801b00340be8055031a06444cf823f02e6003407b8015003e0604b1a8f3b214604f44ed90d9079e052c893400d93f601544cf800d003605e4044401b939e006c3b0800d00aa267c34081f7141203dc028919f0d8501467ac92a50af62aea00dc00d00aa267c340801b069e27241ac89ce8037064402a899f2392006c9b98ad0801b064c02a899f044217542e6818f001a007c2ef818d08ce048c06081fd0402196c20f80e10e6a0142070c18f031a015406081fd133e119c091939b01c1030602a899f08ce048c9cd8251018203861ac80e08247176c2e680bd0d1503062e685df03261cd402a84671452107c128899f0442003400f8051803603049cd812308ca160407083cf15d2121c2b084ed00a1119e02a899f0322063411f4251832601542ea85cd031e06346ba81fe832701544cf85db0b9a064400f81930ec2119ca6e8ad123921cac7df40f780aa267c11080f683ef273c2d180550f6e267c0c8818d273605842c28681047e05cc68989410b4601542ea85cd031e06442ef8193031a07f410083610db20bdc3ec87330a3620f2070c97301c226643e0897301c22a5c4cc8055032207dcb0491c904a22a2a3e0ca970ec227cc52b40518b9a177c39a800d003e048c0c6899714c6425c02890ae8f2f15c48d2432b8af625e202ac055054e0caa361c3cb2b460d14534432b80aa0a7c4fd85db0b9a1a320fbd39b133228744b98edd152d01564db82ab03ee01544f089b713f60a0c361897114da2a0c5408a3714f23c0c195888914ee46842ec46c393f627840fb85db0baa1b0c141879712221f044b28835149e2b9c56f86a1067e454241ac8351a2e0e541e4889111a229224b2c1f713c21e5c4fd89110f82345c1418337079622248d08e9f12c91f064f081f715321f045498a39076215c4b644965949e2b9c2ec8ade8f2f27ec02a89b705060cac4e741f783ee01544db89fb05060cac3cb8055136e0aac5364797850627ec4db805503ee0cac4e78015003e0f4c3cb8ad5027a3d6c1808ed48f8326dc4fd82ab152d0cae504939b13860e541e4888b234625e42bb832b0f823b8c4f347c1872a2902195c761174e1f020fbc181055626da02ac9b70556060417d89e1136e08844fd818f031a296419583d303ea28b41a781f702f605844e7894112ca446c807918d220617a402a496594c6146c4f540558c1a01524a0c7b7077646ca195ca59137a05e44e785df0b9a176c2ea894112ca0cac500834b20e926f62ed85d50bbe17344a0939b139e0f444de832b12c929663b083510326063417985230f3229624f9d6111529278615689b693b705848d949b792ca177c2e685db0baa25044db83d1065626f673c8e7d23651b863709088936f27ec4b289cf141226f41419251112223442ef85cd0bb617544a083c1056626dc77389db0656278452389f309424222528c7091e7129265628a478ae20f32522c81f111a0f2a51fc65f0dd128ee3a2935929c111f6102803f03fd0c9e193832307190bae175880881ab109406a447388fa11cc26c856894670e7c14990430f89283e5ae958a8467009c119416b8af205aa4ecc3792c3526ee19d92e2935b002c4dd469387661a4a4c9c351153918261bd8608907311ec41c4987804e3bca4c0c33d295d1b7e05b86de92f71ed499d45178cf6145a12cc89104b1065e3da819682eb05840ba44478772111a3a9c1630ea50e0e1c192f8900b0e5c40248e9871e23a24bac343244525b61a18fc292c305849d149398b364a42482c39f1d9517fe1a885fe85c3009c1704769856258da304c3890c111b962d289a30fb91b8e2d285cb876e092a262c2c50df1092e4ec9274848b0edcab04171957e16ba07bc5cb0bb617540c7828302e21b8c000879701ee038433f86c312da5a0c1418987211a091c88c40f7850600043cb8191031a08fc37280bd120a03dc5278a3314a228fc1cd857b0f8a253c46881791bae291a07bc93914760a0c0008797031e006c0bc93732d061da412280f713e50916122824b1ca903de2e685df0e6a131407b8a5a898b063c2628a6901ef0d4c07b4939850600043cb818f02f25a0c4de8939150629c453b83b1098924e60c783ad13b6283c4f984c58ade1312482c6e5137a0a0c0c8818d047e02f40c7801b26e65a0c56883cf15d23c5c1238e7c8f2f06440c987b7076e0e32372c6e5149e02244c0828f15bd1b961418191031a08fc04e92f313262584044828f13591b8e0b885cb139e1b8c1d286e50506))) (q (ReplayFast.packedGroup 6 0x10a42bf8a0a8853056c3d783e112e60f641ef83db07ba27b44eb89670b3a01fc40b88ad085111a623489730e8a16741ef83db09f6236c458889112cd11a64f683e192ce22fc28d83e1127211a455c8887115a232c45788c688d324e445f851b08d2221c45688b9122a25261ec83dd014e15f42354469917e148c2348949119e05e445789b3122226c24a4c94912730f8445f851b12e62a6c54f846912722aba234c57507b20f7c1ee94ef0df611a249cc9c302f2266a463c17913410f8628d89e907c2270c1f088af119e22c44b988c7110e2aba463c8d3105e233c45883e112e61a244958887143d22be2bc89bc87c3231c23288bf0a4625cc4d8899b110e22b445788cb123a24444d989390d1218d41f0898e92230f641ef8910918f05e445fc22313a122d610183d30401208e38584d488034da432d422392e6275c4b9804f0802277441184a10b02088c3c283d907b645c47d591651c8a16fc995918721e2445418589cb1bc2284445f84770a0d208e111878513fa18d42de83d907b645c48b2936722fd088e20089dd0446148c501422392ce088c250897307b6275c03f917127b2402a111c96713fa280c45a89cb12e6275c1ed83dd067e01fc41189cf1422278c4f6956104460ef434b89bf01a237644638498916b23d44e78a10904701fc09b888702aa208c45a49499162221a455d27107fe5ac2418c415298a258a407c57d154117961ec83df1cae1c3c95844019156284420089890bca259a288c83128d510062008511101e25244b98533141638fc0c7879912c71adc1f349498b46100428889730a6619742d1955912ce26fc14583a9072a25241e1833f139525264b9888f116222464eb888787b20f6c68d4401880214a450145ab89d2136c41c896a8803119428885ab101e168c3c2858512e60f641ed888707ce1f7c1dd8f3d080239148ad440189ce1004023c0472d61221e1ec83db0d6e10548ad81610f6e139c26c8569275605da407c89113f916ae3c2851112e614ca288c51b115625cc1ec83db07ba144455a8ad7130a01fc2ba842912f622b2288c80f0a36148c2d095590a22258c4d785e512e626a44cd899512920a2c4fd85ab0cfe02a44c74511901e1684aac92890a36148c232897307b20f6c4be897f0a222aac5728a7d149a01fc1ca83a7067e0a2c214888707851446291851b08ca203c4be897f0a2225cc1ec83db069626dc03f8429116a208c52981072d6126de5578949153d25fe4bf89771292260a288c51b0b0a05843db897307b20f6c1ff851124de26da288c3d907b60f9c288915a936f141c8ad497d8b0a05842d08e3f0bf219ac2e683e70d6e0634091928f1072118c815896a901f146c291889112e60f641ef83db154a2b2c4db897d101e01fc2ba8e3f0df610a426788cb115926be4f989b0901f203c4d748ab915614a428d88bf9406279c4f648ab875622ac45f96c512e6275c4f489c5071e0d14088896700fe33da45fca0311560eac44883d907be27f44f4867f13c20d2c2ba89b913120e4471f83c70df622fa4b1c9eb12c522ae45589db141526de56e8acb12922b82455c5230f5e25cc1ec83df07b60f744b389d7141627b42bd807f0b3a10a4455887d0b7a3ea2407c9e1159516ae03f83d907b603cc21488af101d11a623485ab099d22461ec83dd112226dc505489192e61b3423283db13c6259c25389c91422131c5008801137e4bd406893630c4641f2443c887112128761c98345276e39ba509c37d098d282614b91ee94030ef426349fb9366278456949b7872a15ec4db49c9875627224f3c3ab13cd27ce56789e187b20f7c4f049eb87b20f7c4bb89e18af2043c27594d292e727844b385210a5a25cc1ef83db13d6280c50889ed14160d2c48784c713960e941de81370e9626fc280828b11be224c43c83c306ca25d23fbc8930fee54841e149eb8a5a280c4b983ab0a4227b44f3c3df07b616743a2902929c12786296852712e6276e4f489491405273e1d589e31393538c46289a2936f53b4a9d497392ce25cc4db89d0938715fc1ec83df021e13ac70f49b7933226dc1d0852713d2270ca7394c0938715fc4dec3d907be25024dbc055141525ce4b989d11416266450889b70a4e27a24dbc57f02b61eb41ef83dd1c3e209443e859f13c5268e2cf83db07ba1a7c24a497393a20f6450889730cfe19f44dc89dd015211b44608179105e398c4c4497392e6278a4cfc8d5119125ce4fe83db07ba25cc2cf869f13ba125434488c3137224646f549738f5e167c4cc815b12e526660bc89888bcb0f641ee930f0afa17924cbc16702f525ee45c846892e70f7c1ee857d014e51324b8c34b1e55259614b832a92930f641ef87070aee4ac443f4941821e134249cc179134219f44d7491582f226a2488c7070aee133a487c3bb098d135626a853b09ad242660e80d1191d22760b991d90251068636f853d034120d62bd8dd690630f741ef88168f830e84b4c47898ce2008a0cdce570336253c2a188d124f11d862c1875d8f4a1f1a39ac33b067e34b2396cd431a9e36f43878dc4824b010cb2c81248e2f0a7c579471187225a8a372c57129725292371c3b3054a385caad81c307021cfca9982788dbf0ec43588ea28d8715bc6eb46bd872257fa0dac20b050e06d2006c3b70b1a00322ffca131a6915562cc85548be7) (q (ReplayFast.packedGroup 6 0x14c06f8c192a06322a4e4cb0f0a5a2724420882b1022272a4e4cb0f014a27224e5cc19194a31b414789b692ff25fc62349c98c7a2ffa4e2cb0f1736582463e49c384160a1c11549bf855e54e24decaa72d152416143820b120926e64d9817a936f01fc079481580fe18d440a49b387b205e462d48b78af6547445b88bd234225346f294e293631a8c068930091470e9c67846ab87523452309c6ab0f96184c24a40af9146201c05749af813a3c2a4d4c28b0752082c7638ddc93470a4435e48c59a1a23149864797873e1e5a27ec2a109f926861ac8df4907b3d0441e499987365a624cac2af138d0f661ec818093130e9c62346df852233f22aac2bd1c410f6665185550dbe26246548cab07b20a0c150899487b315c4b3c8ca70b6623b48d1889507b230c24c4c6df0aaa05f490b8b0f195230646528cab051e26241558995994a15c44ca8bff0b260e7c93a86972349262660c828f076e1edc2b89679194e16cc47688f12346247c1c5889517fe30c40d18359106a47241c682bf266a0dfa41acfb50df61efa36fc55519560ac464585972a7259e41ac89888aab328c4cc86df106a32a415085990aaa23ac8d0969906c60e6c3e78c3127da0d6c1a6898e906b32a42b88c190ba6329236fc9990dbe1a0465483b50b3231f441a88eb2342268462394a70ed2329a4d0c2af253625fc4c446df995215c460c86df1915266e0d191c902e6245a4cccca30b3232a44cad6c717fd263e6538747188d26266538ca9186215c41f1498586be437a4c1cbff050e30624bbc0212c461a4a4b1c343299d25260c786dd12731d7c1f348c784f62acc4544837ac3a1f0a326c1a3057a2b320d7d06d069a0c640d78fb48c230854b398af302871a5c06594d481ff03fc0a145cb87560e4498682852335162630894b4828701c40a144fd86b64fb2214c3bd0d760a8c40591e90dea18a412843f5850658d21efc35912d10f761ca94a723325b0a1edc2a722610f661ac93ec86d70abc94d4369869605c2111c393106d060e1b4818308520da42b983df07ba088c1b587ad02b624e4a06422386d210a42b9815b07be0f741ec82230b12172c2c9940c84470f641fa83d906d210a42b9815b04460f7c1ed83dd281a13f47cb84310a6e091429743f5878210a41b485950b6623b445c88cb07ea231c4a4897687eb10a4326836887b32614508436b8852258c1b484290ae616bc476882707be0f740ad940d06d6530456988f111620f641ed89831066346c55e83f5155d060e0b381828b1316241ec87c709ca3dea4c2c4290b320da42b983df07ba1ebc0ad940c917f1cac532464d821e22fa21cc4390f521934b0c80228eb71d943ad802292ff0d349f6497b8b121f1a181c7b7165a0c0c4b9c6610ad10fc615b833d07e1259e1d496509283041c4b54911868a290a464c219042e524a2c5ca8d1eb10dce4578f2f12d502e605980b9003d0da61b983690852162c4f685990ae216bc47688f11162232c1ec83db12ce346c4eb851d13d224442928a0287eb0fd427e458b86d210a42cc8a0b0b6623ac46188c90b162772464c67d13fa268c4f148bf87b20f7c2b684d0915f012ca7a458b8ade0f641ee88ae89db0ecc3b444cf896a162c28e873102423c2c8dc84ec86d3088c4fa88c906d2280a235ce3f0cd6017435b8a2a86d3133c4c483690ad623242358a0b128222fa1b4c989119211ac1b48a0a92c7165c5604369899e26242c8836912831784508436993a20d2c1b489398b2e278a267c37313d911ae2148a03122a271423589e9099e2442235c57107b20f74785809d0b6623b445c91a308d60e2c4ee8ee3137124562b88a4a91930dcc50888c913da09144e848c9878222fa463cab915922a442d2800c899f4ee42d941838446060a1b9c4cf13110da61ef83dd0b5e0dcc475836b06d221f2288c57114ce225227ec3d907be0f747bd8f772819133e267842909fa144445fc22303010dce1ef83dd02e20dc41b9940c8a2304dc096859507b20f744f489cb0a2227742b788af8b5e25ec47645118b1614440bb83b307be0f6c2d988eb115e235407b8d1908c21cfc1a9832f2ab603741c0809a8a23165404e851113ba02cc05c83b307be0f6c2d988eb11aa0d4c68c873f065e0cc416181c9003d22be1ef83db11d6235468c873f06a655a2288c3d907ba15bc28848ad8e8a5a8227ec42907b60f7c2ca84fd23fa23bc2d945cb8b12172a267c223099e27d2448c6fb1c7d221e797896b0096208e2fd84048bcb0e3c088834519ed133e267859d098613bc11183d907b615b42f288231ebe14bc21f88871be1208e26184ef044614bc26785e50ada16741ed8823110f16bc1ec83df07b623ac47688d5119613f40a484d0904710c42258df68fdf0104a7a45e58ada16743d783df07ba5032288cdbf08d5133e4c484cf141628442bb822307be0f6c4fa85950bca27044e288eb11da235446584fd122204b409b8a031326272a267c4290ada16541ec83df1c7e1bec3f784ce8853088c4fa43e18222208a111c8bf133210a450882230af2056c1f083d907be0f743d7887d119225021f0c42907c227b42ce8a108853144445f4223844627442148a110a23250c39f805507c227b44cc8a0b02b615fc3d685110b36278a288c3df07b61442234c2a115b110a611189d1133211a450189e92ada) (ReplayFast.packedGroup 6 0xd540c881cb066116ae06e8b0f258603d40bc84a9211111fe00c80fb28c50b9e0b0901510c108c6b2b8ca51832005c655410b8b2205843da8e3f0bf219cc11892830de20b9c39c40f580a603d433e810a830740dc81984cd203d042e0bd805301ea19fc5878e3f0cd6316c32385ab0df61b7c4f189cf0d56111c30289d119562ffc6ee88891116223c8d08811194e11fc1c8884b041a22e463e8c8b186202a42cf86a501e6546c114846d2a0a01ec085874103051b7e39889e318fa322c5ff8ca7192e02a49ad8b3c8b572c3c029818101ea19fc56386df2586037448785a30c8e316c3358e3f02c21ed43cd89cf06c2417436e87d9032e16acabd479b961e014c0c080f5158e4b0c06e890f0b46191c62d866b1c7e1cc409188870d6e1f64313861b00a606040a08b0f0cfe2b1c36f89c90f361ba4299845503ea41ba3cdc4a30dce412c82f906520c210849f5464798b6014c0c080f51c7e19fc58796c5031e190432382830dbe1ae40e39625118e1e6c316464780a655bcb62867f161e191c355c9d118fa322c5ff8c31192e02a422c83450aea11bca918ddc81eb329462d80f500a62c3c14b86ab0d1232ac645924b17fd1aae62d8b0f052e014c07a818114021a2406e92c32351191e71f86fb14025b14ab789b881eb32940bd864701ea316c5878ca7052e26cc59e464780a6316c587829701ea06045008e3f121e0374961906b224225ac54789c920e903d6652805303025b1462d8b0f052e191c44d80f514525b14355836d07562f946a5930f021a0d14414886723da1c8e37d94ee8d57226c14b8a41147103d658780530302316c323829711ea03d46b283a70e4503d60c08053161e316c32386ab0b0603d447a96c51136228c47a889b052e2872451c29706de0e9c5e18ccd261e48d476546abad8a226c14b88a314521aac14b8a4117ca34546d980d11761290614b919d14122f6a51ccbe51472352a451c29711ea228c39188f5052e5b14451889b143b28741e1888b104e4c3c5cd464798b6014c0c0864714022c3c14b8cab2a2a322a323cb0f00a6060496180dd2ade221c62d82970b06191a4dcc9b911ea2874618838f0786222c4328c97188e044419c4a1d867e0d1469246478f0a41ec83590890566129c11085170472107c323860520aa422c2f7924701911c8eb628d3b17a628742bc8da30e4653ba51cc57d143928de3f289008ebf08ec4b540ff81fe09da3acc80b0ebe1d640c64a2f859e5a7a516c2c3066902de05b801e91370e4c1c78bba8c6f03d41de81610f6a4e1c44d8e3f0e2a1c8422283ef0c6e2f7c3ff82c92b7e25aa44dce3f0d06103c38a889a81eb1a1428b80f511370fbc3af969e8eaf397c44d875694571a8c4d44a299b5646746d048c18eb20fba428c3910ade02a45158e350a8a11bc460889310a228a2515c39111da23dc425889314533b2c1b796ae943f1c2c0888e9a94331a8c9834a118d0a19cc0114a0b8e1604448f64a038b2e034435194d493fb363c6c68d5693eb0ee4a9746df8dbe27d24fdcdc3297e35ba4faccc50516334a4f9c5c927a127b650692da93d715a437b84c093d30e842bf91f32a7527861a08b248d570eac35548a38752228a2c9c5932ab2595a4edcb0f01ba4b0c835499197c650445f2498f8d2e1cfc0e04989931e32aa42dcdab1b521d1c6b243db87b602a40538bac87b7336c0528bd280a7014c654431d8caa1ea2029c991063a216c0298b0f07b226245ff8b0f0522276c65284a107b5276e14889d11fe226ce44491a1136526265ff839505222624447891f158e168c4ed955293130f244f088f51311279e2bb8f5893230c744c8805293c70a445ff49e187960d2c65349cf86960d146a4447fa34232ac3e8859f19150c7658783d900a6216c18e847f139d27762cf95ca93af1ee492b49cf93a21a041ca89cf079222248d08ca5136732ac7838c8a88ff2c3c1e089b302f60ef42d187b7042a05841c689d7058a1a1c1f7867508fd275e56389cf13120e544e483c7111e247c56389d713b71a5c3698ca493af26240b08215077a1edc1c68f810b46499ca9b8ee312f215dc64b49b3877a168ca3b95530eb21a1c1f7431d80a60f6442d83c102f626cc18e83951956329c645859f06960f74ae59689188d0c764d98c7d02c215ec4e88a1914c21fac623831d186127461d58caa93672b1c58785a31365273e14b8ca4936726cc652485b80a60f6460c8b0f05160ea4781888f1022216c64580d101e231b4653852706963cac64b485b911e20442968c8b10b631b2078c07f01e126465878c7d1dce2ffa0c1c183132123fe0c188fe800b060c00245c38306170a47dc18311f51f960c187e48fcf060c3f349cb8e8e35aa4e4c34b067e35c24e2c2ad0946418a4dcc3a9183126ce63e8297072a15ec93089790d2e0e943ef4053936626e402989c5161e2e6c3408edd17fd20de9e2813e853b0a7441b4815ac2e4e12029c3d917362054029497f854a58d240ad639102a58e45878edd12fe3b7493d89430d7e2ffc1da948d054208541a9804f0efe1bd456d497f97fe0a84b058957194e322c65589c9296625fa4e4cca72c2230c2029cb0f17360f644e489cf00a6205629389ca80a7014c40a49cfa4f6250c3109362902b30646538ca518da322c14780d11029272e653943d192d272658789c901ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1e9fc85a915a62e0c3b5c5a5076e1f7435b876b04a12e0e00080df09521edc2d283b7144a0f54243817506b259dc96a4b7d814e40ca5b3c3b313ad121e06f946504fd02d610a80bb042a1a1c0e283ef2cc202d20e7c2a11bb6073c24349bd876a0a8410a82c923c626f42c34b5d9bb6071405a4b4983a209425a3c70b193d2d1683780e5205d1dd62d28774965b039c8424b25812e559a574c5c923c90d9e60a8a63181a52cc6114301a0de447c0738ff880b3091c18096bd00b103b62d9836701d92b9e0d189a523912a465318a912a92324c572c1a1197d2b8e6108c0b2a92307a262c6a5271912ee25d84c48bef4cac2fb876f8c3a0812262c76f098917de10285f703f92b8610096cd24412b7e64a80d11845292e52590888997132c9fd4adda97a021c9c281a5149901b6036806304092b6e55c8c1c95af1714a024a6b82c648ca506c1a31f6a472245bca0d2709132e29293f9116e2b4c2c885171c7e29ac34493872ada19fc12285a9095a1e943d0948d07aa0dec9d78ad72cfe132cab189d095af037c0e68087040e202451248b78a4a22da56ac6e9147e1b2a565c0d1191122de9fc88b7055e2b2c1ad899506f6266a565c51f0b524fe445b82af15961a042529603048a195433d86e9147e105c36592e10f512b2e1af93f8953b2a7460b4abd9fee2af47f080e9202d2af67fb80e701ca3f6255dc173143522de9fc85a9157613f456988b7017a14942558acc916f4fe455d84fd048a037c569851f0b52353425480dd2262422455e890901ca22da55dd3f92c722aec7c080bd0b520374569851f0d4a2b2a569c2ab27f12b46b3f8e2f02512aee9fc963915752b3e2fe823e95774fe412285a90952037c06e918315764222566d1312cd6292c2659088959714949c684ab14492b264eb8a56958b1584b3b838c9577242455f80d115752b0600f80b701352afe6118c2114b2302a55ecab9051e4bd48968abb8d42325255ccc8f034232e254ecc211452302a45bcc2318422a7445b8c14956b32842e98c9a956303446484aafa3d63382555c2b7021a427a2f1c5e324f12aa662b80d1181d2a962d2955892431ba432082508b9b17344904a9f87560e9c6284a9d9902304c2e98c8695370e9c1d48cee95331c1c79c4a97a3323c0a54ac59708b2125a4acc34912b12a4e1458dfa952330b461d81a11815298e6488cbd0342307a2fbc5f70cb5278e5a28a6316f902d64f180b5003d04260848af7021a2d02546c597161526363db821513192a2e5c18b7d14522d0a543c34b1691171e3b587b70b8e0b2496a85cc8b8f17142e485c705924a4a2f5d17d22f642dc8ae84cd0bd61bac1254a778cca5a02538ca770e6a29c46ac46e58dca3272541c29705163072540d4650fbd29f63ee87df2a6e52c253bc73514ed29ee09d8139003d29e61a18c3c94ef0d2c1a28d2894e30d246914a6d94da34b46c8870f1b1129b66c58d2f0e0e34aa535c5910eca145a534c7471629299e5868e571601298e5c1870f1685296e5868b05162a21fc58b419b97022d1c0888b871702066c5a34a598b32266239ac3430e69295e34386750045278e4f1801e949f15c42b68b7e949b085414f823e949744c4072903a94931c1c2694a4382964532520c0d121111e8eab887a31ba6455a51cc3ab076233aa514c111033528762d9836701e51cee2e2873a81c7402c84480e32075278e18793d293b7085414f93ae882700f44b541cd8826073431649d18252007c058896a939f12ec37c49c9803212f4a4949b9801204a44b549b38342322205bc0b1016d1a16342873893070b0c43048c7842a0a8c11f489b8ada15bc63d46e58e1e1c1c61b46ab96022c0c3728b148c8f2c5c5868963160516ae2d4823102f90c564ae85d885d70c544eb819304f108c62d5828300a608c407a866b1c7e19fc33e817902c21ed4b1a86ab2c06191cadf82eb1135191e07a80530c8e38fc0bc88a3a4ba25aa355c053046216ac33f8983161d191e11880530b560a0c07a938702f21aac4b588090c8d1aae11880530b560a0c07a8e3f0cfe05e49138647ac72191a2d3c8390b4d16ae02980f5046238fc35585ab2c060bac154867d0cfe56fc335817902c21ed4b1a889b8f360244061803b2c720aa42988535088e195c406c1c704011e6e1e7835928dd1d0618c880a8d57014c4b580f51c7e05e492e80f5046216ac1da87688d4b004c0038128859f0b3c35b81c08b5716ac4ed4647ac6a55b41af865501ae07fc9cf86e908a214ba2d5c0f5056208c607a86a52c6a05e432386ab161e16ac029896b0d4a191c07a817901d63c8c8988231101243fca9c83371c7e17e43a085b329fa1bec298853509ca130c38d841f22ca0fbc73581c1052a1cfc3c78dc08e832c3c96180dd211108c607583592a7225a411846478d4a03d40bc8b0f2c7259e432346df829242a2352c0f5054a014c2d5896b161e05e40758283013a4b0c06e80ef101a22e4645958518fa120c84445ab81ea014c2d581790d491aae65185b311d64684655965d194d16ae07a96390b550b9e2c883b502c21ed410a948d10c21bc407d82e68c6f164431b45ab81ea05e458785ab076e191e11880ea8b5716ac32380f502f2014c352c59124ba1f1a323c05302c203d43da956d270e103c34186891c7e19c423f81290012267410f838d28da) (q (ReplayFast.packedGroup 6 0x93c4b590bb226224dc1e9900b029e4532545d30d094a2b0455c903a950b12b433f827f0b5212945f78aff0152304481d8937150912b613f8a690b5202242568acd1589190e32186e88dcf0a540548dec84ff149453493f90ade16a40448ac50b3216c447588ed234222e454584a90dce09fc57f8a63294a2fbc05495852c6a33ba13fc56f0b3216c447591a1261a09fc53194a52c6a310a13fd1a1261a58d413f4a8b8ade4fe4534808927f62b142cc85b111da22e447591a11c7e17e40b087b5159a2a2c5f78aff14c602a4a52903b2b0a08d4677851d137a2d9c39c4a8b958a0ec4751869705622a2a566c0dd211215bc06f82991212460c5558a7c958b03742d48a67211212a4373906b18462c641438c0895832bd47318b229573029c0548baa9443288457d80ab16552aae2e98ab8953b0a1c1478ce29517195c37446698cd20e3253ecc150d3e308a534d3f90bc216449fd4a6795be2c62527c30f15810b9e173896a94170d2c5054a27852a3b2a50ac399155518de3ac8636859f173c16749e58b2e5b1a4dec3b3259518fe1c8863e86470c8c90f4995811216aa21ac43527c51c5e10a871692ab0ee45134259872209621bfc23d06fd0bf615382fc92430d0c50a47fb99062e543fd8c8690bb0ea460f477187520eac611476b87523072091c1230f8d1d7e19d91c0850b0ea41428ff08d5702a414395268d170e444f245c7acc616ca209cb7516621a845bd427f969a2db49b08b76835b00ec9f0419b887625aa022c1b1009201144b5403b8076104a048c129012225aa0a3c1ff283e0812044c0890d0216a49fc819b05420ed40449217042a02ec0be87e9017a09fc119823e81134fe40cd82a12c6a066c04493f90b52485c15083b507aa08540d6867b05c23d040a341ad8b8e066c0448aa500b219fc0d645c7833611c6b1c93f881134fe40cd82a12c6a4fe42d493e727f2066c04485a9242e58e41da821500b21fa413f898d10c206b2044d3f9033616a490b93e71bb611c4312963905420ed41ea8215158a075c526865f0d821edc2d287dd131a05d404441ad962e1aac58c419ba7f2066c33f82af00b206b42e396350d1506b628f81ac8d172c5c2b8873b1631191e58a8b012a922c5a0d6c64727f2066c1578059035a2b643af867f0d151d7e9fc819b055e16a44ca868100b219fc52783a528f2191c58c8ea30d2e248429284a4835b01640cd867f149e191cb1885af11da468c0d6473b962a55fc581468b949e58c42d788eb23422bfc58c9671261a29a45a6403d807e00f20d6ca67162d02c60d18ebf007a07fc03388030162283201ec03d134a06b2323d3f90336171e2d2876b24e912ae39d87a882171a241e8810b0ebd0b360208404833703742d493f927ce171c25582ab2c6a0164166868b0d1214740cd42cd8b4a0edc166419bac62066c3238a8a8b8f1494255c05927f20aac2d484ab226242242e383b70ee1171e02c85c70b52485c9fc93e70956422415591312c6a05f47c08a7d0ee32bfc06f824f2305171e9fc82ab00b2171c1ea83b70d15171e9fc8059079e171c345c2990ade2c222e3c5a5059b1f743ef877126c50a665898aff0ba62c620a3c193154e231a02cc1470d024fe402c948d05420ed42d481471b9e1b3412083c1044205f41b38ddb0b0e0a6432b868b0db6171c166468b842a52f40f792db118d171e03792db149a07bcb3642998b521294988913122e2445414c885d1cb50d9e6e7821503ae071446380b72cc209420a3c14727f20164a4683b5054208542d486872c6a0d6490b817d1f0202f45268675004e08cc1b38a6b137902ee150821501761a1c1da84711bb62d7431296610cbe008a0a3c5a909524fe402c82a10002171c4aa83b5042a1fa413f9357071a218401381470d1629342fd95f084ff52341ac82a12c6a0ed4a0d827f137925569fc8059076a0a8410a8add00b24fe42d484a90b8e0a84b1a8955170d02261ac82a1042a1bd4a0d965b149a2b3c0eb80890b0d171e15080012c6a08541da948d06b22b142388ddb0c4a078c512865f0d821edc2d285c702ea596a548c7b50b222a724cdc6b306cd1b7e3518dc889971b7c86f40598b5205f402c93f9099603744cd4a7d8b4a29f24cdc0bd05562af42288a4a8b8f1f742e387de8997016434093f9055601642d4817d0b5212ac06e80bd14950fe604283f908a903b66db8d1f0d62372202cc5a902fa2b4c9fc805906b25ad44cd4059a7f203b4aa084cb00b22b3433f8a90959b03742d493f901da550456984a92262460c844824f12122b7c9398c1480b303742d493f9159a2b4cb1a80ed0782088425286cd0dd259bc0fd81e728c24224898914d222a01648784acda7f22b4cb1a85a902fa03b42568acd02e642ec06e85a9095a460c898966f21125184878890902961b3c8a681fb22fd2a26898918321e240ec8bf911521fe51a4303824915112e1eb3692df2ccd2e0e5588c1e953b1bc450840ed81ba03b22efc59729a9121e3278022859b1154166820081db37e456993f92c6a03b21b3c3b70bbd03b62d4817d15a6132c9fc8a9d090e1dac03c86970b6623ac8d08b83013a03b456f85990fa20ec41b34b838db6292a243c0df076e197c2434a9da7f22b4c26585a9170619fc5c38b9b0b5259bc2528a918b66147447691a315222a725cdc3591d7d) (ReplayFast.packedGroup 6 0x382c08d855b0ff613f44d68c4f133230924d6c56f0b32073411885af11d6230c8d088ed135a32dc1b88c92935b15bc2cc85af11da468c47591a12a760d8cb4487d08ff7046c0e682310ade16642d788eb2342382c3fd8c4b0ba630323fdc1cd04620a6408d855b0ade16642d788ed234605841d983551556308455f82bd0f7e4b5496986fb032226b401095af0d25156e2b785990b5e23ac8d08e0b11da468c08f855b0ff6313c5e68c4c8ff70a84b1a455b91da468c47591a118422f3460f411f8ba650b465a411b85320734118856f0b3216bc47591a11c16046c1b596390b3216bc47591a1181a4c34621411b855e08c42b785990b5e23ac8d08e0b0ff60ed410a8bd3189e050462696ab0a2223cc6228c250d2e3c2c08f811b0ab52f4e10a88eb234205845b38bd311e61a5c5a4858697a711a447691a30ade32ec61b8a6387361f123fdc56f046205fe2cc85af11d646845bd88ed23461fec53183b10e8a30845718c15037605fc1a682bd0df64bb460b42998ade16642d788ed234635440e682310ade16642d788eb2342382c58181cd17a616642b78b17053226645edc46916012f4e118856f0b3216bc47591a11c162c0c2b785990b5e0dac47691a311d6468458a8647285a11a457f4bcdaa760d8ca704bc3a89623aa5d6cc51026e1df465e88178e9643e21b8c7af08b21a7c8e994e3092a13c41b88816975736343a28d5896f7382c606942d18992dde3a58c50969704dc2b1874518a12c8e7058c4c95e750b45f74add9742254e3a296708ff73a8c3fd94e119161ac460c47fb983e1ac46484731a50205c419f8b4b0522332a360c391071e33222efc3a7188107362d481cd030108763fd8c54839b177c0e68089043a321c5fc8b090b6623b441391a32af20e2c5ca86e1190907360448953039a08743e4859927f605846418bf92d8e32142d987b50b2223ac8d082a5294a31041a986c082db2fe4495839d02da31ec083873114c9254e0e683b50ed2254a542cb951cde30aa1f2c3e50b65254e0e68aa5043a321c0e693fb0112254c8228e3f0cd619dc44d84cf008a03da4a9c21d175a1e2a428c6fb16451e2e641957f18811cee56e8c2a85ff0bfc3f146e3867e564235ec343072e0adc088962e8d7329dc5bb846288e30d4c37143698b320eac1b440498092080207bc2a9076a01745d586b90c8a080413d827900c64c7c10d80f712d508762d481810b52022410e8471039a1694aac869088e31b840be42db848a060210ec21d08e202240e682db18122c6465c829510a258e463242db811215bc0e685990b6223b447b88b911260b6c2ef873b0f1602a414a951d0d7a315a3c5c5990b6223dc4498bf516f655f414b873f232625545f9473b98be254c60145dfac72073216dc56f0b3216c447b889316262bf4b1c8b0507565aba10ec5b3011215bc47688b905b64fe45e982db11e2247c40888ed1172212c2b781cd0e76087405482952a3a08a436b80f3032a18bc03c876506a6070c101421d8e760734044847111d6230c2b78ad306a60a945fd821d0d3e177a39dc1cd011211c447693fb02c216648d188eb234215bc5428cb50f6a1644abf8c4b06a60a94360c6e302760874917850e843b070c579827b043a4f2c3bb86c085b723c448f88ed1172219447591a108e202242b781cd16262bf458c8b150e762c2c2b791d329c65a9c34f95850e7e0d8c1b686d1044a25543c5878705b62c024c5c6d301961a5c4c54471978611c40e64bc38b6616a45e1818096f72dec5fa4bc3839a0aa447688b9011215bc5e18bad179a2f4e60480a92a3a32525e6c0890ade2b4c054951d0ec92eb65d681cc97872c64b1a873a977716642b78bb32abe32ec61c834906a6070c15486e3025a05549bb80792b4e31d25d9cc05180e22545f84bb187724b2a5d6c2a92c692eae0e38446974f2bac0558afc8c871ae43214b9b97e6557c6274b87875632f25bdc96f17e12dde10e827896eb070c9e68af296db1644222812296bb041ca7b47658eca32525abd4a51939177e06585de8f2f1a8c1448796969b525444a4b31a4062d5a4dbce63015656b2026c04d136d1b862c885e0839b07343708c12965741ac1e99074920f241c1c54b238b32320cabf85892a92310463d8c2b02422992370c1cd0dc216a425480dd18f2290458446e1839a4fe4591808901ba31e45848bf9190e034414385a524ea1b848354b23839a31e40d08b0895bf226cab6904495bb38ac5ca4a37946e18e2566c8ed234635420e6c1cd01122b345f785b311da468cada4ad3980a55fc5f94acf81524732566c089039a4fe42d988eb11da230c8d18acd0b4a49d434b8a8d0bbe03446a84acd811207342d988ed234623ac8d08a8d261a2b0665f952518112a365668a8d15812b365fd954719252b06591955f16f12ae62cb859919292a2e3588c8e950b32dca928c0294d338845d24937997e593c61d4765988655fc6484669985a324c44a8c90895b01c409e427f8cd2118a0e6c937095a09fc534856f01122a145458ac527f24e1c0448677008a0ec47518697031e1d9432080d7039a00ec0434a8b94d209fc04485a9018a2a2c51084a520752a2e13f8089018a2a142d988ed104e23ac8d085a9151524de2568a690cfe2b1425693f927f619fc2b7827f150a16a471f83b11d46129406e90892712))) (q (ReplayFast.packedGroup 6 0x310a0e7cc0517f624840688bf3042e42220a1c1cd0b5500560388691001e0edc3b48071039a014c2b785950b5a1b3447691a311720054b0183590ade19a45d980a92b0900562d481cd00a615bc2ca85ad11d605f446180dd02860a6454680d108b239ec84494d5002a39dca0684a50d5e14c42278443095e0484845907b271e411a0a1c56f0b2a16b4478881111da468c3348ae30d562eca038c00f0b5201c433f8143095205f42c88e3f0c6e1e643ae80dd038254e48448697050637bc48441438b5219fc11083b7039a05f43e58e3f12c212a4298853524ba1394261841f12d645944048e6b21fd01c6007863d0286191c0a181cd001e4fec0b0824d0ade26542ca85ad11d6230c2d484a900e2324c65b8a03184101c62b789950b2a16b447691a311d621bc46181cf05a25a64501836306ca1efc60f89750df601c460642d181ba242484441cf8ade26542ca85ad11d621bc648969906c60d944ba8db51885050e00793fb02c20734168898d056a0a84126856f132a16542d688ed234623ac46187b70b5212a4334842902860504627813721e1050e0e781432ce510a62b789950b2a16b447691a311d621bc461964f2d3230dc1b189750c223092168c161049a26542b785950b5a23b48d188eb118619a45718a0305a232da126c5a9137e0cdc17b863d27ce093217bc4291319093615786cd0ade26542ca85ad11da468c475886f1186037417b866908b230e461080d120d639ec73b94d5152a0934a0684f309e228c40638c4e85ef03742b785950b5a23bc40f88ed234623ac46185a90f5a19a4571845901a239dc84494d5152a0054a068535089e110c35784f3095e422c83d938f02a50b4661a9549196906be15e834f1f8d047e16881af039a16a408f82f70f0323f49fd93870a611b9e71f872f02c241b456c866316da1b742ed42d1835e4fec9fc800f02c21edc2b781cd0b522c3c17b85910f8e17e402286e70952111434790ff0bae198c32f81c10f321dfc92e92fb217645341688b008dcf16443e385f90df6073437382cf8b221f1c2fc82cf031d1b9e3358b0f0b2a16bc47787f111da232c58a8b0112421b9c5818b0d0bb61adc22342f78ade165456685ae842f1b6c2ed41af835e085c582800f039a15bc58782f715fe191e1ac948c85ef16542d788ef0fe2207c475886f16060eb431e8b1512da24844ba81070df60ad40d182f6842f2c140d7800f039a16a458782170cfe050425487fb21e1085e587856f0b2a16bc47691a30c7a191a0d7cb050f02003c1a6811f27f601c437d81af270e1f2a0d7c56f0b2a16bc47691a30f7e2c5a038c3bb0f6e0af40b0838d042e4b541a6941d035e200c010807124a9205e35f8aa68f0307343c093fb161e205c582485796760d245af4817801e18f400783370ade16542d788ed2346191c3e5c1cd0b521644a9c87c70476228a3c0cb050b521e041b58355095245323c0c56f039a2c3c2ca85af11da468c2d486470cfe12a43b2c35322991b9e385825a8d87188441e455b84362ec227ec7710fd50dc615e834f03460bc442b94dc81631bec058427d87020bd208fc1cd161d046e0d18a4c809b4bbcb228128805f29ac094400fa7f2003c017811f2c722b12017c02f039a4fec118811f0b520dc447e8530805f07349fd82311632047c08d856f0b2a16b447787f1103e23b445c884b187632f413e8cb9181231440548295124225b42368229009a00ba13ec3b30ade16542d688ed109632e460480a9072e0a545138def2a5655d410486971846032c152827c82374fec0e68231018e046a1b8c56f0b2a16b447691a31581047e0e693fb046216542b785af11da23c48d1891f023e2c641b8855b06b613f49c3856f197232fc61182ab051e1efc36b86fb0c5e02c22adc56f0b2a16bc47691a306be24dcab68e3f291a1bec6118ab5155630ea1b8c2310b520dac0a093e706d60d7c61d8c51026e0cec86f411f839a4fec1188cbd1b6a1df40a08c51026e205a08dc1411759003e9fd89ad0f96046c2b781cd04620dc400793872ada38fc37d811f2c72302c5558c16823f174c55a8aab1869003e0e682310d8623ac8d08e0b11da212c2b7800f15a6312c3738c4c801f0734118856f0d8623ac8d088ed1096047c2ad88f1123e16641d9876511e61a5c23881c3133a0a9413c827b04361e04007896a8ecb32d460282950152262caba455b8ab6307c60e86e78dce53821b8c9ad039a08c436188eb2342382c08d856f06e24e1cab68e3f0df61d9494d8af28ecb0a8411d896b020e5acc55a8c1686e308c436188eb2342382c46188ed0ade16646da8c4b06e21d924d6c1cd04621b0c47591a11c1623bc3f8811b1c7e1bec4d693872ade031c579cc25157f3114555c1112d6526b671f86fb0462468470589ad2c060cdc0639653189926b60638b7a8ff704dc58147cb839a15bc11885990b5e1fec47591a111861f2c47647fb846223ac8d08e0b018e2c0a3e5cb1306e22c2a0bfc75129fd046e08d817f0d210a665f7955f184105fe2b781cd046216642d788eb2342382c08d8b9b07661da42b781cd046216642d788eb2342382c14c811b173623bc40f88ed234605fc1548bbb069a0af408e84710386255439f87cb0d2e09ec985878125ee3c2c6a3417f8ade05fa2adcaf31809046e0e682310ade16642d788eb2342) (q (ReplayFast.packedGroup 6 0x1b9e19e8e8e8d8316743a291bd23fe52d2357c4af1491199e1d589ef29c1191e1a782f28c4b53bc38a818d0c8219ac33b96c506be0ac4b1283050b7a217a189c3131bc112360d191c9141a12344d245ed863237822efd4db1131176638e818c8497092c20a45558d6e24e2235c46b12f913868e282de87db15f40558e63293654721ecc125122d0b3ea7785f90b061ed41da82a1042a523400088610de2285c3f49014802f005c29c94ca849722a412542618fd22742126c2150772260a125c623265609ea10ec1611319085e33b867f0b2219ac0b087b70776047c1268624835f16b4ac488ea82b30cec07bc6471cdd024629d91b0801f003c07b81cd0b521e02007c5a9030203dc0b685a9039a0f64048800f02824fec6208159190a16542aa4159a08a170c2ca969b11de0d646418159103e0d0c09084cb02a905662e18c41190a320c63d874b068646f449e8f8881ef02440b6800f039a16a40d78231043a03dc0a085c303020b3c25490f081ef08740e681af012205b400785a9042e164411887b70f8e05042e185310a6a497426184e5083e25ac84a90e5101200dc1f690c7113e1fb407b815921bd03de40484c30bf2058473582212b7e1e6c11a866301ee1a3a10ed3f9039a06bc1188091001e05042e18c2b09c2310419d8984842f003c04881cd18fa30ac62a85df0fd631046418889056e21bc4ba41af839a003c63e85950e75050e2f6824a823f19ac091810b8b8a0872048d3f901220d349fd816102da41b40638071023e06bc373810b2a71047e0b6809127f60584836834d001e085c64290452d3623b48d1838b17f2068c41a4071869a1d8c94d8bdf04c2199c0384091a7f2047c9fd816d001e16a404884a902862b7c2ec8c2a828705b49fd811f028602442d988ed119616a425485910f8e1bec0078c2b04b631ecab685d999060d243b24171ab7e57ac09f4091849a024208fc1cd001e05b408f85d9190230ac0b88c548bb3014c2ca84e1190a1556b63863d17f1047e0b6800f039a155463e90450b2a32142708763101630ac6098c5507360d1408f455582da003c0a18a3509c3155461543718eda06321b4c369176a04445e84369821a043c69c421d8d6e176a0b6c00f02da321a0ddc599075e1d440bf853b163505b60b6800f1b2a31520b8c34510762c220b6c00f039a05b463e800f0b3205c429d817f188105c6b4d8bc3188105b60dd817102da003c6408369113608742d943698b32003cb4d88eb23421764609821d18f60da4b1c8c8286d323ac46a91a10e8a46f40968470843b003c47591a12ada320c3a291d318f105b635781bb02e2003c0a18c8102da15cc5ca416d972a5a6c47588ed2342209c2ec8a85182611a40b641bba08a003c0b881bb2d36320464288ed234608747ac8c54843b003cb4d88eb234217646098c8511da468c1c58bf91c1631042cc8469133230aa0ddc1cd046213840b8800f02862e54b4d8c81190a23ac47691a1104e468c70585d9150a239c6208c1317f211a41a8821c82e3003c64381bb02e24fec1b4956f11350da69fd81bb02e20734007823111360da462a8371035e320c49785c3826e31021b8cc8314de30aa1b4c8fd018e30ac4dd8c408377003c0b88571190905fe705813702fd05c62e193fb0376003c3928171270e050cb4d957d11da23dc39f87450ea2232c4498d67035e36944aa83711a120a1466e41718e4a0eac2cc800f039a0da471f818f0cfe1904360928102e21cc41418337039658921b4c3692d3655f447b8745112625bc69e43699a7636a41c783688e4b003c0e68725270e08c4b4d88eb234231543c58c83069a50b4b018c128e4b003c0e6859104625a6c61588ef13761fc43e38c410df61c944568c828377003c64381bb001e32141ca81b28d5f073411841bb8376170e0078c8683774fec357800f039a06ec118969b11d623b48d091a31c161d020a8c4af2d3623b446584d111de207c47588d5234259c4986873f0e9e51142e1812d114e210c74581508e83073462a8c8518825b441b58c1317f259c4b49873f0df60084349962314c906ee9fd800f039a08c4b4d88eb11da46848d18c55190a320ca70874506c621440dd46af801e073411886af2d3623ac8d08e0b18821c962768c548d5f003c615800f039a08c42aacc850a22320a1a8c3510aa919a61a2838f0785191e0868b26812319dc335867f02c20edc3db85db0d6e1d4c223818d16ce087c0048090887710ec0bb46258bb61adc3a98447031a275ca0189b9043d156609b8c3c88731d8c5ef855906a21acc35b84390a5d184609b8751237915be39283510cee19ac0c8831c8337130400c80132b7e066a279c1370e9628c207bc66b01ee38fa214c70f04b50c9619f831085a304dc6274299869e513a126c66b0cee1d02007cd95001d085e0e68052839f0d3ca7b411f875205c2038d4650d8a18943494015869a502a007c11f0b5206042b781430b2a16b447787f111e2204447688b9001e07342d48071002a073c1db87b7095205f410b8fab1c7e17e434786630cbe0e340e0879924ba574485d83171485085e1db87b7095205f47d590f11c7e05042fc868f0cc6197c1c683250381073e335817d1c7e0b3c37d85f9039e202cb01873f066e1e3c6028ef51921073e06e81cf182a3bd45f741cf839e1aac64880c71242) (ReplayFast.packedGroup 6 0xc7615e835b25a60ecc0b08f8125aa06444bb4151ad3623b48d1844f02a20e2c6044151ad3623b48d188eb23424ef44fc8c0302a25a4a038c7b7087201c217fc00f27f20d44078828915460d6c2778141063a114421b868105fe133c1bb8b8f17e6214462843778ae25a6c46888ed0f5a0eb40dd813718122e94769820b073e388415a8376899f0d6c42a83790ed10bfe2b8969b11da468c27781410b520bfc5f98c512d2659c437d873f0b550bfe2b8969b11d6235447687ad0b2a0eb40dd8137194230248de8ed321be082c1cf82fe886f11442b8969b11da468c36284370ba60e2c6048ee32c162e92228cc4f037632fa21bc6c50aba5a6c4d685d311da328446591a32d820e2c5d28c091f0202f408391bf0df60aac506431d85120edc4e384ef02820d6c2d4831d0e5605f409084cb05f207ac4c0431d801e0a2455183b7138e0c74155800f15461574b4d88ed234613bc0a0878508ca16a426781370a5e10dc878444f87162ff221bc41f086e113c221845121d243cc8728fef0bce5b3c016850c899f0e2c5f9431d8aba5a6c47588d50b2a313c64f8137237a1cfc0e0863d0d2e133a144c31d069a0af400782890cfa16bc4d586a90ae65a6c32988ed1c422b745d246a9869a058478581212816009c11a89bc863b003c2d785a9063a13bc0a0800f051219f44d58861114615c4b4d88eb23422dec6288c090d522c62451cc4f1976301c3548b1690c331340dd8cbc8d8b312c0dd8cb8851316bc14485712d36218415e88ed069a388447e91a311461b1415e85711e164bb404e86fb2d26300c57e828f11522fea430c4ef02822184451c00f1dc64fea430c5712d3623b48d1886107163012430c5712d3623b48d1838b18062fcc57e813706860a3c32c46a9826e0d0c1438658851316bc00785a905120c76771817c851323f465b831d11fa301c1448f0b013a2c5c4548c928cb343641e990de8ca732fc4a98cba8b5f13bc2d485308b571ea4329852e8b2f196410340f181e216aa2c4c5890d621a8c65c458992fa3252267c9b7180d0c7658b8c0710c22e8a078d3f906a203c42c485970d52073455184cf0b3216bc47691a32ce21cfc044824506b626e4b4986fb06391aa6122808918122c6414381cd1546133c64a8245125201fc2928c768b2f02240e68aa3048a2c5c65f8c0719260ec435885968b1307345518245099e26b404485890ba62a2c3544589920e3022267c51f0ab903c69fc8351099e0d440e6867d135623840788b15197a068464840f1811226e41cf8571157216bc47588f1234220442c488a30a3a03c45858c69050e55dc03f8b97135e2872078d30d1632299c63b828701e126e657e8bfb034230224dbcb17192626ce42c8c4e899f133c9fd49ad996e174c65f497d8d42323a267c089099e2bf4601828f12fa2fea267c4cf120e32dc4c9c97b1925133e37084cf135a15b404489931806174c60449ad99360c5465049938dc22ae42d788eb2342264c64785d31929264e986897b197115ce2b88573174523866498ae5162d228e58689b319411b165c4838b174515762b8856d193d0c9e1a58cba80e3264c32e8a7500e2157419345e387761b143ed45e18cfa003a1a8cc0b0bc20d449fc43cd818e30321a8c8a31846003c5518c210ae223845c58351079a30521a8c5990bc6305c47683510a3e30640dd8c0c91c316645518c2106b60584b638bef132a3b8c7c081bb182e041c60696b307660af437d823305e5228e0078aa3048a308460c85712d3623b48d1838b0c7a2fba21cd289087117869fc85e10b52307c007817d0cfa30844708bef132a3b8c7c08c17020e228a470c571073e26ac61185992afe16bc2c48c0d11da305c15e834d2346048447049ab86b256ca2f0c00f27f6178460f89ab132a3b8c7c08595135a041c2d788ed119630843578c16935b15c42b68d10935730844838bee8bc316a49f388fd0b6623c448f85a90bc2307457f8bef052a29f436945e18b1a178429849a585122862164c6f70591262eacc81fc930b029c0528cc893071c1c5dc44cb93fe132a23ec1ff08fa3f7a4c0cfef1ff6052c7f2497d8d4637ba4bdc6a3051237ba4b7c35905e924f609b874b09fd21661d68597850e082c2cb80d1260e527c42c853d11a20f3249ccbab13f924de3a58b54925f1d145e3492981a2277c1e6474d8172574a386c343295505461d885711d461a9cb38874d0df61c34a7b810702a122a60689574914f1d143a88b5091471c1cb5945658aca56da44dc74b1b0521864d5957890a30e740d948439b561d2c6b446df8dbe36e241dc745163520d696a8190903717e497f422787361eb4113480380e604fa3e7c62100451f2e27c815289c30e3c27083c68c5324ac0878579285d18462ce861086e30dc4314827a8f6712bc27d478b8fca249438946658cca0c12085c39d136d0176335810b00b902460868153012203da3c0c9290e251dce4c087ce8123024440d476d9172553c4b547658c5e07fa3a7c97b0ce21a0c38d83ef0bb51d06230801e8e771a0c20785cf0d7e28ba398c33f0e611c961a291c70cd1154e1dc8b74808b17f402243718cd6202caac855300a1051611a946e80bb19ac02e86770e4a063208fc11f028a1dcc1b8473187564db2328c651034e081a34dc2b51ee5084e22d869b04261eca392c3192811)))) (q (q (ReplayFast.packedGroup 6 0x3502046c2cb001a0234007831127f61b8471f873b0d1208c437d86710a6a09940a0858d180a32d42b18c4d052a0cec32c458d8b6623bc3f8800d069224843c78abf0e7e27dc2234535801e0c449fd86e1046238fc37d800d0e762c5412d85b3161a23bc3a787f112422c0a188c3110c7a0c444ca826b001a0c440078995141e0edc65d8ba30b663e044778107103e25b46278e3703610c460069639062224542d543118b1a014c18885351976301c1a485b3052a23b447888ef10ca247c3f89289189e1af464f85a50e7e26d434b943b0b2516963c986350b27147463a458d859616542c696c7137d1636188853509de0b2c00689bf19760a541a4897f0282313c09b86588a6b2c5448a8b16862302341888cb685cf205c17342658ce238fc2fc800d0c6e05843a785db0e722d9c13296348363085415080011591003600683510362023400784510d1230d4616897b17e100360d8800f0b1a1f1c37d800d0b4a1a24165808d0b5214d4ab6817d046201143b18141157e0cec09b875d21bd14d60d8800f0b1a1f1c37d86890a6a16cc47787f10b262bfc60f8bef052a0d243c7898f1bdd164e2d988ef0fe2164c1478def0d2e1a8c0e08c910e7e5a822c9cb0b12f62bf229ac1b1001e1a2406e808d196a2c4c60e8c03069224241438b2a839b0a3c35186d2836301c40d881cd1872241c31e8bf0839b06c4038800f187230dc48385b317e223bc4ca881f0b2a07347c0810712da113e6da8c24839b1f045c641b1839a18f40e6808900a616544cc808900a6283c0078b170b6623bc40f8ba3184232ec7c08349020e25b462783530361073604681cd048a014c2ca85350ae217742c9969b11da468c382890d089e2fbc1478bef17f61ac42958bf68e0b023464d85a901ba2424af290888b272c4c57e8aff0f2e2c2a29ac535180e264c6104535811a32da0e6c1cd122a30144f28c90862332d4aa4894f11a2291c64741cd811a32dc58b8cbb18420d246038c9303621a8c1a989b2836303745379074811b0edc3b485e1011a1a04007408da7f611440e6824110162a9415496030b261cfc1188337036214d461c85712d3623ac477886f11aa207c3f880c7028230dc4df8c2d184a159c3c981370622023438290d926ee57742814535836212ce2288b0083634fec0e68aa5046206c4135c57107363804b4d41b188a24fec0e682a92c062a94007833710161cfc35d8161076e1edc2d480c71e7a32ec25994db0fd216cc0d8941b11de0e343f8821b04d61e4c06c862f00c622d20e6c45101ba07341a8800f0a6a4a24aa08697160230b45f88859184914d65808c2d01a214d20e6d3fb039a286253aca6f184107360e695410cf2266a50cc0dd0462003c4c88a1914ea14d629a849f211129d66108511170528660078a1914ea2ac48444a758a224224537c0d11925286624f85358b5214d24c8cb170a222c5249bcb312c1d1fde1a287f69253103c324835f07661d9c0e58a192d0e22d403282c300764a74292813e91532ea466746b180fe24a22d6c8a9132106be49b8b84819b1ac4585408d826e16542d681af11d623bc066808c94d3421c82684f920f929265658c168ec709141db87b725360d545ef87630ea656ac3ea8df91432080c506c065027d205e40b8a0c896709ec0f286e9093e14d2046c86f11aa207c18884ff0a060554259807d01190a8e15191e889571054a6285d10955286619881cb081d21d638d818c8fe728646c9874b1ab5056609b8158835f16540d7449b90ea21dc3f988dd0935290e35b86e89473152424a48a991522fb43a58bc884b7165493c856d0e164ee412d4a358b1227fc60e4a2f947233fc1d68d5a943b0e54a7944d78aee135a49cc7c912711abe2bb86ae82ff16740bf4a1989de2eaa235c67d08d5285e2bc94968c4b1674aab44298cfe1892164c577085109360b1824c80e30b2c03840f1859603c2081c103059102d613980b485d70ee4175489d913a049a506c161152127262bb8a988de3058c4e4447f82c611fa181c3030fb1184e2cf861282871ee43784035806a050a4dfcbf1137e301a501caff2aee2e2a4ffc58914f927f633e83fc8b5f16bc62249f9989e581464949ef997a2c8c65349c194fe27024efcc2d13ca30e226bc70f1cae4abc26b438b871632fa4dfc511180926de9fe891c935f0eac64a49ad975e2be24c0ca2116e1104e20986b10d3e2cda4bec2950d3e1b4a4a9d455128924be3a28b7691531d4449748a3a94a2186b028c9090ab0e7c8d24567a54e5a4a2b2c5670ac921466278cbf1c1632a2406c3a7189d0dc64b583712bd64b6a362c5910cd6048a354cd4712a919be15e8e1686e31aec1b8969e8ca72b3c8398bf88b5f2d5c65045ab992232ec4f28c048ae701acae6455ba28613e48a5452f82ca156a0b7c39d2b5a05ba286c02b033d133e65c8c4b2afe32d2265d00309f24042228c5a903020b2c1ef807085fb19bc17e44398f420be221bd18f22e613e487943778996260218ec64510190bfe24f864302550a260ec82f282a343c4a98914c80ef0714041807681ff0e0407f4071a7f20d44078828905fe031c2d48071057a003c551835b09de054445f8df312ee15cc39f969b135a59c453488ec82a316a403882bd0766003c551835b09de1574b4d89ad11d623b471091a102a20c745d293bd173d) (q (ReplayFast.packedGroup 6 0x180a09dc8a7035d04e6350908c80b3520cb10400f81060802006d3fb001a05b4007868108a201645f885e118720e7c0d98c3a801f16a49ee800f00b2114409c8599184e5b1c5f889950376113a007c1a100b2114409d813918720164228800d02da1a249fc956d186e003c2d941a180b2114409c813b187216642288059185e49e4006816d0d12114402c88f1123e2fc461a897d1859003e478891f11d64684228804500b2003ca528bf1186a30b46128295062904ee02c84b282730164228800d1875033664d8f071911016600793f9076a01643b480cd073607341f185711922380452340cda7f2003c02c85e1001a05b41da81cd0b32163c066876919760d242d988eb11de468440f94a5189e11c4096813b02721d340a940cd80b217840e682311376313c9fc8231001e016415485e1039a166494d8cbb0b6623ac8d088f308e21a5c2b9925b2ad5016602c839b0366073202cc1a1039a074402c8c4b019a171c65a405983a2068402c80cdaada32da02cc00f27f2074406681cd0b3211440fb8059196a32dc1a480450b6623ac47791a1103e0a942388353038604b46e381fc83ef4fe40e882311b6a32d465b81cd0e8a4fe422880450692003c2d988ef0fe20a941a981c30eca1e4a0e8c1a1039a16cc47591a105460744ab689f883a30a8c06685b311e2247c47591a1034207340e880591146310c5f98c4d0d3e538c14a943b0a3a2c820e8c1cd046226ec2d988eb234231343a291d318850686066800f27f20ed40e6859908a200340d0805903a232dc64d80450ada044493c82a503ee58dc26741d18342033415183110b6623b443288eb234201640e683510222228c0e88c4d18860e5c12d4351801a16ba18ac69f0daa0a941a981c30ec9096ea7183490e1654820fbc8ef103e23ac8d082a506a611c40e1812d2a9607f20e8cbfb17fa3014a71811106921c2c1b19520834303349fc81cd001a05b411889bb034216cc47591a1062a0d4414a82a3188a358462141a184621144006816d001e32dc64d8c4b0342096c65a41a186aa103c34185d10b9e1d9c0e881a103ed0a8e15193f886a307344dd93f908a200340b68c0717e62ff4022825b1252301218ac00d0d1236d442840cd839a296406683152ada2c5a18ac0cd039a2c4c5858b150b661a7c47588f12342247c47982310a3a2c1c31a86d0819b0334188d3f92c72003a066cb15062207342d98afd072e23b443288eb23420d245858b0d1626044438580cc862300340b689950d122642135c75d066107360e685710f7a00341358995157216c447691a30716003460441cd839a17840068cbe839b07349fc800d054632fc0079639001e00340b68689062a08c46288cb9197a30242d9829511da219415286bd0622328218ac00d19720034007816d0d12302414a82a50b6623ac8d0800d09de1df44f784ef18a2050409b89a683430b0c0d042a392fe003a0e6c00d1631068619883b90b221ed40b0800d0b522674260804d0b4e25aa078c2150772275c0c982150772275c5a482a2819b5484a7140718692294a007c00d001e0d446118aff0b3201c45c58a0f132a55dc5f74071801e003461181cd18420d441f18c1f1452305c07885b311ee224c27e8c0f00e2147c118407193760f32007d3fb01e200340668315034201c41b5800f137230b41cb81b287c715c42cc83e2801f03c4007800d0cfa23821b5c3b1034226541f28571107626542d481bb188606041b58c9087cb06842f08c92862b033400680711876073465f85711452328418a8c09050e0f941188c950d62147463b43e5801a28a465085710a2232f42958c770d62325218ac00d02da1a0407840cd801a2c641d881cd162e15c40668ea2839b003c33e80f1801a14d456d80f1132a14d400689ff039a2fbc14a8dee839b0c540e640f181e2073418a83510b6623b48d1855d07ca30822aec00d0b6623ac8d0956d183e28d447941cd801a308c0e6853487cb15c453141cd8b6623c448f800d039a3252078c00f0a6a1574078899507ca16642c98351182e2fbc2b692791406268c08888ed11de303c432881f0fe2163460f8595145230822cacbef072e01144948e3f0b2a30322c6c111072e1c2c35e834905ba30340a9878f056a0ecc1a990ca87cb15744ca80f1001e119429a800d1846328461d8c09153a15b4514839707ca04442d98cbf174a23b447b804510ca224c27e8c650b1a32f44948e3f18a2165637d875e8b1b16cc47787f1103e23c448f88ed1196219408883970e16287c1f086bd06921a7452982df09621d5c3c7455d88a216342ca855d0ba60d4461089c1182d165629a800f0b1a1654344831506a2305c5f789bb04b615b450189a3181a307c0228929181d164e2e981a10ada32222c6c595001a328461d89c1126e32fc5d28891155514d6006963116262bfc58c895d1d250b9e71b8a5685432924586426594ea2c5a0d8c291052e300a07ecaa91609023607e81288113156407a400da7f20034132821505420edc228808905ce4fea044c2650c7a0234132808900a616cc477881f11da003c00683b7187214d47c081071c6e06c461b896d184914d6b058b8c84cb023400685a904ca14d431b817c84cb114404693fb0b1a1b8471f82310df6003c13285b311de1fc461b892118491636046853588a2277c5f843118b52) (ReplayFast.packedGroup 6 0x5e42f9421f958653ba0c8caed159e2ed20c7c985163905163298ba71611016691680110026342a022c7bd0d9a011401285bd060a1ef43668045004a217c15384290cfa14a40bd866b0f7a1b3402280250cfe5b143da81611c7e252438a83bf028a25ac815821f00b10516adf8144808b12d433b866b032219fc2b78305099e01140c7864106ae072c31682030a5a06b2267c4b5085205ea25ac4ed03010c163de86cd060a009436e929b030106d65838c691822319c63b81b517ed0c1636c94ef0dba1b6c38a87210f4a19fcb628a3f060a11f224cc7bd04be15542d195590a4608c447a93eb0a5216141ca8c3f067e0e9c6338b0718d6304414583c31116223442588cb103e2414164815317ee30a40838a3d293a19541ae82ad2b71074647a8c3f067e0e9c2918529046204dc24c84b514c2223440f8153020e3e0463581d117ed12d624c86cd11ea30fc2918231026e0cfc1e0814118ea18dc3b0868923e20acc86844998a4623d42d1814127d631c458395590942304463480dd01a2413212fc8f5187e0e9c63a8c7118ce2594583421198ea0cac63340afa8ae5a5203ec0d11e06223c48f88111112230c429828b075225944d886a31bb2097c34e8499102601f410880af2bad125e54b930c888f16743ab43cf82c20af47b68f0a844f468c7ac857718d6150442583950752082ca958227013a3c2c61443c986960ea414b8c29107629443848b930a7a14e452a8f81020e31a43e580d1092d0c361868d5d1b3d0c363a2874b1ac506be3a383af0f5e0cf415b91a110de06bc43d87cd061a16bc2d882092a990e5e01286cd01d50dc6490869b12e90c762bf839307923ce444586fb104e154451e406f80de4fca16ec57f0ec90aa62d585170e8e14d212ac5af01a213f2116c55d050e16ba012c025030108ae2318506833302641c6415d802216443da867d0cd657ac231896b096a15a2012c4cf004a04ce051856c818747dc50a4025914e19fc2ae857306a2229c2b6867d004a01c6054858c804b48641cb833b114e15b433e87b50b1e058471f80450cd601c4adf946d004a16bca00820b050e270c1c68849079e0f4478c8f1b294500962c781610cfa16341cb82b70f6a0ed41b8838d0966082410d87af075e030c012803b02662124427887b11661504a8e84fc82670dc425982a90cd616541cb822b2c7215c43a3813310c61af42d2831d088d04ce1d787af06760adc8d0886f10f628c4186854702ba057c09987d30fce238a038c58f1c7e1bec0b0839706760adc45387b512d6041c3ff82dd10c621a4435886f109a20844e185af076a0dc4b1c838d096615c410487af075e01c43a3822d10f6164c518830d0332195c09982551c650dc60be8e3f055219fc33e8759154a49741b848a781d62c4a036c06d25b519962f38a368137086cac3809b04ee47848f1866491473724a5f8d7c91371d1444d4891826e310a42ccbeb0e162f82428c5c9139920eeb088c28902f273ca9e813e8d63088435889808cbf197c5eb86ca901717bc0cf47f5959e22a40528bca8fe70a3c14b8cfa890f191424347c78d2a049c08489e321891f0614b87f48f7f44f48a184231ff11e5e5438b5f067e2d42342c7c702861a123c4c6830f111bfe1a786fe8f1f43cc8068149217d0b06160871905e5183e307860b23151dbe21f93d8881f103c92045c38b8631f23b2cd5f29bd1d8e687869f1a410e1e1c388c88433168c1bd821504322a04a3b475f882a531431183e68c4b1894a704757869603de3a283ab26090246048853901ed12d625a84bd02510cbe1a9832e8e9f24e43f98d8e8e9b254c473473b8e8a272a396d6c52ade04a2388c34b11f11c161d3833f15591896a4c86248cdf0d3c337436f86de4cda2d8c2a505621c1407585b08e0b0a943828055056216f406f8a3523051c1637282a518411b9615282ab17de0a940bc8aff1dba2e2a370c5c5295107f618a81fc8dab444c86784f922391ac651080a517b119c615280008c0704dc62545ff870a009c17845e1a92a1efa2edc41500ea1dba226c44d0082100a006c00d0e59174e00685fe8b8f0034aec45b3801a33522d8c00d166916be0068c1a8b5700345e245a9801a35da2d3c00d1af116960068c988b3300346b64595801a27c22c9c00d18dd163e0068b9c8b1b003463f4573801a31222b8c00d195d15b60068b108acf00346a7455d801a300229ac00d17d1147e0068bbc8a2f00345f34511801a2f7227ec00d1919133e0068cb08967003465944aba01645340fa913088e30e841cd8aec88a301cc032845487cb103c22a40f1853e0f9407883e32ce5113e2db8568881f149ca3340f1853e03c21f2c29f01e20f9420783b9042a05844eb829f2ce61c5c1f792db034e17c4711440face647845ea43e593da1c5a078c67b000203c21f1c2152d090f362f88bd4873f1ee43dd802286ab0d541b5438b8b06145a1b5c3bd28ed0d56460955486a3003461940cd819a328218ac315185e1c1c61c43158e122d1a188d4e312be224c388430f8aee159a151d34d0d15096e18780b7047d07f63728cba83ef003460d8c7f1966231464640eb801a03aa0e8c5772d5107360068c0118fe46ec64641bb882a187425541a18b22058471f957b107206820d9c87f255e1aba051c00d014506be19e8e1a83434a3c0c6416d8b3a))) (q (ReplayFast.packedGroup 6 0x1fc44668825234202c45c9951911fa31cc635810f0af2134caae854309620f7c60894c903c230fc0638e9318e107863a3937106861f4c3c886ad0d4e19920e8cc750b26078428d81d1105e254410f8121185226ac2c9894324f618841db80b11726239c5fb8219107a16f47d5421f98ee164c0f0851b024231d461481d118e620948d0859318da0c34a1686e515b107860e88c7301622e4c63a943d18d507460908c290b2620940e88829119a235463a81e10a5231ac1138bf707be304410f8c711356031c63b8611187d089e1ad82238556068cb5b421f81622e4c1d0882b109a54ac108c0a5160d07860588b930df61cac10841d180a6148c2c941b583c21a4a090c1d10b2620a4466821f18ea048463682c90369087e0e88121105223342c980b1172653bcab686fb18da084650b8c6a83a304842c9882918e6074463a805518ee1fc4a7786fb115a31b20e8c82f12a202c48e78b92824302c45c9882910ce074461f812118e628542c986fb0e1253bc63a4121848a074461f8121104a46846388c772c0a31a20e8c5930a460b2c05881d1024e164c1828c7306920d4c85441d18a36164a090c0c7024207440228c7483a3048461f82b701622e4c1cc82cb1052219c2c98c73067a0fc40e88305043e366a0e8cc73024230fc2c9882910ce207c0588b93021a28544b686fb29de146c6ce4121987e20a443380b1172604846398709142904862c9882910ce04840dac52918d5048661f80b117261c3c50a40ef814e58f202ec05d18a502c602e8c5302f2164a03ec3a9050a3b0c4d2405d816231dc9cd822300ba1b349ee807d04be4f740e8807d98e6059c11181b50752017407791f106960f2c444888b111a230c8d1881f04222c1c0908c75044e3b8c61483c9112a14f403e8c68844f017463a822717ed088e02e80ef23e24f7411180e1187e4e6c12e86972326475c4474223878205ec9ee805d01de1b341e082b3044607449ee805d01de47c4263825d0fae44e41dd8c3f1c7e17e450985830f6e0f046398d550e96449c07a8361151e5ac438e88390902143c276425da7ba38fc37d84c70776168c1e084cf0fb231cc39f8d5514a9088e71f85f9098e0eec2c185a30d1e11143ea8303099e1f6428495d0836b03bc608405d81de30449ee805d18e203bc06e84a1160e2904634412198ea2724635405d98e20484639805d17262c1c1a580ef1822319c1d4828b036a31d42bd8f2b167a2944635888f18523c2c408809d2a4e31a20dac0ef18220a2c33f8bf70722082c054825d0d1501765838c67036a30fc1c9812118e64c3c413888b044601741d4828b06960f0a02ec12101de02c4683805d1a05088e987882f12a2048463980ef12ce341477391cf198210a467341b587260e9c0908c73068206d414583c31116209c9878c66836b04846398341074e03bc5028d0082434e6c09093dd03a20484638804518ea12649ee405d80ba4a2429940ef816231dc0da93dd158e31c414983bd0f6e0e44583822318ea3b9c76e8c67172603bc0e88889111631cc46a884b2346201443f87c5185231ac29c853b079e146c61f893d18d9088e50093dc836b2fdc58393dd02422b1c1de84c7036a2e4c10e82b527ba31c463a8297072a03bc44588652346375463381d11f0202f46398107069621fc6358f0b2a2106d69ee8121077a131c5638215160e31c463a82972c12319c0da829f05ce00047a041b598ea15fc7b08c28824302c463b40efa7ba1c141e58c3f069623d463940b1960e03bc05883ab17ee31a4aef88ba81df02c41d593dd07822c1c5fb8c691176167c44491a101de30fca538e0b18e6148c07a40ef875631a42cf80ef160e02c45fb88bb111246843e88697092e304425a8c710e7e0ee409082a7038654bc1c0821b23a20cd2090c4b52ad631c2077c0ef18e902c60778c75096a02c43408c708163088c5c98161009e2c1c1d581b5016230fc45082bd069e1bfca6e81210df60c7479c828b18210c762bb857b1b2d02c60da8223172612d4530833f11124684705854118e2319c63982ad0af619541ae80b1156d06d60da8c28844706d45838555187e0f74639831d0d02088c156835d08b90c762aa8c3f07ba31cc0da84b5075630d418e835d0506117622e848c87bb0e541d593dd07820d041ee8f2b2bb6167407a851b1b3115562aa81b5160e10a43408223844634c22aac1b5096a30d4214c34f0c9906d60778c75122231ac25a8c7107561fac44591a327ba1a04633857b112a14a463940ef81de0e4425a8c710cfe2fda077c4b518e24f7433f8555085231a41d58c7306960f1c44788112bb6277461f8697160e1f246338bf7036a02a4148937901dd155633e8c71096b15542b78689096a2fda2b7cb0718ea0e54b348c688aab0eac2aa856f052e08422b7c6cd07562dac5b283952a760cac4a891f116d2224c07883c7067e30fa2aad3dd085231cc1d58b0706960a5c1e588892342538c6344551872a111a2a0c2cb0ba60eac1a58f2b078203d428d8c6a8a0f0d0c3a3870d2a6a24d429c952c861b1e1418681410efa4fac87c44ed94ba442a111c3931066209c44583ab141222ec549857d044630fc5508c3519ce331c33f80f0885313b41d58429071e0d141e3888923423c1c63444ed808a31c2267ce3f0f320f9a25ac63f18d110a6b628c28860b) (q (ReplayFast.packedGroup 6 0x53bc37d82ab0d124a6c63d83c3188904e60658c590b4a178c0778c9b0f92032c62c835f161a3b745fe948d182e037c06e82a1027103be0658c59161a011464f85a502f22e641048c7b28fa20ac45e80ef191108260228c9f0b4a032c62c817917320e842bf82b10caa0d7c58684a10a461a043748c9717fa1a5c7708825105e46844a892ab053a3112065c5a5019a32740658c9b008a195464f8395041231ec1518523192e086c65095a30e6255444458c450e7e468c1ab87a90df64a9210dc0cd193a032c64d85a5041231ec2918c9709422b1c2968c890ade0374150830d20f908260668c9d0196326c0228c9f161a08247738bfc8413033464e80cb1936011464f857b055a086c1048ca08437033464e80cb1936011464f8b0d0756162c4bc8c2f05160d7494581a3182e071c16042098196326c0668c9d161a169456388f505b6305c06e82a1188a050464b828b026e412a065cb0d052e09a403f80cb193e0e5410d80cd193a169447a82db188a325c19f960d026e3eba065c0cb019a327458685a50a861a243418c2f17fa0d141048ca106aa305c1508a2b1911082658682970411032e586826900fe0a5c36680cd193a169463d82eb0b06150c617838f068a2dbc5cc830719420eac33487c1111e032c408891f01e61b4c04e80a90d4205dc5fe8c170d4a4e3414f8abc860f033464e85a50b0623d416d84cf0c6e15bc0a08c970b82129c06e82a114d10bae63d8b0d193e259477383a707522ff462280f1182d09a60668c9d0a5a169210dcca104130eaca668c88819b2c341a580a719360a5c1e588892342033458680a719360a5c1a583cb111e247c44591a30b4a082463d8dd5193e280460b86d30d463222104c5a50b462c340538c9b052e0d2c1e5888f1022082406580dd2aa63764134807f093a44c2104c5a50b462c340538c9b052e0d2c1e5888f123e0824904955284132c340538c9b19120a5c1a583cb111e247c2d28c17054216d4844849d09b5029e1a58b0d0b4a029c65085a3158e305c1d4821b1116223c408820918f619f464f87ad072a1a045fe820b01ba0a844d491111cee41d434b87e30fb200749bf8c45060e414a10dcb0d0b4a029c6508ac7182e0a2c59e42098b4a029c6508ac7161a305c14585a519120a8406e8efb0d5601fc4e28bfc814f029c153821a814f08240538c7a8437082463d867d193e0e541518b3d111246846f38c97069632244ee95e10b3e1a5c62295050772070cab589f50e7e536c1c0821b14f60cd2053c67d193e029c58642a3961a0a443408bfc84132c34232820905220a2c5fe8c170cfe03c464f8c45072a0d046444209875608241958c9e84132cf444687f11116212c58683ab069628145cc81610f6a19fc5fe8e3f015219dc37d82a32bea305c10482a7224e0baca558c44814f305c24b8c88802f029c00b8c168bc705e45cc42c1858209422edc4db0dad094e8d0885304a621ea2e9c6ed0f9d16a636187de8b2b15ec50e441f8842458207bc59d01ed020620f80808b27107c31c4591883e4eca2c7c41f2541103620f840c8857107c967405d88560172216c42d00b9109e213805c884b109402e442388460172210c42100b9136e31a805c87130e3c3fb40b5853e02d2133c26709b506465108190863b48a418e4245872209121a0c3412bb50e1e1c4838686230eac18844138f92104a07fc37901fd088e1ac82228af315eca8e456f85b61d7a2b3c3ab0c490f3636c83cc8aab5a5c517444d8bea11322a3d4ef0265150eb6281328a830e3c39240b5877a02d229ec3530f3503fe4ec80fe86330c642f1453b87362aba284c0970d71119e1cf84668a0f0e7c31d4503933a1cf2280c0f500aa014a16dc52305b513b6a2b821e89b7077c906821e896b3e74928449981d615b20d7c1210a72151c3e181af1289117610a83b5071909fe13f856880ff01fc02e443d92461abc383857706c623344a587c284bf3d541b0419ba23e097c7fc41918d62337a0c7c18f0321048e2f885b71c7e1e8424c8123087a187432d86c5034210f430e96b10d4a48aa0aec857068a0d2c5a14123893238fc3d085830be216dc3da815d0a42195c32581230d1e51c42eb8661033615a2091c5831c7e2844947845d0b0619cc09184b489632b44512415d9c7e1e8424c853302f217c42db85bd0962136c01d81e703f2226494e808702ba186c198914d0f2e292c0b9815082bb196c33f86c502b9136e2de805d0932221c3d544b5a056118a258c49900ba221c2de81fb0f55126671f85b70f6a13a426d845d90725ac222acb83162910263b186a10dbd0fae1a5815487bb18ac30f821e879f1efc02e43c9a7b2176a1e1c57d01850cf62fd92ac863b483c9d48276861b102402e430582762c3a173c67905ce04aa181c64324250b9e1cf8cf2850b16a419d856684bf03a4817425d890a4ca2039c07327e5091614888f8844f189c10fc4550f460172108c3eb00b907860f583d483a3140c2a1850082d316743a2953482430ebc3b940b1875e141a02ec05d02d231d40588b930242210404e91b5020e584c6148b071dba2fdc1ac82ab15cd05a609080b1172605a461488fd18d6043c4958bf70d12319ca448b0682d304840588b93073239bc086857d02d2319c344821117ed04860908c290b26074402a8c7713aa53bc37d85831052) (ReplayFast.packedGroup 6 0x5e409c800d0d2a0aa416e81670a6d0aa60bc82a885bb2cb4897417782ee0ad628e807e82ef05dc139c52500fd05de06e83b502f2028c09c800d0a6e0aa403c8161028a1b34038865705ba58d44b486e9004a0cdc136827306a222d40ca8027101205dc1c6856b056a14ea16ed02b0d4a0362142c0710cae208c10f416780e212620add04101ce42820a2c1790931048609084a882731ef40bc8499018e126436680248227276c0e2801e82130a141a8408f812e023c90540ef856205ea076c29f2ae5035e0b28163003d034e20480ec8187115484740a18be2479a02dc05b0ada0e8406180a101a62c0c3a3834324d6146c00b40d396062c3c3e4877d060a04dc0a090f88143030c58a405b80b62c4c1588ad901862c5458091cf129e465c06980a115fd034e1588ad916022c548e7894523424c3458540a182ce1c048fc810d17b5016e5848b0b074254ec4a6891f117a251446191a10f5a15f40ad84590d3e167c16e91d30c264c34a6a94eb10fa1b4424a80a1084213c402d80d3114a1032061c0ef018655b406b8107021a22fc58040c381862c0a077c0ef02ce04242b680d729de1bec09c8b0f002e044c58041398a4615b2077c543002e043c06b40c38ada14a406180ee81af1c0458b40c3821e030c1ad84c305f615b40b38b0907be0f0c09c8769018a0de429680af0422035c0a2901c81af57bc32a82b1271a051c06b9221244e54021e1c0c30a860f7c57f835b0986059c5848b130786088c15581a30e520f64a4743c3995a2bf2061c0c316020f0c3878b1687870f0c58440c38ada2c242be94ef0df6030c5804511abde4e32200c5f1080113ce1d384f28a0f2b3c66c80a5179d13f613d81e32c0513b62528b82899f453c8a0842122890b663ad82d90f5112de0638498809b04a402682c3106912d6909821e860f01d4183442b89be517a13fc19904fd0a6e783869f23b5016602c85d1082900de01b8903240a48ec14d8590837b06f499e842a87eb0fd480341cd839a45921f9c03907e5129653a8aa9019b3cac06642478c2a091a1fac3f522bd128e3848b4c89431d14421449f8422459224bc6e900de087a246c4db079622343f887230f2912062bb8a3288734594805842722fd0b5e85982d722d910a689e8ff9084e451a1fac42322d50eb63d3843887374f3ca6287e0873321645e04199833215a2104c20913f50e5e2d487dc87030e4c1c88b8886cf043c0888b8c86bb2f8408683419a8a043c5e041b5869a0af4a9482b123ce06d2183ca5f273a1a4a17ec4db0f250bae03f815485b7451c89e842122850b062b685710ae604cc1a884b3072e06be3a38709073606ba157c28d09690aa615880ea850b0d2414241cda016108c8b8402f842a0ee4450802e82431294038c4a303020ac4b1a84a3093e0734251849f0d9a0ab400082af00e20ed433f82f705fa1da4078802502421b6c1834121a4320aa428885ab0a2e14d428f87090b3e0482038c4a300e215b415681f784aa4d4a038c07107ea0aba0b7c1c9001d01c62518573094604cc1a882db09461b34012849f0ada0bac0b7858d0aba11640388ce882df128c24f86db05820abc16d856d05060c1c06e825503ee0edcaa083410b5e16cc0a0816e83ef128c2b682c10db60c1c24f81f686831b3401282830ed216bc2b8858d0af61b9c25995392a821f6c2d98141276a4142183c3b50b0e0d9c4b442eb894613f216dc2db094604cc1a842db89461b3401287090e1e15c429580168583128c0be41cd8ada1b340e68024855f128c0c0410b84ea042a151d16322de108c804429d8bb2151a134c5ed0d66007212bc20700ea13b2129c6e90d024f3c1fe821e849f01d410f42498dea1de2104c8a304121d146bf424780360c2c498424182e657ba10dc0070805082e31887490f2508263a588a282df05bc104824f048e4332104d0490492413a0b7d0c921aa095c8254159933a585c41b40d1826e22440688c0c824b12dc09282f482730d6c15789c706f24b4c09981790a5216f409c86e904461c64240928a8287106c10f41398f421e7432082f52bda0944092c4b91f65042e35a8506802f16940658c590272326c00b8c9f02f22e640858bfd055603bc64e9611185e0d640d1848d122e1a040924139802e327c2d280cb18b205e45cc810b17fa0aac0778c9d161a58446178359085252346228c1706860a3c89340178b4a032c62c81791732042c5fe8b0d00aa19fc34482cf1942326c00b8c7a8217042c64f813904162c3414380cb18b216940bc8b990afe02940b7410b8272082c5868287019631642d28055194205e45cc839d014a042c4e1816f18f6212429c867d23423a4c64d413981de032c62c85a5182e16c41da8139193e160c02a94ef2c6a328437d85f907be05e462280010e7230bc5cc83af056e285429f81428273032c62c8c1701de2c342d287bd02f20f7c5cc81fd235903be0658c590b4a03bc65085a300aa05e432e82db193e2e646228c970afe04e460b83df02b230ba09cc0cb18b216940778ca102f22e6402a8c9f161a18f45fe85a30cba311493d869704820a1c1d682a11f1903be0778c9b0f5e032c62c835f0b4a2c3409c8c9f0a8658e46178c1707621a8414781791732056c1cc820917fa0294a95820b1092528c0b78c450a720ecc12942098a8630bc2d280cb18b2))))) (q (q (q (ReplayFast.packedGroup 6 0x343408ac7038e071414f81c313b608540b0877d0f061ee437a838d04e22acc0438e270099016600680590a46003402c802f038a0a7c4ed806b0a5214b403a80870ca2100c08c81cc80d700bc02c81e303ae079452680bd001a051429685bd049d016601781c7038a0a7c0e189db021208540b08a7106c2016404b806b0abe15841c6826f149e12f408084bf0f0602d2035c00d02120a7c02c802f03860d840e381c513b6026c3be8ae90aae146c2908403019601aa04dc00d06c229c404d8141243a5ac47c0800d0a36148494e85130b7a0ffc065821e8137003405a85a10a32148404385f6812f003402c802f038604241b08a71038e071414f82150b0a05841bc838502060c8c0608a6b022602dc04d8097089d0306006829f13b65ac405b82c70ef602d428d85bd0a423cbc04380cb085102d607a816701d90166006802f038605844c6810300b25ac4aaa800d0b461edc0ba4059801a01640b0898d077a168c50087b7005e071414f81c3042a29aca9b80b707c6499a02cc00d02c226342d1802f038602d47c0953724cd00be00685bd005d00ee4f19152805f00bc084803b06c229c48a6403b853e01640d2803b001a08540be852d0a4614a42c280bd0912227433a855f049603ec060821e807700340d2817d0a521a94291852d053e016401d81cd250a106c1298ad6834b0034017852302820164b33419b82820dda0bec00d0a5a14a44574059801a00bc08489db053e016429685210106149c229836103fe069c0be819b2056036413d419b804e00ec34a802f0282042407a836114e208540be812914d60ef43be80ed2a7a064c0b3417d801a08f4b584059801a0a7c4ed803b005e042410a8899010e4a7413d827700d201647c08e27079a16f40bb83610f3e1e940f787850a4643fc07a817d033600e42f5419ba1c6459c27c915882fb05f4870915703030c34448417d884245bc87382d7221e0c2c6124179a1c2439c21090ea82ef00342de815080d729c42674059801a0ef41bc801313b600bc084812903a614a428d84dd09d229c41b0877d0df2133c2f88193252d00ee01781090d1201641b0806b02ee003401d81610a36148404380130d4a5ac4091837e82ef0034084836114e2280433f80f502821df4076829f02cf1df40a0816721ba44942ac82970c05059e0a0874f04122d2c14b90d080d70034017810900b20d843448161024601aa076c13b0ff64372035c29f040901660358059001a0e2c311956f0822276c13080ec80b30034035838b0b9e1a24ab787b50b0a058429185b700b101ae00686892ade221ca77867f0b0a1d7429687a1094e087c01d808700261a941bf96b0805f003410a83b9005e1a240b3956f0716221c035803b29b60a0430c86230b7a087a035c00d02ce00bc1c587672ade09341dc82150b0a1cb44e896b1047609dc035826a82cf0034017824d0772058410a858513b61c5c0b38685001a09344ed87172ce61a2414f8a010cfe058410a83b913ae048418e931d066205f40bb817882fb18645084177801a018c0bb8e2282f3003412d81f103de05de2de800d043e0f949944167801a01aca3f851b13a100be0178f8101e1051600685290a5a0ff20a1c27900de09da017c9db005d013600685bd0f3a14b40a1402f805e05140068161077203c434385290099056e01c9442828b0d5c0174139801a16140b084750b7100be0068161042a0ee44eb80f12ce6276c38b829f0d0202f434383ef047e1244013802f0a4e146c2ef85bd275a0732099c5270019048628d800c823316f4006410982f20036006856c81cf483c10f40cb8be2196a051c6451485009648880ca801b042408c80e7014612640c082b10d9a00943de83510ae615c438481330d760704aa0881b02fa171c0a0800d02423fb403885df09f904ce08c82c1030104860c084990562039c35d86e92a8200342d981412a7207ec7f54119830258e4073c1810932039c15881f681cf039c11641098932031c0c040e789320604158963501cd03ae5a2911e81d31ba42ea821e81cf1264073818102fa0ac434096390caa0d7cb3c86cd004a1ef405180dd04aa048433d8a3f15aa1ba42e886210c460b64118814114d1039e24c86810932485c07382f70242037412a908881cf15cc05183510ae212cc24c86cd004a06bc0c0406da99a0dbc6f5400d801a05e425b400d82f20034036807f01ce05042d980e9114e0a542ae40e980e243c2073c179001a04e4051807f00a60d440a085b30cb2042419d852b02ed01b60bc800d00fe01b41a985b30282039c0b38499055601e432b820121a603a411e902081cf00341a9814102f216cc155807f03ca03ac03890d301ce413491e86e881d705e4075406d82f200340a2853100fe059c15581790266003403f8079027206943408657040a0a14036814f021203c4139811912b6056a036c30100da066a142c079029a16cc180819b01e2072497441a5855601e40d2812d029a2aec0cd41a5855600340d2814104e506961558139001a01e40d2814f04e604640ad8f8101e2256a08cc11902e651fc5124273a1a601e40748abb2041069615581790272229c00680790602066c05e80f10b5e256c14790d0828b01fc295807905560d7c2cb962b034a05143b4868128720a120bbc3510b4e17742cc400d84e605e409982b502ee) (q (ReplayFast.packedGroup 6 0x10a403a80f50b7e0d7c0a5814d026e286c91694c504f2004c00395ef0482025c19887a904ee0b0400b84f718a2313c37d84570f5e15dc6fe81aa84e7043c13942a3834a1dbc0b381470675017608c805c8437180c652405d8546086c0b381a500ba051c0d394c500ea0cc42e1849f002d0a8e02e81670b7d086e0b381a500ba051c194876f02320d7a02ec21b023243c40b381470232073402e81190436059c0d3851102a1017616a879d0232086c0a38167034a069c00b805d0422170c19881e70399017616a8119034e069409280f5002e1e8471f82c90f3a086c0a381670546170c642857700b90a8e0a3879d034a049407a82a3020e069c00b84af026e1e8471f81670aea017462784d1119a252c6ea42a3854613e489d814b21550a8e89f814b21610176257862f06620d0426888cf1162079c1e782a3029a13e402e4341820e052c0eb9431079d0b2616a87a10c5e04940b381a5034e0d0471f80f50ab2005c62a8c63095e08442ba8357119e0b242688b5d184d0d5e4588b0500fe10b21a0c2d50f4204940b381a706ae005c5c8810f03b60d046314357824a069407a4341802e2e4462a84af0aee387c10884ea85ab059c0a382d382320cea12bc21122ad086e0a38167023206ee0e681a5133a059c94e418186ae439a0a3c14702ce069ca2b812503764c9c10d960702ce010408c81a501ea021c94e8067053245c40c090f0843706ec0b38041253a069c0b380410232021c3528150837706ec08c814702ce0d420ddc1a7269e113412b8376828f06940d38167043504960b381a5034e0b5410d8147024a0b4c08c816703760d7a194c1a502ce5a720ddc12505a604640d381bb0a86286c17ac109024d06ee0928119034a059c02981bb0ff601fc80541bb82ce069416a81a7060e06ea16ac1250232059c0e68167034e515c09282d30232286c9ed81090353049c9d092c6828f06940b3969d024a0b4c08c8167039a4d3c1bb412582ce06940d381a9021214440a38125122e07cc1a04125834a059c0d481a70212144419482d302321e1416a87a10f3a11340f981db00a6049401a8137002e17746124035a1da424487090ff21de1bac266803485ab06940b381a9028e069c084851105a6046416a806703fe515c17a42d5810e010416a414780d2110403a814683530ca40b382d3023206940d382b1054a07e41ae810903521dbc17a435d821206940b381f9034e14443b7834185a604640b381a726be4ab416a432985a60ecc194944f03be2b62194c109034e049c169817685eb049c16ac27305b6052c0bc42d3834a059c9e081a50232095c0b3814107660dac0e64257834a26740b381a72a2e0ca20d4c1a5034e4ab499385c90b8a3f3c3d481c10f05049608c8167034a069c09281a92bde4e3412b81468353069c0d2811903520b4c56c814102a10b4e1a090ba83530b2c09381a9217504960d387a1024a0b2c09381a921520b4c86241a9859604441ae41258c9217c41cf879d0f42040c05a81a718725adc4e381a906f20df409282f5004612e44b942d3834e059c16582d305aa049c1b7945721310dbe08c836f03e643fa1b7c119034a059c1e4816703990496af6812481a71154069908c8653069ca2b8203133a050419491ab0f510c4e85b831321650cee8b2833b22fd0dae4018141058655121afcfeb21d6109c870435b8cfa19fc0624357884a43aa1aac145072d0d468bf9171084a402a19dc42122e1023644d808c80b72c6458b805b15d50c8e3648432848f1e1c123421ba45a10542e2821a813718642f893630136489218ec59f12c50c4e2128fe283db58a491f962903da0cc2123c6eb048d04f6a9e84bb02790146073805081971864065430b84aa09bc9c84301875628ea139c273216d0bde8bd841f22d909ce85984212159026e0a2827301350b8614b828d15fd0b765d08c8313d2324216cc84516050b5e5d087011975023e2fc9206801b023c00642cf891a0032134c2690019048e091800c858321b400642b58a020032142c31300190a06207800c84f71d7c00642798ade003213bc72d0019086610c800c84e70d54006427187ca0032137c36b001909ae263800c84c30b3c006425587ce0032129c8310019093e487800c849b2804006424b9156003211fc46b001908b6a3b800c8413555400641f7958e00320f2c9430019076ea77800c83af5ac400641d39bc20032070c0e10019071ea86800c838b4cfc006405580aa00320e0d27b001906be905800c834f14a400641a58a4600320bec5210019059e296800c828b168c0064113893a0032081c5bb001903ee2c2800c81cf160c00640c18b02003205ac5b7001902ae100820505c238ea04dc3bd0801025e8b19009084e45f2046cdcb0ea23602035c0ab15e101663dd87b52bc501362b484e30119011e006934f008e545a017c00d005e16144ed81c3038a01645638681009a168403584172a7e175c3dc80970a361bc40944097801a1ee42eb85a10d021614b5886f1016d01ae006804d00b219fc01781c513b6146c29180970d2a54f405b81292d61013600680590d0200bc02688c703b607642de840f01cd01360178059009a070c0a081c5016e19fc0e2829f042a025c25f82c72cc201ac082827103ce3d343744097838e0942035c4bf058e1be408284e90d2a19543d29066809b) (ReplayFast.packedGroup 6 0x17c407b869501920bda07bc119028e02441408785011e14cc0e0899b0bf607947228109135617c40938d3f04e62eda048c14701ee26ac616814701ee079439f8121021204cc12982b505020d240a2816901222e5a0a2c145023209a41a985f10bf60b6a0b4c8911915051e62b814701ee07dc00e8281069619f406e81691c8a094c0e9825502422a6c9ba825900fe12947f0416981ee00740b4807903ee046406e8281028e05143c2908902f24a2413485330be20fec19d417982f6051c33e80f703ee09941ca828106961e1454d83c7111a207c0aa889104620484276825882d303dc0fb8119003a05a412a8df906a105a607b81f7023205ec0a3867d05020d2c00e81450e7e05a431781cd0f264d3c2fa893f1f0209a44498a9b079620b40cd8b2882d3046400e8350828f0a040bd81ad02d204841188179028e09420bccb0b023207dc0d6816902660a041a5807f02f230520d6c119018e361c5ac81f701ba0a1a0b4c17b05021e141a581ad003a07dc299823f25122a6c12c807f02d106b6140834b02f6031c6d789af028e09120bcc28b0955051e06382851c7e04640b082810f0a03dc10b823f04a6048c0a082310a662244272817881ef3254063c7c905021e140a3827919161d141eb8c570562031c6499611185a2b640a0877d112243e2063c281028e09e464583d718ae2c2c07b867f0cfa0d6c28380c7035909e6585814701ee0a0408c812102fa005ca1e8c930cfa0d6c4fe827918f106b63e482810f0a04643be873b2071051e5cb80f782120a043c28c5701ee04840a3416982fa04648a6900b03f607d419e81678dd24dd419d40f798ae0a040b480f704621e140b341699616315c1d582810696058408c867d1c7e221c09186fb02d208c40be807f067606b4805428795524222142c01d19290a0601a8c9084b32dcc4b88b7884a3315c64a80f7869603dc1ca8c92834f007436541919fb641dc211907c80d701ac0c8834b034d08b6285813e844f00d4630419b833633441458cc283370a441438cf881a336d457e40c98e161c246d640719e5e04cc8dc4033806a057439a817b087e112c229813300e20324019903a819301c48bf403380e245c403891650c1601c436685e70066164c4818901240a48ec363858f26a202a406490ff03d60764884847d01ca00bc11390588093021402440a397ae3e843bc401d806a023c068817d01460d840cd8145003a1b7400081d303ee08d416c419b81a2023c01a807102fa028c1b0814504d207dc06e801d0dba074c33c873f0bf219dc14281330336278c5848b0505aa369c8348b0108aa0d1c132419b81ba292a051c0a30dba095439f8145003a03440478133006a57440bd819b0d2a29c40fb822c833738fcabd81968147195c068808f03ee00d403880dd014607fc23e8809050a05f45388141056a03ac14040a382fa195c03880a30dd2034409981f704a248849cf86a5033509460fb80dd01a2023c0a28133006a09a40e986770bf21cfc116815d04a20964536908e84b30d2c1a28c3684a311541a58aa8845b037483a845504ca00ec1508a731551089e56881d6823f124c83740d182fa023c0a2813303ee00d406e82b501a219e4340867d04d20504120811f044e0d0406e8017045a09946278c9318421d2c09b859b237a39247268c0711ba0962116c36f1e55089e06e835d08aa414a08fc08f03ee00d41ab40d18206034403882ad0146094400081a302fa023c0a28035023e0d548e4883926f64a3c87b411f828a0dec1c386f3045903460fb80dd011e04cc01a8071044e0344997811f04aa074c11686dd21ee4dec5258240823f089c0688bd7026600d49978fa102fa1dfc1a782bd05e503460be82b503ee037432b808f026600d403880e7053a047c2a3817b0d6e028c0a083a304aa189c10f81f505020d5c86d80d120dd0a0601a80710f2e1fec86d42278cae05f401a80710bfa0a041bf829d0d6e028c12a81eb044d0dfe0a282691f422f5c975877f04a90df606e906f08aa09941508aa909da0dbe42283a918190d7e242840486bb158c653408f9356042409981ab02660424093803500aa079404781fd21890d5e19f834195521564829433f867e0d2c6264329a0a6052c82342d98f6e4bea16ac57b0aea2dfa13bc26504ee299a164cc870cce3212151cb05162a199c586406b8fea2c240358b1e84f308445be4277aaa22aa2122cf2b1b75090600b8b17160a0b6458a41bb960a5ae452d419f833e490c2c941a7870203da0d2c77d0c421de41dc8882830304cc00b416798ae324c64883ab06963cac09080a6828f08c45858147192619fc5fd8c91069609120a3c395088e3242092c34b090101d608c917e806b046401a87a702ce06940d38075024a53d43b78438824b059c0d28007245901d603a811902ce00d43d38350812f06047f54075823200d43d38167034e1fbc19d405d86a24ab419d4035823200d40d2816700ea5a740a381ba806b06940b380752d3a1e7409280f5006a156c86d4035828e01d404b81670f3a069c02e84c503e604940d280f52d3a1e843c28035029642cc27c90b880bb01d404b81670c9217c40f987a100ba03040a381a7075a3ed4b03851102c23d04011845f02e612220d5c367002d025e0d2816700ea5a740a381cc80eb01740a3812502ce06940d382a3043e))) (q (ReplayFast.packedGroup 6 0x1a493295170cda121c0bd8007001600d407481c1027e145434a813c80d3130c04b87ef009e130c04b85110626025c18c84c30122039c3da828705a64f2403481690b9e021c9c08009045502460488097098600d408c8f4527920cea048c319021e04440278097116e130c288803502320514156867f0eaa0da4048821122c1051626181190632013c04b88b70a22060c0c78547028a05ea18cc4c30cf20172189c119217505a69e18168814f006c2898286812f130c0539457012e4cac45a804f02f5029e08c8438812f04641a8404f8986013c33e81231c7e17e402ec2870036144c02e404f8232029c03f804f012e006ca30900a819b0d2c066405d823201720e0c2b1038100de2f78036861f046424b411d82322b52030c3b9023900b6030802c850b025c18c41c7806a071a116c03505090406080822c80c7046403140478892011a0dac03503690c2608983f88247058409142ff854e0bfa060c0c119c90c0e08c8642842f00d410b409b8db2026a17ac5ef07e503a607489fc85cf046451f429981ce17020e2c03503890a460478c8e83ef046437441678dde10aa06dc03501b5025e00e9289012d03a6158811903b61c6c27285f90cd6121c074813302cd052e1a284e0815f166c24d404f8296013c053803502aa005c05782991176223c408888b23460a44a89807f03ee027407941f7806a075c0838cf713ce0c9a057c155002e00d4057868103ed0a666028971180d07de6428971190502be0aa811908ca08441259164809f00d40848155002e029c03f811918ca31846318299184e013c60781f7187a0d3c15e80af05ce2fd4340849f18a90b9e741808e83ef1c1c386893523465212027c10902aa005c01a8c610532309c02782e7187a07dc4b142e782aa0ee408e8286853315dc1a48111112a251c0ab414b82aa00d408483a506c60db400b804f05ce31946308c63075e0ec40a58707296a30f460780f51296219c08e8959184d04760e18299069e0af4297811d14f50b9e01a83ab153e1dc45c38cbf069629cc488873f12aa30ea053c109014e0b9c176cb0507562c62173c155021200d429992890481029e01a815502122c5c0538b0485b74f0400d42a1960a2c541508b18848f091c63041558242025e0aa809705b304648b840a7962a25c405342d59dca3752166c6fb0c522bf2164c6fb03b50ad65a580be8543154458b428b85da151a0ccc45125ed05960b2819882d705ac41488cd105622f42be846d08de0fa42a4810f09a61bec2a381270232060a12cc4cb04b10a1e01a8532830305040c0801a850b1df408c91868503050405f4279859a208ca33800715c107ce0a081f3161d09ce33e81db0a124a3a134c11902fa0c0a132c0fb02c22144233425d81f6058408c847b1cce0f7410f82e70839091e65d8ee7190508fe07d843a844b07f484741f38ff602fa0ddc1bb163107c664182c918a9079e3f98b33051a2d6a0aacfe90035007e0428083003d01160be8045078208840bd8e3f0bf2058400d80e70f6a0484289850f06e61984347847508f6073446c81d6808b0464022817d0242006c289812d02aa05841b9867d02460cea0aacafb17da01fc148834b148a05520decc830942216a0cfcc910e2232520bbc61700c206f2016d29f0d8e185c016415180020b9a08fc50f0035018e0479143023e452201fc5e9033d00b69d881370819006e08c802d003600fc0fc81f303ce05449c6806300d245c48b290ff2262445484496d50442089411f903a82a3006c01f81fb02a100fe00d802d067601a4043938d270a00fc0a8937503ea078c5444067811e1c9c844402d805a006c08c8041086a021c44c806702ee07d40fd824703e2139c19e4247803601049a2808683e307c487e90b5222641fc8ba9173048e44aa0f8c1f1211242ec88a918521fe44c4123c32326f907c68c6908b222e440485f91330866185ca1b417782ee006c0f78121067907be01a93ac805b006ca2b81ef09ce05da00dc119003618bc1a8802d201602fc21391651c8a461c0f88419230907c60f880350a6613bc9958247222907c60908414805b006c31783510b8a402c21391651c96599200dd00b22fe006c9a796668037073472291872d3a04849959115246e459401680bf029a599c00d914d0d4a20fc0f882cb2476202c87f40bf823243c2021c0432d2202fa12cc44321e1094613d825084a7023c08c86ed298e1ba442887390efa1ed48bc8f9b092642041318bb101b9094608c8035009e14cc16984d9016a05ec1a881610082097210dc137187a086c14b87fa847f05cc40a42178dda071204bc119012e094410b823100a62c3c45b867f07b640ea04bc097006a14cc322821700a621d4097c1db00a5025e11f8407023200d4299821f09ce0c4c129900504a249040a482070402025c097932884a710941224251842e06b2122c119201508fe15880f5042f0c34047414b8e8a1b0421e814b24d507de2cf808e83832b6498c41ad8cfa014a0cdc3cb233e279a0bccb6316b62d7c5b087070e8a0c3a0b4c11913a5051e1ac82f4828b0ac41ac8ae705620f541bc8917061207cc97589d281ef17a428640c98142032c12a40c781ba420c8bc914923021e3422a409187321cdc4c18bbe811f031c64a8091028e0a043c28119011e07040f280550a66266c72285fb1356) (q (ReplayFast.packedGroup 6 0x14c00e811902120f7c1168127125e26b40c140118012007432b81f705ce017c13a8303000200d433d823302160e7c0ff845d06c1003605a802b00120c0c00380010cae0b9c0fb810300d600d4006843f04d2483c00882050402118c01385fd08ce15a40c985530dde076c7d08ddb04bd0036004808f000e01ac00e80350232003433f80f100a600fe3be803180de002400e803500d61df4003802b22ee014c2cd8009003a00d408c81bd0276023422c87ad0af641f47bf912921ce039427a944c801b00ac0068553006200fc004801d006a02fc5a59176806300ac006800700d60464018403f816a00ac00480070002040c0358133006a03d409783b507be01642fc87390dde51b413f403180de08c458780c51495003605a802b00120c0c003865705ce01ac00e80350efa028c4bf819702f5001e05a802b0012000432b82e703ee040c03581190d0219e40d68007080e0c2401f80310606003403780770e82119a006c0090cae007413a809500be003422580aa806300240358657005607dc0188007035a0464037400d8012195c08c821f001a007a01fc007001200ac03581ad0cae07dc08c803f0c4201be05f84f9230d00fe05a806b035a023c2cd8007080e0024015867d0cf2000432b82e703ee040c099801d006a04641cf8023023a12fc1638569020a11ec01f873f0efa06944bf8a6b04da292c0dd40078056002432b82d900d610fc0d68681012209a49078007040208147ef834f00d6002432b802b03ee01bc21f8119017e59bc3fd40918056002432b81f70c460b9c0d3404f8012195c10282e906b2496201fc00905fe19f432b8133006a046423d846108ee087c041801f2a7a1a541ef823f02f500c6004801d006a00b2015c0090062112c12280bf02320534015914c805b220ca63402b816a013c05f8149006a01ac004801d0122214415880f5026204d401f803108964e0415382ad020604cc32b81dd03d20d3c18d8317013600ac3c78fbb0059026e05a8103001204cc84c8987005b012c0268565080900ae0a4800902661b340c2802b01aa17a45978903120248ec3f3802d033a027c84e93f1204d024605f80090062112c218806b056203d432b86cd086e09640a6804f09f245540ee81e90daa4414016890101a9013e05f814d029200fc0048031089610c415382b1026642d48a2804b069e04a49f8967f2626024a01fc0090062112c218806b056203d432b801d006a1df405f843704b205345a582b1001200d4366917722aa182c0f48361220a0b2c015803e80630ac40bd82a70062013c06e8009056201ac07a867d0182118436e809103ae045c00f809380d603d4004801d006a046407182a081230a9c06e82ad056200d408c80630122038c0ae4091811e0024099811901c6002400e80350125018e158800903ea10fc0198062809f00c423d80b5006201ac1589381054e040c00481330cae007433682350cf219f402785d10f724a3c23385692a7a1bdc07781730166026c1c6801f074a0efc12e80910661013e158817b016a00c409580350cf20024099867d0e6619b403582b127020a9c0818657003a05cc04d8809009e10fcab2842f0822080c05c80e901230cdc04840e9874a28b42aa409b816a0e0c2054091811e01ac15880f5054e0ab40048133003a00d4048809395fa05e457f85cb1631024615380dd05620024099803509da0892027c2a701ba00d401880090cfa04ac36e806b056203d41418657003a046410f81df03ea18b4031873f02ba09dc1944031816a01ac15880f5054e0ab408180090266007401a811900620314adf8173009e077c0fa81eb003e024c04d81a101220cc4538837d01d9029e05a838513d5026e05a838305e1013e01882ad018a05cc03582b101ea002432b86cd017e1e3c1bb813703ba07a4027860d262a211c48585930bce17a487d404fa13a05247f94031823202fc053814d2016002408c843f22e2029c04d81192076002421f81eb03be0cdc03582b101ea04cc32b801d006a0464366804f1c7e1b74019860f05961b1431690ff04a600c401f40a7817e026c03582b101ea046405381f52299029e1588283001204cc32b8119043e101c08f896b1c7e005c08386fb014e0f2c074411f8012195c08c821f026e04cc00e86cd009e40d481e813d0bce164c15386050c1a0a7408f812703ba40640a48fd2827b0a9c481890124761b1c98a811f03ba07a47e99023029203dca0a9018823f3f548128149241a072c80d829d024d03a6004801d006a31846328c550b3a1d142ba87b3133e46fa053c4af0012007401a88891116235446584d30a7215d427d8c830e8a321a04dc009013601ac15880f5055a0a0c099801d006a046400b81f12076029c0548b0505da25c458b40a7801200746048de717e9026e15882ad006a301404bc24716290246004801d006a028a035c17d001101a6182822c80cf046452540098012055400b404f85620ab401a806b1359002608c8069009e024400481f90399002603486d90012191402780970206026c23080910232006c8b881cd00ca0364033409b816a0542004c0090206025c03486450c9e0e7c000811e810f046424f8b088013023c048804f00d2046404d9567164a20e40048011010e0fd40c88a250926095c584409789860a1a048c4c3014d013e00d804f0986) (ReplayFast.packedGroup 6 0x4cc1e08b1905461a2458b402b800e2c4c1498391162a1c4458c4011825a19ba005c01b025a002a004c00900222c1200ec007016a1edc09984db08020e6c18682d31f0a11cc8b44011816a0044944810924ea079402a87b7076600d41a98db5003a04cc3e382bd07be351c3a98565258e010c0d7401d83ca1cfc00e4011806a2c540088b0f005604cc084801715d650f458b8689059a076a015cb1900222c3c3a283b306a6007600380350232006c1b593c106a202848c34011963205f408c80071626136c003803522fe032c1a989690826460a004c009160a2c64008801382fa07ca008c1f303ca145400d400d806a2c52004cb05006a2c5401a87c900d20424090800d0d12002457e400d80222bbc0068b4e80232c2c00b831d162d003e0be801a801b50f45a9400b861a28e42824009800e00d45898aeb162a2c2c581874d0b3e0ebc1a18747162e0b24a9a4007816a002c00783df001a002415383030cae0b9c003801d006a05ec0be81d7028220e41328954801f00240038011001e05ec00581c300120a9c32b83531b6a11f2007c00d0016002415380070266195c01a800f005e05f434a8141133a06fc0e18fdf01fe080498181d700ca205c17f8170801b002c1538007001204cc07c800d0092070c256400d800e0024006834f002305f40a0400d801204cc003934700160a9c32b817d27ea588c02782068017002c006800f823200240be80070266195c33f867d110e05c4008400d800e0464004817d133a05040998657001a003c9fa80f925ee04a44018451057a0d3c138964905e5003e005800f03ad00460cc81d6801f00340038119001205f44ce81330cae05c415681f71046114408080b50232002c7d68174801b002400e800d14ce0024003811902fa256c844400d816a001c0058119001203ec04786810212058432b800d001e004423d807108a2040403b40118012195c0fb80070232002c0be895b01c601945068063003208fa007caff15fa172c582400d816a001c0058119001203ec0be895b021203d40b08133003a00d403988831f5a4b04a6385692b1e1b2c7a2800d08f2112c07182a3162d003608c8007001600240be895b0d0204246d391310266195c01a8451043e04fc97b81f503d641e424581fd0185002e003800902fa05ec15896350281001e005817b00d60024015800d0016003c08c80070026596c00c801d006a0d4c03480d91495003e005801102f625fc008800b00560024003800d060604cc007817b291a596c02c801680230034004865700560b9c00581f700d6007401a81192cfe04740f68621002219fc02f806680230034004865700560b9c0fb801d023a1884b3f81ed0232004c03593f3011e00c4029400f853a063409384bf27a9002e05a802b000e0024006800b00260064000865705ce040c00787b50cfe56fc0eb823f08c60132007c00f00d608c400680130032002432b802b05ce07dc00e80350232023c06c93f303da00fa007c1090122046403580090056001c006800f2b7e08f432b81f70266002c411801121fe10fc110810926f608c400e8035069e03c434a811d0c4201bc8ad9175216a13340ad40118026002432b8119043e5b34909400f821200ac003800902660034005882300d6195c007830f0125003e0068013003208fc19b806b0462001c004813300f20424004801d006a075c0838157002e07f40f8881d0aea5092006c0090cae00ac0fb813305ce001c006800f0066004401d803d069e002400e80350cbe1b2cabd8e3e807b002400e81ec8077003406e403382f600440159634801f00446da817b002200240158657001e02dc11e816e801f00ac33d80110012195c17381f700d604cc00e803503ae00cc00780490ba6188412481a30c8d00ce0eb867f002236d4006800902660724019834f03c62b44049403383ae00446da867f001a00ac0048133006a046401e869515a200cc075803a807b002432b8ebf007a068c12d4033801200d408c803309620572007c0090cae0cc41a7804903ae202400780b68093002432b804902510046008867f011a02460358053001200d40998091017e04dc1ae8559189e005c19f8a728123002400e806b00a600d415a408d80d619fc02980070012007401a8109045a01a40de808d2c1216b2008c00d000e00ac004865703ee007432f800d000e002432b802b03ee04cc08c867704f20044906939f043d0046004800d003a004402f83be80cf019c18287972295019e0158007018a019a02fc007001201ac099801d006a0424116806906b606f42d68acf02d6005a008c0b5001200ac33b87b5001a000432b81f7020601ac099801d006a0464008805f021201a41ad81db144a0f5400f853d06b20264a61405f816a1ed400080090cae05ec71f805f08fa07fc102871d05ca007c260816480bf38fc3da803506c20b8c547838d280625aa008c007001204cc32b802b03ee00343da800105ce040c0358f1f14ee029c1c6400d816a00ac00480010cae0b9c0fb8103003a0c0c006827500be0044139818c80230024099806b020600ac0008007001a2c94053801d0cae07dc173805f04ea00d4008833501e2028a008c0b500d60024099810300560004003800d164a029c08c80111f42130403bcfad0ad10166004802b0cae07dc00392eb0bf600d4099932f00d6)))) (q (q (ReplayFast.packedGroup 6 0x23ec12180f70e06150202bc16101f61eec22f80568003038c00040b5816a0d7a069c2eb0001001e003821a81a30aa400040c9800e0322067c6fd000103360038444819737ac000407f80fe0002050c007014103163e080008187001c37040c1800e086205ec0070362000205dc007146902e60038588816f001c3ea40b3800e2db2057c0070ed502b6b378000815759b400040a9abf20002053c00713e502964b280008147289c000409f800e2a0c000409b9362000204cc8c50001025650480008127001ca384091800e4bc2047c8e50001023605a8196811708340004089ac120002043c0072b510206773800080f73b740004077800e071a03ac0b5251d01ce067800080e302a4000406f81e60002036c0070d1901ae003869080d301ec0004067800e32da031c0071971017e0038c4a80b7001c62f4059800e30d202bc0b50ad1014e0038c02809f001c5cf404d800e0aca024c295000100fe14b800080770a3c0004031800e037a015c007190100a601a80071969002e003800b006a32d2005c00b0212089a012c0070002319460786a101ba2aa4a104011849600aa006c141011202fa005c17b000200d46488ba10016301476e839d052a029465d8055197a1a7c036400b800200d4648800b00aa1a241308cbd1906231460f400b800200d465d82dd001a002c06e845502324222006c007006a003401a8cbd197632445d0960b12ae58146268469186e043416b400d81ba037c069400b8176001ca46821903ca1edc3f48671131a4bec37a959f001e0712001c1610005002661b8025197500060008b050012042400587c900b62bac006800916122c2c1f680d0801b00d458a81db0df6002c58183af0e8e0d0c585859f2a69002e58c80b5000e002c00692750d2e042402a83b700122c245898b7915ea0e84a6f9261129e0a0c8cb83d52c260d6459f400b801a0044014800d016a49d434b81e50e7e042402a800916120484587859b162e11c4a9d894511862354099800a805300340848055006a1f1c006801182120024584801115fa0fb45754011801a0edc00882ab07a900461ac800d960a00060068009161200a4000803f005200ea001c8a1005d000600380490052000c0048b1307822c24141829315fa000401887bd0f6a00445a781e7170222841d58b41005e203c57b4031800e2c4c1498afd009200a41a583c10062013402782ed1e5501360048b09005200c46ea895111260e540248003069613245aa404980062c0c0038b13009a01241498afd051a2bfc00480f0809f001c0048b1301e2079a026c02900061ef4008824f169d01260148009161200fe16a8030807b136c03a4029800e2c4c0908b0f0266136c01480030f0a0f0401f803d05260a3457e804901920942024c00700122d5459c821503860ee4b3981431c4e032c169403f850600f60038b1302660d2c1e5888f123e176a014c34b0601000e1e0800301ea0484014803b8f7a004400b403180222dfa014c0091612288c58b40038052001c1d38b1300060a3401880110e96002409b88e906962c244ba832506ca062c15d81b713c2222444682130fe224843c986330f1500a60038b1300060a34014403180120d2c2ca8b088007002409b874b074e0d2c584800311d216540038011000604dc3a583a706962c4c01883c51112223443788d50fe225d419281d112421e4c15d8e5b0c661e02018c003074e0d944ba802990e622348c94003800e002409b874b074e0d2c5898b09052600c41b2838f072a0e4c4ba801110e221dc43788b911ba208449981d102a60fac17e87930052015c04087fd240a201c40c8243022a11b400180ac8063001c3a58009074e0d2c5898b09006215142a4854d0a9e116c49e88d711be23548d1887912663754279897512421e4c10582bb0c6600440c4878a8063001c589874b074e0d2c01886cf105900c609b874b0dc6001c58981370e960e9c1a5803112ea21c443b886f11ba24cc0e882fd041605dc057859b125a13fc0af808b0a961f8a018c007030e002409b874b06962c4c584837505760adc01881d111ae23548d18881126637544908793041618cc3f289250e26004626180108063001c15b82bb06ea061c00481370e960d2c5898b090c2e396c41f89270062136c319817711f6166c442894d11b624ec6ea91bd0e262482018c9b70da1004605a800700224e6c1a58b13162e09ac71f83bb077a1bec58182e114aa464c39f888f0fb2247c9044011a7362c5c58c83c1002203d4004888702fa00c2008c007162612bc6f3817f02da159c1708b0300222c02018c009010d00ae108811922c90076003830a80274a7400d400996160024015800d002609341de803b15fa00740038b13162e049400b4013800e2c4c004803b15fa0a4c006802b00620d2c13582cf0776004a01dc02b0d12002400687b7006a0f0401883bd16162c5c00e8017048250f44888aeb00762c0200ec007001a00ac01a801d162500ee0b088a0803b048400e8b0e8063001c589803109b6001c5898b0b162e2bfc35182ae806304cc57f83a9019a2c5a015c035162a001c0158b1309b600241e0803101ea04841768b0b002e2c641a5891306220a6c5758afd05c200ce01780bd023500c6003802b00120f04176803516262c5426d8b19069628ea015c035001205f4587802b15fa) (q (ReplayFast.packedGroup 6 0x1c1ca42894b119a15dc8df8048800b002400380170006265c18a800518c62e446138c550222135c2ee800b80920842002c009000a15d4006800b00ce30e401f811100c20042005c0090696244443f800b00b100365c689111745001e00b8003132e001c0068b8d174624445c8400d8012000c003831508ca005c0068005800a019c4888058800b00241a5803f019e0044445888d1096219446591a3103e1fc443f8795140e30e4319811107c2282c1c782df02ae0ae4af3803900d2225c44f80050fda022c0ce400d8012000c003801718c6309c02d85770bba0d24251823102fa136a003c009002e000c4cb8033000e2e8c5c8804f001621fa003c009000e3e04083822f002e000c08c800f01ea00bc006814103660b4405f402f805e00ce01a8009000e005c0018997066e0d2c00f8c6317221bfc15e822f0066041ca6e8f450232003c07a8167087a1a1c02b828518c9001e00480170006265c0038b8917462e44092804e804b02f4044401f80120d2c53c40138226004a00ec00900ce016c422805e800f000c1178119001e007405f8007003e00940558173069e0dda012c66f0099007e00e822f0232003c143844b004a05cc08b82c108c2007a003c00901ea04dc00b8003001a313c003834b033500961a78035057a0bc46a381d90661007601a822f0232003c0a082bd003a4fd4012834f1a8e349c4aa81d31106369c05d9134803b08bc08c800f028200740b98025287e02b2012c035057a01341a786a8803b06fc000400f82fa003c289929d039a011c1a84011801201fc1a5803d048a07ec014400ba33e033a001c017003a05ec008800b132e38fc37d8025000600ec54f804518a2017c01f951518850116004834b1c7e1bec022800900c61d1ca9a859f05210116004834b1c7e1bec01f8a55010e1d1c3a58231053e0114604403b801231546328575187a0d0c3a383af01621c34a9a8107126a15143b640039c7e1c742fc81610f6a2ec400180cd0c11009600e800b004a31546078c650132315a012c009002205ec00e800b0696027c012802f869e00a2012ce3f02c21ed41df8025009a02cc8938663252900964b08028803b00240bd8011001638fc127824d0df600941a5809f14aa1cfc12a80b7010e007401440258012016c61e8c0f068600ec0148087009a007611d828b12d500460bd8009002e002c00e834b005e009400883ab02da179403982308023002400b870b0222321c0318575002200fc030c38911a659ec024c17d046100be01a8059185a033c44491a11e0e30ec1278361005304648a64025801200d400e801702221c2c1a5800b110e38fc135824f049a55eca2e83a506c2027c046814b0bca04648938255032a01e409182670405007601a800b004a38fcabd945d01262844046801c804b002400b8c270e1604441a4800b18ca309c02d8c5518ae009434f802f17ea01c402480cb2a36246a005c08f012200a4344824d04d6016c5fa8049100203f40054029801201843448bf500b6319462b869f0196246448e91a1103e23cc014823080c3002402d8e3f06920d0c6138c3d049e00946328c5712aa018434f82992305024604789971721023e0478689049a013405e8086811f00d4004834b0d12265c05e83cb111e223448f881f0fe200a407a8de7174a018c6048e3f04160e4408c86fb033e032c52a8795124202ec05c86990e8618cc62881c311fe4452044c04917e9021e08c913080fb006c9e0824480e705f403f4061806a1ed409c84830dde25ac3c484df02ce0184abd403d807a0022014c17d0052003a01bc6712b4100a609680d280170934344804d0232418a004c00b078205ec01b80350052002c0048c9100e632f4344824d180a115403e8c1e80e718fc3448c04801300d40058009005200fc65d8cbd072a0362004c00b0782002407a9289006a01cc602800b19760f0400480f5189a0cfc530888b2346021c4f38016810f00a401a803700163b8c017851d08aa01fc0624073805200d465d800b0782002407a803f010e0cfc2408072810f1dd434b88550aee01ce0908016801313bc01b8035023201cc7c0808702c200d40058133018200248368094810f13bc0f7827b01920cea039c029001600fc01a803709de32ec6488395180a026c60f809b08ca0464104913104de1a5c35f80912b56021c05387f9234a1dfc8b2911521fe01cc2bb82fb05ea335c0dc4037811e00d40058029007e0f046418c4d01120e9c5d080a5006e32ec602833f2326222c432809706c230dc8938e3f0df60ce411d8940812f002c014803f011e00d46268c8301122e848c9888f123e22248d083a7014a32ec01b8c05012e218465e4097806a002c014803f1c7e1cbc33986d30d2e173404ac35d0501023e01a800b005200fc1e080a3057a320c0448ba1011e32ec04b832b180a217410e8b86811f00d464180891742028c0b0800b0f6a093c5c38cbd006e30144508c1f01323242044c0350052002c04a8089011d028e0518035001600a401f8c83186e0e3c06a8cbb01c232f406cd19d1921035601a800b005200fc195808910ba00bc5d040a3806a002c6418c05010200dc047ccbb074a09ac5c340378052002c01f83912d5e01c4445888f109622e4408891f0452028c236806f0196023c0c28375041e179c213860727ca240c01b92052476) (ReplayFast.packedGroup 5 0x3caf78021002601ac02a80cd003a4e544bb401380320bbcaf780210086000c00792f707be004400f80128043000c1ef8007134236d4155898a803f015438e8789003a072c52f4013806a044caf7800700063d1400984b5040e3f7496380db07a2175c23f40198006003c00881db044604cc021806b0026044caf781db000e030c25a804b03524d0c1fb84b9004e02d2009c5f1089206bc22f806c802300d4001828709ce004405080c912ee0072008c003050e130c16983070301003e0be807f000e0912005c3590005001e003817d0012003c0038083010a035c001800b03b600440098315218a000c00580070106021406b80110026042400781aa802700d44b781cf06b209f41bc8355003900460018109001e002c9fa8013024e516400882bf003a0bcc1db81e08027003c0a3800280230af41448a5e8017001c0be80070266000c00582170766004400c8a5f069a004a00cc0030016004410b83b3141a267403293f5064200640b180150bfe1ec40f596b4802300d4abd80248017000c0f2800b003a0ecc0088a0d05860d4c196801383be0f52008c035001e000c0f2800b003a0ecc010945d2af617e401182c5065d003e0998006801705f4003c0350006004415581f503be07e400783b3003e001c92a83312cea4f04090800b00261a54abd878900ed004e00481db062a144c08c82f6800f003c00881eb00060aac068801302421ddc2888015004a076c0038c3917e201ec5c64025806a1a54a2e8050802700d400f800300220a940fc802d10a20ccc169871f264e00d400f800300220a9405d804103ea07e400980c6803f003c94482da80170024001801101a204842888017054a07e40f581f5063e076c17c80bb0062002c18a84db231100761168009006a24bc4c44011800658d4007d4610035003661c943d1719002e004804f287a019a003c0350012144400b800305960d24088870b0d2a429c0fd8353217a136c02783f100bd000e0018005826601fc090807c800700244cb8003002e001c002800b001a013c033802b003a05844b88081057a0eac0578053131a018a006c009069600fc06780111112222c446886f23461fc443f8ba3010e00340838029069e07a4627880d06e20122006c0090696033c446881f0022054c014834f189e04dc024400b8012001c00b8003132e318c5c88c550e0e15dca42894b119a00348df800b09a90036004800d003e016c0018c63002e1c1ca42894d102200144cb8b91020e053c0eb86ff013a0094037400d8012016c0018c63000e315400b8707290a253445e8997172215dc2f084db001a041c0eb809d0af2315a006c00918c6))) (q (ReplayFast.packedGroup 3 0x1c38e8239001e00644de80132bf6566a00cc007091e004e08c80a8801f00d41d98263006e521a006c003001604240038337001e004c004940b04720ddc08c813f02b20a94b3f80008013002401a8349002e000c0058109171a003408782ab054a039c0ed8eab00ee17e439c80751ed22d9a009c0090692005c001800b0212001c0098b8d021e01cc7f24013866e002c0018a65281618040be81b500b900466a381d50d25003e19b940f000500360048349002e000c084800c8017002c00781270266002c00780110a06006a008c00b001e0484093400f8212000a005c0030212002c0078011026600d400c82ef0006) (q (ReplayFast.packedGroup 2 0xd3400a90570022001c08c8000802308dcb0b4009801e005c0058009002242a400783d30005003eb1a8002801b000c0078ad9001a000c1a98012801f0034001800f07a6004e00b8011001604648524011800604241b3400f806a0034001800b069a005415e80110006002c53280150c020d342ff82bd0212) (ReplayFast.packedGroup 1 0x8c800b000e599c0008007028205f40014001800a0002001c07f2015000600183b300160424006800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39698 : (runProg 6 (evenMask 217) (s39698,get4 s39698 0) p39698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h40 h64 h72 h76 h79 h80 h84 h94 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s39698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z6848 u40 40),(R u1 Z4 1)⟩,⟨(R u84 Z1038 84),(R (R Z4242 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1761,(R (R Z5217 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R Z6000 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3595,(R Z7146 u40 40),(R Z164 u20 20)⟩,⟨Z1200,Z4506,Z1200,Z1200⟩,⟨Z1963,(R (R Z5281 u15 15) u79 79),Z1963,Z1963⟩,⟨(R u118 Z2776 118),Z6172,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R (R Z7556 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1368,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1368,Z1368⟩,⟨(R Z2213 u44 44),Z5542,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2953,Z6416,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4042 u72 72),(R Z7812 u40 40),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1493 93),(R Z4888 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5705,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3050,(R Z6570 u40 40),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z6924 u40 40),(R u65 Z32 65)⟩,⟨Z1095,Z4332,Z1095,Z1095⟩,⟨Z1821,(R (R Z5233 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6054,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3642,(R Z7230 u40 40),Z256⟩,⟨Z1229,Z4564,Z1229,Z1229⟩,⟨Z2070,(R (R Z5297 u15 15) u79 79),Z2070,Z2070⟩,⟨Z2796,Z6212,Z2796,Z2796⟩⟩,⟨⟨Z504,Z3830,Z7639,Z504⟩,⟨Z1396,(R Z4803 u72 72),Z1396,Z1396⟩,⟨(R u108 Z2273 108),Z5585,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2983,Z6456,Z2983,Z2983⟩⟩,⟨⟨Z908,Z4155,Z908,Z908⟩,⟨(R u29 Z1510 29),(R (R Z5070 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R Z5790 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u108 Z3092 108),(R Z6618 u40 40),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R Z7045 u40 40),(R u65 Z65 65)⟩,⟨Z1148,(R Z4392 u103 103),Z1148,Z1148⟩,⟨Z1854,(R (R Z5249 u15 15) u79 79),Z1854,Z1854⟩,⟨Z2659,Z6096,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u72 72),Z3679,(R (R Z7289 u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),(R Z4643 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5421,Z2133,Z2133⟩,⟨(R Z2834 u103 103),Z6260,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3866,(R (R Z7696 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1420,(R Z4831 u72 72),Z1420,Z1420⟩,⟨(R u45 Z2301 45),(R Z5627 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3000,Z6498,Z3000,Z3000⟩⟩,⟨⟨Z962,(R (R Z4200 u15 15) u79 79),Z962,Z962⟩,⟨Z1606,Z5125,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z5857,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3180 u54 54) u64 64),Z6696,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,Z7109,(R u1 Z104 1)⟩,⟨Z1175,Z4448,Z1175,Z1175⟩,⟨(R u109 Z1906 109),(R (R Z5265 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6132,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3733,(R Z7354 u40 40),(R (R Z352 u79 79) u103 103)⟩,⟨Z1335,Z4715,Z1335,Z1335⟩,⟨(R u108 Z2174 108),Z5499,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2876,Z6362,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3978 u72 72),(R Z7745 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u76 76),(R Z4857 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2323 109),Z5669,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z6534,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5176,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z5939,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,(R (R Z6747 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R Z6861 u40 40),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z4246 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1770,(R (R Z5221 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6024,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R (R (R Z7151 u40 40) u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1205,Z4516,Z1205,Z1205⟩,⟨Z1972,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1972,Z1972⟩,⟨(R u118 Z2780 118),Z6184,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u12 Z460 12),Z3799,(R Z7570 u40 40),(R u12 Z460 12)⟩,⟨Z1375,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1375,Z1375⟩,⟨(R u108 Z2218 108),Z5556,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2959,Z6428,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4123 u15 15) u79 79),Z7837,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,Z6586,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,Z6971,(R u1 Z37 1)⟩,⟨(R Z1118 u54 54),Z4354,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5237 u15 15) u79 79),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2616 113),Z6064,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3651,(R (R Z7247 u64 64) u128 128),Z263⟩,⟨Z1236,Z4578,Z1236,Z1236⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5301 u15 15) u79 79),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2803,Z6228,Z2803,Z2803⟩⟩,⟨⟨(R Z509 u76 76),Z3847,(R Z7652 u40 40),(R Z509 u76 76)⟩,⟨Z1406,(R Z4811 u72 72),Z1406,Z1406⟩,⟨(R u108 Z2280 108),Z5595,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2987,(R Z6464 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z923 84),Z4163,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),Z5091,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z5804,Z2435,Z2435⟩,⟨(R Z3100 u128 128),(R (R (R Z6625 u40 40) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z7055,(R u65 Z69 65)⟩,⟨Z1155,Z4406,Z1155,Z1155⟩,⟨(R u108 Z1858 108),(R (R Z5253 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2663 84),Z6105,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3707,Z7320,(R Z299 u72 72)⟩,⟨Z1304,Z4651,Z1304,Z1304⟩,⟨Z2153,Z5434,Z2153,Z2153⟩,⟨(R Z2838 u103 103),Z6272,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z567 12),Z3875,(R Z7708 u40 40),(R u12 Z567 12)⟩,⟨(R u12 Z1429 12),(R Z4838 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2306 45),Z5640,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3007,Z6510,Z3007,Z3007⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4206 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5137,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z5870,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,Z6704,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,Z7115,(R u65 Z118 65)⟩,⟨Z1184,Z4466,Z1184,Z1184⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R (R Z5269 u15 15) u79 79) u103 103),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u113 Z2726 113),(R Z6140 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z365,Z3756,(R (R Z7369 u64 64) u128 128),Z365⟩,⟨Z1347,Z4732,Z1347,Z1347⟩,⟨(R u108 Z2178 108),Z5516,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2891 u128 128),Z6386,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z7770 u40 40),(R Z692 u16 16)⟩,⟨(R u29 Z1471 29),(R Z4864 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z5679,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,Z6546,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4227 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z5964,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z6883 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R (R Z4251 u15 15) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1801,(R (R Z5225 u15 15) u79 79),Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z6032,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R Z7180 u40 40),(R u65 Z226 65)⟩,⟨Z1215,Z4527,Z1215,Z1215⟩,⟨Z1995,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1995,Z1995⟩,⟨(R u118 Z2784 118),Z6192,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u12 Z475 12),Z3806,Z7599,(R u12 Z475 12)⟩,⟨Z1384,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z5570,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2970,Z6444,Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4132,(R (R Z7852 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z5750,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3076 u44 44),Z6594,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z6991 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u118 Z1125 118),Z4368,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u108 Z1846 108),(R (R Z5241 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2633,(R Z6072 u40 40),Z2633,Z2633⟩⟩,⟨⟨Z281,Z3656,Z7255,Z281⟩,⟨(R u84 Z1245 84),Z4584,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2089 45),(R (R Z5305 u15 15) u79 79),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2807,Z6241,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z516 12),Z3857,(R (R (R Z7666 u40 40) u64 64) u128 128),(R u12 Z516 12)⟩,⟨Z1410,(R (R Z4818 u72 72) u103 103),Z1410,Z1410⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5608,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2991,Z6480,Z2991,Z2991⟩⟩,⟨⟨Z934,Z4179,Z934,Z934⟩,⟨(R u29 Z1568 29),Z5101,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5824 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6660,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3534,Z7065,(R u1 Z89 1)⟩,⟨Z1160,Z4418,Z1160,Z1160⟩,⟨(R u108 Z1862 108),(R (R Z5257 u15 15) u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2669 84),Z6114,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z310,Z3713,Z7332,Z310⟩,⟨Z1321,Z4666,Z1321,Z1321⟩,⟨(R Z2158 u44 44),(R Z5456 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R (R Z2861 u40 40) u54 54) u64 64),Z6288,(R (R (R Z2861 u40 40) u54 54) u64 64),(R (R (R Z2861 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3879,(R (R Z7729 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1443,(R Z4846 u72 72),Z1443,Z1443⟩,⟨(R u45 Z2312 45),Z5645,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨Z980,(R (R Z4211 u15 15) u79 79),Z980,Z980⟩,⟨(R u80 Z1640 80),Z5158,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2512 113),Z5883,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,Z7125,(R u65 Z128 65)⟩,⟨Z1192,Z4478,Z1192,Z1192⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5273 u15 15) u79 79),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u118 Z2768 118),Z6156,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3761,(R (R (R Z7376 u40 40) u64 64) u128 128),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1354 u94 94),(R Z4757 u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2203,Z5526,Z2203,Z2203⟩,⟨(R u113 Z2928 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,(R Z4002 u72 72),(R (R (R Z7775 u40 40) u64 64) u128 128),Z696⟩,⟨(R u29 Z1475 29),(R Z4875 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z5695,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z6560,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4233 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1736,(R (R Z5209 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5989,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3333,Z6809,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,Z6904,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4322,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R (R Z5229 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6040,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R (R Z7214 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1223 u20 20),Z4550,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2000 u40 40),(R (R Z5293 u15 15) u79 79),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2790,Z6200,Z2790,Z2790⟩⟩,⟨⟨Z492,Z3826,(R (R Z7629 u64 64) u128 128),Z492⟩,⟨Z1391,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1391,Z1391⟩,⟨Z2241,Z5578,Z2241,Z2241⟩,⟨Z2976,Z6449,Z2976,Z2976⟩⟩,⟨⟨Z901,Z4146,Z901,Z901⟩,⟨(R u29 Z1506 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),(R Z5761 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3081 108),(R (R Z6600 u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7014 u40 40),(R u1 Z45 1)⟩,⟨(R u118 Z1134 118),Z4378,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1850,(R (R Z5245 u15 15) u79 79),Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z6088,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,Z3672,(R Z7270 u40 40),Z291⟩,⟨(R u29 Z1260 29),Z4595,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R (R Z5309 u15 15) u79 79),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,Z6252,Z2820,Z2820⟩⟩,⟨⟨Z554,Z3861,(R (R Z7687 u64 64) u128 128),Z554⟩,⟨Z1414,(R Z4825 u72 72),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z5618,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2996,(R (R Z6490 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4195 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),(R Z5836 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6670 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R Z7099 u40 40),(R u1 Z100 1)⟩,⟨Z1169,Z4432,Z1169,Z1169⟩,⟨(R u45 Z1873 45),(R (R Z5261 u15 15) u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2674 84),Z6124,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3719,(R (R Z7342 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1328,Z4684,Z1328,Z1328⟩,⟨(R u108 Z2164 108),(R Z5473 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u118 Z2867 118),Z6350,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z618,Z3883,Z7735,Z618⟩,⟨(R u84 Z1450 84),(R (R Z4851 u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),Z5660,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,(R (R Z6529 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4216 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5164,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5902,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3258 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7134,Z141⟩,⟨Z1196,Z4498,Z1196,Z1196⟩,⟨Z1957,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1957,Z1957⟩,⟨(R u118 Z2772 118),(R (R Z6166 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R (R Z7397 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R Z1359 u94 94),(R Z4765 u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2209,(R Z5534 u103 103),Z2209,Z2209⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z819 80),(R Z4030 u72 72),(R Z7804 u40 40),(R u80 Z819 80)⟩,⟨(R u93 Z1489 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5700,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3046,(R (R Z6566 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4237 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1751,(R (R Z5213 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5994,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3341,(R Z6831 u40 40),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R (R Z6855 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u84 Z1039 84),(R (R Z4243 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1762,(R (R Z5218 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6006,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3596,(R Z7148 u40 40),(R u84 Z177 84)⟩,⟨Z1201,Z4510,Z1201,Z1201⟩,⟨(R u118 Z1966 118),(R (R Z5282 u15 15) u79 79),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2777 118),Z6178,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,(R (R Z7565 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1369,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z5547,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2956,(R Z6418 u40 40),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4043 u72 72),(R (R (R Z7814 u40 40) u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R Z4901 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5707,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,(R Z6572 u40 40),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,Z6946,(R u65 Z34 65)⟩,⟨Z1096,Z4334,Z1096,Z1096⟩,⟨Z1822,(R (R Z5234 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6058,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z259,Z3644,(R (R Z7237 u64 64) u128 128),Z259⟩,⟨Z1231,Z4568,Z1231,Z1231⟩,⟨Z2073,(R (R Z5298 u15 15) u79 79),Z2073,Z2073⟩,⟨Z2797,Z6218,Z2797,Z2797⟩⟩,⟨⟨(R Z506 u76 76),Z3832,Z7640,(R Z506 u76 76)⟩,⟨Z1400,(R (R Z4805 u72 72) u103 103),Z1400,Z1400⟩,⟨(R u108 Z2274 108),Z5587,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2984,Z6458,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z920 84),Z4156,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1526,(R (R Z5071 u15 15) u79 79),Z1526,Z1526⟩,⟨(R u109 Z2411 109),Z5796,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3093,(R Z6620 u40 40),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7050,(R u65 Z66 65)⟩,⟨Z1149,Z4394,Z1149,Z1149⟩,⟨(R u108 Z1855 108),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2660,(R (R Z6100 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z296 u72 72),Z3680,Z7290,(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4644 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5423 u103 103),Z2136,Z2136⟩,⟨Z2835,(R Z6262 u40 40),Z2835,Z2835⟩⟩,⟨⟨(R Z562 u76 76),Z3868,(R Z7697 u40 40),(R Z562 u76 76)⟩,⟨(R u12 Z1423 12),(R Z4835 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2302 45),Z5633,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3002,Z6500,Z3002,Z3002⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4202 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1627 u16 16),Z5132,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z5859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),(R (R Z6698 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R Z7110 u40 40),(R u65 Z115 65)⟩,⟨Z1177,Z4458,Z1177,Z1177⟩,⟨(R Z1920 u103 103),(R (R Z5266 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6134,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z354,Z3735,Z7356,Z354⟩,⟨Z1337,Z4722,Z1337,Z1337⟩,⟨(R u108 Z2175 108),Z5505,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u118 Z2878 118),Z6366,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3979 u72 72),(R Z7746 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z4858 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,Z6536,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z5942,Z2522,Z2522⟩,⟨Z3317,(R Z6756 u40 40),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R (R (R Z6862 u40 40) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z4247 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,(R (R Z5222 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u49 Z2578 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R (R Z7162 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1209,Z4518,Z1209,Z1209⟩,⟨Z1989,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1989,Z1989⟩,⟨(R u118 Z2781 118),Z6186,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u12 Z462 12),Z3800,(R (R Z7577 u64 64) u128 128),(R u12 Z462 12)⟩,⟨Z1380,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2219 108),(R Z5560 u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2962,Z6434,Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4124 u15 15) u79 79),(R (R Z7839 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z5736,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3061,Z6588,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R Z6974 u40 40),(R u1 Z38 1)⟩,⟨(R Z1119 u54 54),Z4360,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1842 u44 44),(R (R Z5238 u15 15) u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2617 113),Z6066,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3652,Z7248,Z267⟩,⟨(R u84 Z1238 84),Z4579,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5302 u15 15) u79 79),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2804,(R (R Z6230 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z511 u76 76),Z3849,(R (R Z7659 u64 64) u128 128),(R Z511 u76 76)⟩,⟨Z1407,(R Z4812 u72 72),Z1407,Z1407⟩,⟨(R u108 Z2282 108),Z5601,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2988,Z6470,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z924 84),Z4164,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1557 29),(R Z5094 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5806,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3105,(R (R (R Z6626 u40 40) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7056,(R u65 Z70 65)⟩,⟨Z1156,Z4408,Z1156,Z1156⟩,⟨(R u108 Z1859 108),(R (R Z5254 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2664 84),Z6106,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z300,Z3708,Z7323,Z300⟩,⟨Z1307,Z4659,Z1307,Z1307⟩,⟨Z2154,Z5445,Z2154,Z2154⟩,⟨(R Z2839 u103 103),Z6278,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z568 12),Z3876,(R Z7710 u40 40),(R u12 Z568 12)⟩,⟨(R u12 Z1432 12),(R Z4840 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2307 45),Z5642,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3009,Z6512,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4207 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5139,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5872,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R (R Z6706 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R (R Z7117 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1186,Z4468,Z1186,Z1186⟩,⟨(R Z1946 u40 40),(R (R Z5270 u15 15) u79 79),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u118 Z2762 118),Z6146,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z374 u16 16),Z3758,(R Z7371 u40 40),(R Z374 u16 16)⟩,⟨Z1348,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1348,Z1348⟩,⟨Z2182,Z5521,Z2182,Z2182⟩,⟨(R u49 Z2895 49),Z6390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z693 u16 16),(R Z3990 u72 72),(R Z7772 u40 40),(R Z693 u16 16)⟩,⟨(R u29 Z1472 29),(R Z4866 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z5681 u103 103),Z2329,Z2329⟩,⟨Z3037,Z6548,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4230 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1723,Z5190,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z5968,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R Z6771 u40 40),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R Z6893 u40 40),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R (R Z4252 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,(R (R Z5226 u15 15) u79 79),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6034,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,Z7185,(R u65 Z227 65)⟩,⟨Z1216,Z4538,Z1216,Z1216⟩,⟨Z1996,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1996,Z1996⟩,⟨(R u118 Z2785 118),Z6194,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z478,Z3808,(R (R Z7604 u64 64) u128 128),Z478⟩,⟨Z1385,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1385,Z1385⟩,⟨(R u108 Z2224 108),Z5573,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2971,(R (R Z6445 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4134,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5751,Z2382,Z2382⟩,⟨(R (R Z3077 u44 44) u64 64),Z6596,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z6993 u40 40),(R u1 Z42 1)⟩,⟨(R u118 Z1128 118),Z4370,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1847,(R (R Z5242 u15 15) u79 79),Z1847,Z1847⟩,⟨Z2639,Z6077,Z2639,Z2639⟩⟩,⟨⟨Z282,Z3658,(R Z7257 u40 40),Z282⟩,⟨(R Z1251 u72 72),Z4586,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2096 45),(R (R Z5306 u15 15) u79 79),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2815,Z6242,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z520 12),Z3858,(R (R Z7677 u64 64) u128 128),(R u12 Z520 12)⟩,⟨Z1411,(R Z4819 u72 72),Z1411,Z1411⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5610,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2993,Z6484,Z2993,Z2993⟩⟩,⟨⟨Z936,Z4183,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5117,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R Z5827 u103 103),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6662,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R (R Z7067 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1161,Z4420,Z1161,Z1161⟩,⟨(R u108 Z1864 108),(R (R Z5258 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨(R Z321 u15 15),Z3715,(R Z7335 u40 40),(R Z321 u15 15)⟩,⟨Z1322,Z4667,Z1322,Z1322⟩,⟨(R Z2159 u44 44),Z5458,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z2864 u40 40) u54 54) u64 64),(R (R Z6289 u64 64) u128 128),(R (R (R Z2864 u40 40) u54 54) u64 64),(R (R (R Z2864 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3880,(R (R Z7731 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u84 Z1444 84),(R Z4847 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3021,Z6524,Z3021,Z3021⟩⟩,⟨⟨Z988,(R (R Z4212 u15 15) u79 79),Z988,Z988⟩,⟨(R u80 Z1649 80),Z5159,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2513 113),Z5886,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,Z6718,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,Z7126,(R u65 Z129 65)⟩,⟨Z1193,Z4486,Z1193,Z1193⟩,⟨Z1951,(R (R Z5274 u15 15) u79 79),Z1951,Z1951⟩,⟨(R u118 Z2769 118),Z6160,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3762,(R (R Z7387 u64 64) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1355 u94 94),(R Z4758 u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2204,Z5527,Z2204,Z2204⟩,⟨(R u113 Z2933 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4006 u72 72),(R (R Z7786 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),(R (R Z4876 u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z5696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,Z6562,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4234 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1737,(R (R Z5210 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z5990,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R (R Z6817 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,Z6906,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4324,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R (R Z5230 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6045,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3637,Z7224,Z244⟩,⟨(R Z1224 u20 20),Z4555,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5294 u15 15) u79 79),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2791,(R Z6202 u40 40),Z2791,Z2791⟩⟩,⟨⟨Z495,Z3827,(R (R Z7631 u64 64) u128 128),Z495⟩,⟨Z1393,(R Z4799 u72 72),Z1393,Z1393⟩,⟨(R u108 Z2269 108),Z5579,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2978,Z6451,Z2978,Z2978⟩⟩,⟨⟨(R Z904 u20 20),Z4151,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1507 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z5772,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3082,(R Z6606 u40 40),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R (R Z7015 u40 40) u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u118 Z1137 118),Z4382,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1851,(R (R Z5246 u15 15) u79 79),Z1851,Z1851⟩,⟨(R Z2652 u20 20),Z6090,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z292,Z3674,(R (R (R Z7271 u40 40) u64 64) u128 128),Z292⟩,⟨(R u29 Z1267 29),Z4610,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R (R Z5310 u15 15) u79 79),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2822,Z6254,Z2822,Z2822⟩⟩,⟨⟨Z558,Z3862,Z7688,Z558⟩,⟨(R u12 Z1416 12),(R Z4827 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z5619,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R (R Z6492 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4196 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1592 93),Z5121,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5837 u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,(R (R Z7106 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1170,Z4434,Z1170,Z1170⟩,⟨(R u45 Z1879 45),(R (R Z5262 u15 15) u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2675,Z6126,Z2675,Z2675⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3721,(R Z7345 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,Z4688,Z1329,Z1329⟩,⟨(R u108 Z2165 108),Z5475,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u118 Z2869 118),Z6354,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3884,(R (R Z7740 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1452,(R Z4852 u72 72),Z1452,Z1452⟩,⟨(R u109 Z2320 109),Z5662,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,(R (R Z6530 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4218 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5166 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5906,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3259 u128 128),(R Z6740 u40 40),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3589,(R (R Z7136 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1197,Z4502,Z1197,Z1197⟩,⟨(R u118 Z1960 118),(R (R Z5278 u15 15) u79 79),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2773 118),(R (R Z6167 u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R (R Z7530 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1360,(R Z4767 u72 72),Z1360,Z1360⟩,⟨(R Z2210 u44 44),Z5535,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2946,Z6410,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4034 u72 72),(R Z7805 u40 40),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1490 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5701,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,(R (R Z6567 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4238 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1755,Z1755⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5996,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3351,(R (R Z6838 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3368,(R Z6857 u40 40),(R u1 Z18 1)⟩,⟨(R u84 Z1040 84),(R (R Z4244 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1763,(R (R Z5219 u15 15) u79 79),Z1763,Z1763⟩,⟨Z2575,Z6008,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z183 84),Z3602,(R Z7149 u40 40),(R u84 Z183 84)⟩,⟨Z1203,Z4512,Z1203,Z1203⟩,⟨(R u118 Z1967 118),(R (R Z5283 u15 15) u79 79),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2778 118),Z6180,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z455,Z3795,(R (R Z7566 u64 64) u128 128),Z455⟩,⟨Z1370,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1370,Z1370⟩,⟨Z2215,Z5549,Z2215,Z2215⟩,⟨Z2957,(R Z6420 u40 40),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4047 u72 72),(R (R (R Z7816 u40 40) u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R Z4902 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z5714,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3052,Z6578,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3451,Z6960,Z35⟩,⟨Z1107,(R Z4340 u103 103),Z1107,Z1107⟩,⟨Z1828,(R (R Z5235 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6060,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z3645,(R Z7240 u40 40),Z261⟩,⟨(R u84 Z1232 84),Z4575,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5299 u15 15) u79 79),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2801,Z6220,Z2801,Z2801⟩⟩,⟨⟨(R Z507 u76 76),Z3842,Z7641,(R Z507 u76 76)⟩,⟨Z1402,(R Z4809 u72 72),Z1402,Z1402⟩,⟨(R u108 Z2276 108),Z5592,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2985,Z6460,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z921 84),(R Z4160 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,(R (R Z5072 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5799,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u108 Z3094 108),(R Z6622 u40 40),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7051,(R u65 Z67 65)⟩,⟨Z1153,Z4396,Z1153,Z1153⟩,⟨Z1856,(R (R Z5251 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u84 Z2661 84),Z6102,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3684,(R (R Z7291 u64 64) u128 128),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4646 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,Z5425,Z2144,Z2144⟩,⟨(R Z2836 u103 103),(R Z6264 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3873,(R (R Z7704 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1425 12),(R Z4836 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2303 45),Z5636,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,(R Z6502 u40 40),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4203 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1628 u64 64),Z5133,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),Z5866,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R Z6700 u64 64) u128 128),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z7112,(R u65 Z116 65)⟩,⟨Z1178,Z4460,Z1178,Z1178⟩,⟨Z1924,(R (R Z5267 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6136,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z3737,(R (R Z7361 u64 64) u128 128),Z356⟩,⟨Z1342,Z4723,Z1342,Z1342⟩,⟨(R u108 Z2176 108),Z5507,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u118 Z2879 118),Z6368,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R (R Z7747 u40 40) u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z4859 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z5674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,(R Z6538 u40 40),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5950 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z6763 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R Z6873 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z4248 u15 15) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1789,(R (R Z5223 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3616,(R (R Z7169 u64 64) u128 128),Z218⟩,⟨Z1210,Z4520,Z1210,Z1210⟩,⟨Z1990,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1990,Z1990⟩,⟨(R u118 Z2782 118),Z6188,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u12 Z471 12),Z3801,(R (R Z7587 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1382,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1382,Z1382⟩,⟨(R u108 Z2220 108),(R Z5561 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2963,Z6436,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4130,(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5060 u15 15) u79 79),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2363 109),Z5740,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z6590,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R (R Z6981 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1120 u54 54),Z4362,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5239 u15 15) u79 79) u103 103),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2626,Z6068,Z2626,Z2626⟩⟩,⟨⟨Z268,Z3653,(R Z7249 u40 40),Z268⟩,⟨(R u84 Z1240 84),Z4580,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2082 u72 72),(R (R Z5303 u15 15) u79 79),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2805,(R (R Z6232 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z512,Z3854,(R Z7663 u40 40),Z512⟩,⟨Z1408,(R Z4815 u72 72),Z1408,Z1408⟩,⟨(R u108 Z2285 108),Z5605,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2989,Z6472,Z2989,Z2989⟩⟩,⟨⟨Z926,Z4174,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5096,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z5821 u103 103),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R Z7060 u40 40),(R u65 Z71 65)⟩,⟨Z1157,Z4411,Z1157,Z1157⟩,⟨Z1860,(R (R Z5255 u15 15) u79 79),Z1860,Z1860⟩,⟨Z2665,Z6107,Z2665,Z2665⟩⟩,⟨⟨Z304,Z3710,Z7328,Z304⟩,⟨Z1309,Z4662,Z1309,Z1309⟩,⟨Z2156,Z5448,Z2156,Z2156⟩,⟨Z2840,Z6280,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z573 12),Z3877,(R (R (R Z7711 u40 40) u64 64) u128 128),(R u12 Z573 12)⟩,⟨Z1440,(R (R Z4841 u72 72) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2309 45),Z5643,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3011,Z6517,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4208 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5150,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5878,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,Z7119,(R u65 Z126 65)⟩,⟨Z1190,Z4470,Z1190,Z1190⟩,⟨(R (R Z1947 u40 40) u54 54),(R (R Z5271 u15 15) u79 79),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u118 Z2763 118),Z6148,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3759,(R Z7374 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1349,(R Z4755 u72 72),Z1349,Z1349⟩,⟨Z2187,Z5522,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z694 u16 16),(R Z3994 u72 72),(R Z7773 u40 40),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4868 u72 72) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z5688,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,Z6554,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4231 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1734,Z5191,Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z6898,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4314,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6036,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R (R Z7187 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1217,Z4542,Z1217,Z1217⟩,⟨(R Z1998 u40 40),(R (R (R Z5291 u15 15) u79 79) u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u118 Z2786 118),Z6196,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z484,Z3809,(R (R (R Z7611 u40 40) u64 64) u128 128),Z484⟩,⟨Z1388,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1388,Z1388⟩,⟨(R u108 Z2225 108),Z5576,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2973,(R (R Z6446 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z883,Z4135,Z883,Z883⟩,⟨(R u29 Z1504 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5752,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6598 u64 64) u128 128),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z7000 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u118 Z1131 118),Z4372,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1848,(R (R Z5243 u15 15) u79 79),Z1848,Z1848⟩,⟨Z2645,Z6078,Z2645,Z2645⟩⟩,⟨⟨Z283,Z3660,(R (R Z7264 u64 64) u128 128),Z283⟩,⟨Z1254,Z4587,Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z5307 u15 15) u79 79),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6244,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z521 12),Z3859,(R (R Z7684 u64 64) u128 128),(R u12 Z521 12)⟩,⟨Z1412,(R Z4821 u72 72),Z1412,Z1412⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5612,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2994,Z6488,Z2994,Z2994⟩⟩,⟨⟨Z953,Z4184,Z953,Z953⟩,⟨(R u93 Z1581 93),Z5118,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z5828 u103 103),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6666,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R (R Z7094 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1165,Z4422,Z1165,Z1165⟩,⟨Z1867,(R (R Z5259 u15 15) u79 79),Z1867,Z1867⟩,⟨(R u84 Z2672 84),Z6120,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z323,Z3716,Z7339,Z323⟩,⟨Z1323,Z4670,Z1323,Z1323⟩,⟨(R Z2160 u44 44),Z5468,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6290 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3881,(R (R Z7732 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1446,(R Z4848 u72 72),Z1446,Z1446⟩,⟨(R u109 Z2316 109),Z5653,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z6526,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4213 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5162,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2514 113),Z5890,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3254,Z6720,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R (R Z7127 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1194,Z4492,Z1194,Z1194⟩,⟨(R u118 Z1953 118),(R (R Z5275 u15 15) u79 79),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2770 118),Z6164,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R (R Z7394 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R Z1356 u94 94),(R (R Z4760 u72 72) u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,Z5529,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z6402,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4014 u72 72),(R (R Z7795 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1477 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z6564,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4235 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1749,(R (R Z5211 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z5992,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R Z6821 u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,Z6907,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4326,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5231 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6046,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3639,(R (R Z7226 u64 64) u128 128),Z247⟩,⟨(R Z1226 u20 20),Z4556,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2067,(R (R Z5295 u15 15) u79 79),Z2067,Z2067⟩,⟨Z2794,(R Z6204 u40 40),Z2794,Z2794⟩⟩,⟨⟨Z502,Z3828,(R (R Z7632 u64 64) u128 128),Z502⟩,⟨Z1394,(R Z4800 u72 72),Z1394,Z1394⟩,⟨(R u108 Z2270 108),Z5580,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2979,Z6452,Z2979,Z2979⟩⟩,⟨⟨(R Z906 u20 20),Z4152,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5777,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u108 Z3086 108),(R Z6614 u40 40),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R (R Z7026 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u118 Z1140 118),Z4384,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 Z1852 108),(R (R Z5247 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2653 u20 20),Z6092,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z293,Z3675,Z7280,Z293⟩,⟨(R u93 Z1281 93),Z4615,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z5311 u15 15) u79 79),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z6256,Z2828,Z2828⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3863,(R Z7689 u40 40),(R (R Z559 u76 76) u79 79)⟩,⟨Z1417,(R Z4829 u72 72),Z1417,Z1417⟩,⟨(R u45 Z2299 45),Z5622,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,Z6494,Z2998,Z2998⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4198 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),Z5122,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5844,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3158,Z6692,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3545,Z7107,(R u1 Z102 1)⟩,⟨Z1171,Z4442,Z1171,Z1171⟩,⟨(R u45 Z1880 45),(R (R Z5263 u15 15) u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2705 u54 54),Z6128,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3722,Z7351,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1330,Z4711,Z1330,Z1330⟩,⟨(R u108 Z2166 108),Z5478,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u118 Z2870 118),Z6358,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3885,(R Z7742 u40 40),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1454 84),(R Z4855 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2321 109),Z5666,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,(R (R Z6532 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4219 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5167 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5907,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),Z6745,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3591,(R Z7137 u40 40),(R u12 Z152 12)⟩,⟨Z1198,Z4503,Z1198,Z1198⟩,⟨Z1961,(R (R Z5279 u15 15) u79 79),Z1961,Z1961⟩,⟨(R u118 Z2774 118),(R (R Z6168 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R (R Z7538 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1362,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1362,Z1362⟩,⟨(R Z2211 u44 44),Z5536,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2949,Z6412,Z2949,Z2949⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4035 u72 72),(R Z7806 u40 40),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1491 93),(R Z4886 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5702,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3048,(R (R Z6568 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4239 u15 15) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1759,(R (R Z5215 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z5997 u40 40),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3352,(R Z6840 u40 40),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z6859 u40 40),(R u65 Z19 65)⟩,⟨(R u84 Z1041 84),(R (R Z4245 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1765,(R (R Z5220 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6020,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3613,(R Z7150 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1204,Z4514,Z1204,Z1204⟩,⟨(R u118 Z1969 118),(R (R Z5284 u15 15) u79 79),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2779 118),Z6182,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z459,Z3797,Z7567,Z459⟩,⟨Z1374,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1374,Z1374⟩,⟨(R u108 Z2217 108),Z5550,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2958,Z6426,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4122 u15 15) u79 79),(R (R (R Z7817 u40 40) u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R Z4903 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z5731 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,Z6580,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z6970 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1117 u54 54),Z4344,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1834,(R (R Z5236 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6062,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,Z3649,Z7245,Z262⟩,⟨(R u84 Z1234 84),Z4576,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5300 u15 15) u79 79),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2802,Z6224,Z2802,Z2802⟩⟩,⟨⟨(R Z508 u76 76),Z3843,(R (R Z7642 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1403,(R Z4810 u72 72),Z1403,Z1403⟩,⟨(R u108 Z2279 108),Z5593,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2986,(R Z6462 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z922 84),Z4162,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),Z5089,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5800,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u108 Z3098 108),(R Z6624 u40 40),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R (R Z7052 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1154,Z4402,Z1154,Z1154⟩,⟨Z1857,(R (R Z5252 u15 15) u79 79),Z1857,Z1857⟩,⟨Z2662,Z6104,Z2662,Z2662⟩⟩,⟨⟨Z298,Z3688,(R (R Z7319 u64 64) u128 128),Z298⟩,⟨(R u93 Z1299 93),(R Z4648 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2145,Z5433,Z2145,Z2145⟩,⟨(R Z2837 u103 103),Z6270,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z564 u79 79),Z3874,(R Z7706 u40 40),(R Z564 u79 79)⟩,⟨Z1426,(R Z4837 u72 72),Z1426,Z1426⟩,⟨(R u45 Z2305 45),Z5638,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3006,(R Z6504 u40 40),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4204 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5135,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z5867,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6702,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z7114,(R u65 Z117 65)⟩,⟨Z1181,Z4462,Z1181,Z1181⟩,⟨Z1931,(R (R Z5268 u15 15) u79 79),Z1931,Z1931⟩,⟨(R u113 Z2720 113),(R Z6138 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z3738,(R Z7362 u40 40),Z359⟩,⟨Z1343,Z4730,Z1343,Z1343⟩,⟨(R u108 Z2177 108),Z5511,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u118 Z2882 118),Z6378,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z671,(R (R (R Z3983 u15 15) u72 72) u79 79),Z7757,Z671⟩,⟨(R u29 Z1470 29),(R Z4863 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z5677,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,(R Z6540 u40 40),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4226 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z5954,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,Z6766,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R (R Z6882 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R (R Z4250 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1791,(R (R Z5224 u15 15) u79 79),Z1791,Z1791⟩,⟨(R u49 Z2587 49),Z6030,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R (R Z7171 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1211,(R Z4522 u103 103),Z1211,Z1211⟩,⟨Z1994,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1994,Z1994⟩,⟨(R u118 Z2783 118),Z6189,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u12 Z472 12),Z3803,(R Z7597 u40 40),(R u12 Z472 12)⟩,⟨Z1383,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1383,Z1383⟩,⟨(R u108 Z2222 108),(R Z5563 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2965,Z6440,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4131,(R (R Z7842 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z5742,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6592,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z6984 u40 40),(R u1 Z40 1)⟩,⟨(R Z1121 u54 54),Z4364,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1845,(R (R Z5240 u15 15) u79 79),Z1845,Z1845⟩,⟨Z2628,(R Z6070 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z272,Z3654,Z7254,Z272⟩,⟨Z1242,Z4583,Z1242,Z1242⟩,⟨(R u45 Z2084 45),(R (R Z5304 u15 15) u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2806,Z6238,Z2806,Z2806⟩⟩,⟨⟨(R u12 Z515 12),Z3855,(R Z7664 u40 40),(R u12 Z515 12)⟩,⟨Z1409,(R Z4816 u72 72),Z1409,Z1409⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5606,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2990,Z6478,Z2990,Z2990⟩⟩,⟨⟨Z927,Z4175,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5099,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5822 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6658,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3533,Z7064,Z88⟩,⟨Z1158,Z4414,Z1158,Z1158⟩,⟨(R u108 Z1861 108),(R (R Z5256 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2667 84),Z6108,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z307,Z3712,(R (R Z7331 u64 64) u128 128),Z307⟩,⟨Z1316,Z4663,Z1316,Z1316⟩,⟨(R Z2157 u44 44),Z5455,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2847,Z6284,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z579 12),Z3878,(R (R Z7722 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u84 Z1441 84),(R Z4842 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2310 45),Z5644,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3016,Z6518,Z3016,Z3016⟩⟩,⟨⟨Z979,(R (R Z4210 u15 15) u79 79),Z979,Z979⟩,⟨(R u80 Z1638 80),(R Z5157 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),Z5879,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z7120 u40 40),(R u65 Z127 65)⟩,⟨Z1191,Z4476,Z1191,Z1191⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z5272 u15 15) u79 79),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u118 Z2764 118),Z6154,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3760,(R Z7375 u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1353,(R Z4756 u72 72),Z1353,Z1353⟩,⟨Z2189,(R Z5524 u103 103),Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6394,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z695 u16 16),(R Z3996 u72 72),(R Z7774 u40 40),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),(R Z4873 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z5694,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,Z6556,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4232 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1735,(R (R Z5208 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z5988,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,(R (R Z6778 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,(R (R Z6900 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4320,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R (R Z5228 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6038,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7212,(R u65 Z233 65)⟩,⟨Z1221,Z4546,Z1221,Z1221⟩,⟨(R Z1999 u40 40),(R (R Z5292 u15 15) u79 79),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2787,Z6198,Z2787,Z2787⟩⟩,⟨⟨Z491,Z3823,(R (R Z7622 u64 64) u128 128),Z491⟩,⟨Z1390,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1390,Z1390⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨Z2975,(R (R Z6448 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z900,Z4138,Z900,Z900⟩,⟨(R u29 Z1505 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z5754,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3080,(R (R Z6599 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R Z7013 u40 40),(R u1 Z44 1)⟩,⟨Z1133,Z4374,Z1133,Z1133⟩,⟨(R u108 Z1849 108),(R (R Z5244 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2650 u20 20),Z6086,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z290,Z3671,(R Z7266 u40 40),Z290⟩,⟨(R u29 Z1255 29),Z4588,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5308 u15 15) u79 79),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2818,Z6248,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z522 12),Z3860,(R (R Z7686 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1413,(R Z4822 u72 72),Z1413,Z1413⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5614,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2995,(R (R Z6489 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z954,(R (R Z4194 u15 15) u79 79),Z954,Z954⟩,⟨(R u93 Z1583 93),(R Z5119 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5832 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6668,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7096,(R u1 Z92 1)⟩,⟨Z1167,Z4426,Z1167,Z1167⟩,⟨Z1871,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6122,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3718,Z7341,(R (R Z347 u72 72) u79 79)⟩,⟨Z1327,Z4671,Z1327,Z1327⟩,⟨(R Z2162 u44 44),Z5469,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z2866 u40 40) u54 54) u64 64),(R (R Z6292 u64 64) u128 128),(R (R (R Z2866 u40 40) u54 54) u64 64),(R (R (R Z2866 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3882,(R Z7733 u40 40),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u84 Z1448 84),(R Z4849 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2317 109),Z5657,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3025,Z6528,Z3025,Z3025⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4215 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1659,Z5163,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z5899,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3255,(R Z6723 u40 40),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3578,(R Z7129 u40 40),Z139⟩,⟨Z1195,Z4494,Z1195,Z1195⟩,⟨(R u118 Z1956 118),(R (R Z5276 u15 15) u79 79),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2771 118),(R (R Z6165 u64 64) u128 128),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z429,Z3764,(R (R Z7396 u64 64) u128 128),Z429⟩,⟨(R Z1358 u94 94),(R Z4761 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2208,Z5531,Z2208,Z2208⟩,⟨(R u113 Z2939 113),Z6404,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4023 u72 72),(R (R Z7796 u64 64) u128 128),(R Z722 u94 94)⟩,⟨(R u29 Z1483 29),(R (R Z4880 u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z5699,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R (R Z6565 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4236 u15 15) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1750,(R (R Z5212 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z5993,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R (R Z6828 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R Z6909 u40 40),(R u65 Z31 65)⟩,⟨Z1091,Z4331,Z1091,Z1091⟩,⟨Z1818,(R (R Z5232 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6050,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z250,Z3641,Z7227,Z250⟩,⟨(R u84 Z1228 84),Z4563,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2068,(R (R Z5296 u15 15) u79 79),Z2068,Z2068⟩,⟨Z2795,Z6210,Z2795,Z2795⟩⟩,⟨⟨Z503,Z3829,(R Z7635 u40 40),Z503⟩,⟨Z1395,(R Z4802 u72 72),Z1395,Z1395⟩,⟨(R u108 Z2271 108),Z5581,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2982,Z6454,Z2982,Z2982⟩⟩,⟨⟨(R Z907 u20 20),Z4154,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1509 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2396 45),Z5778,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u108 Z3088 108),(R Z6616 u40 40),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z7036 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1142 u94 94),Z4386,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u108 Z1853 108),(R (R Z5248 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2654 u20 20),Z6094,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z294 u72 72),Z3677,(R (R Z7282 u64 64) u128 128),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z4616,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R (R Z5312 u15 15) u79 79),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,Z6258,Z2831,Z2831⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3864,Z7695,(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1419 12),(R (R Z4830 u72 72) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2300 45),(R Z5625 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z6496,Z2999,Z2999⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4199 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1604 u79 79),Z5124,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2490 49),Z5845,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3179 u54 54) u64 64),Z6694,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3546,Z7108,(R u1 Z103 1)⟩,⟨Z1172,Z4444,Z1172,Z1172⟩,⟨(R u109 Z1905 109),(R (R Z5264 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6130,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3724,(R (R Z7352 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1333,Z4714,Z1333,Z1333⟩,⟨Z2172,Z5480,Z2172,Z2172⟩,⟨Z2872,Z6360,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3886,(R Z7744 u40 40),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1457 84),(R Z4856 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2322 109),Z5668,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,Z6533,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4220 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5175,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5922 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3261 u128 128),Z6746,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3594,(R (R Z7144 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1199,Z4504,Z1199,Z1199⟩,⟨(R u118 Z1962 118),(R (R Z5280 u15 15) u79 79),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2775 118),Z6170,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1364,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1364,Z1364⟩,⟨(R Z2212 u44 44),Z5541,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2952,Z6414,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4039 u72 72),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1492 93),(R Z4887 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5704,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3049,(R Z6569 u40 40),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4240 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1760,(R (R Z5216 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2556 113),(R Z5998 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3353,(R (R Z6847 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39698 ok39698)
