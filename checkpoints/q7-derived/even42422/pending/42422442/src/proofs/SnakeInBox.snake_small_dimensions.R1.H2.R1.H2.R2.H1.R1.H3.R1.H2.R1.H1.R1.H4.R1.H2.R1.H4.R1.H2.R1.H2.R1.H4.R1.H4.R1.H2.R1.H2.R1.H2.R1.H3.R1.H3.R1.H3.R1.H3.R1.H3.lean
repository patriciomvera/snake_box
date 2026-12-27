import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s25069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1080969471202164800) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1153059509691744372) (lf 1925323) (lf 1925323)) (lf 9445818464107210014896)) (node (node (lf 1006739467) (lf 864790095440904244) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1062934733606715404) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 7674584207470803320854) (lf 1810643) (lf 1810643)) (lf 69826975227967)) (node (node (lf 10671546515) (lf 11543314476) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 1130500274499485732) (lf 12953526453) (lf 12953526453)) (node (lf 7852630117) (lf 8560172052492199690288) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 1368103) (lf 6715425576528734748700) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1130512370469748792) (lf 17114325151) (lf 17114325151)) (lf 1067481769849749676) (lf 3228003))) (node (node (node (lf 1204363) (lf 1335392) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 1130481580922486792) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 6789194527430081380360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547829)) (node (node (lf 112710479093893) (lf 112155286896675) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 1130511268139532302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321741) (lf 9445525689442251440164) (lf 6510321741) (lf 6510321741)) (lf 70927023743041)) (node (node (lf 1515657) (lf 139649654702126) (lf 1515657) (lf 1515657)) (node (lf 1564843) (lf 1153011674963247140) (lf 1564843) (lf 1564843)) (node (lf 7449944167) (lf 8560181064089500958776) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 7046832167) (lf 86867861733406) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231151800) (lf 1044942876092203076) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17114718443) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1144021518205829148) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 1130512367248523272) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159822) (lf 8707800026287440527368) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16577896681)) (node (node (lf 96217938911371) (lf 139648916504672) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 1130500273425743892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826975) (lf 9076861023945032040484) (lf 1826975) (lf 1826975)) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 131953610063926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 1130534359494672422) (lf 4094074909) (lf 4094074909)) (node (lf 16577781927) (lf 8707908152260916215888) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 3154485291) (lf 819750795464851502) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904130) (lf 1130534361642156102) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 70926084186217) (lf 3219847))) (node (node (node (lf 4764917767) (lf 918841537910636588) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 738675560435449868) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 9445480641351349747726) (lf 64327135043605) (lf 64327135043605)) (lf 1908921)) (node (node (lf 29139004465171) (lf 94568603549726) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1153059503249293332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 9445669805729839185958) (lf 1876163) (lf 1876163)) (lf 3424531)) (node (node (lf 417827) (lf 131955086458956) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 1130531061630828592) (lf 8523358271) (lf 8523358271)) (lf 7315742765) (lf 3359063)) (node (node (lf 90673421238059478307651596) (lf 918833285667848244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1071984265065775208) (lf 57729259987013) (lf 57729259987013)) (lf 132507192074449) (lf 10940022812)))) (node (node (node (node (lf 286727) (lf 589859) (lf 286727) (lf 286727)) (node (lf 61026184060943) (lf 1144026463994478664) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 6789041405042750504968) (lf 59928551710789) (lf 59928551710789)) (lf 1990771)) (node (node (lf 7453250302387237781643) (lf 1144013272338382900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 1098963530625744908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827027) (lf 9076590800270807924758) (lf 1827027) (lf 1827027)) (lf 14093884494345342271550)) (node (node (lf 12282159239) (lf 11543511084) (lf 12282159239) (lf 12282159239)) (node (lf 499763) (lf 882795697320525860) (lf 499763) (lf 499763)) (node (lf 15906709733) (lf 8707800048277673082928) (lf 15906709733) (lf 15906709733)) (lf 3359023)) (node (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 8657575993) (lf 1130531062167699512) (lf 8657575993) (lf 8657575993)) (lf 69826438324271) (lf 3178857))) (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1130485978969063432) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 8707655911099364409352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975162455)) (node (node (lf 918820095354028164) (lf 139651063988296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424645268) (lf 1044920335231418382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761933) (lf 9445561718239270469668) (lf 761933) (lf 761933)) (lf 8657838145)) (node (node (lf 221203) (lf 112162266251316) (lf 221203) (lf 221203)) (node (lf 1466523) (lf 828753601303609382) (lf 1466523) (lf 1466523)) (node (lf 7986864231) (lf 9076861034940148318264) (lf 7986864231) (lf 7986864231)) (lf 3375425)) (node (node (lf 3825606693) (lf 1144001175227203614) (lf 3825606693) (lf 3825606693)) (node (lf 565315) (lf 1071964473856475204) (lf 565315) (lf 565315)) (lf 17114718383) (lf 3482023))) (node (node (node (lf 13221601413) (lf 864777994370547742) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 1130531058946473992) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750395977) (lf 9003056017858387312648) (lf 53331750395977) (lf 53331750395977)) (lf 2023657)) (node (node (lf 10671480967) (lf 94568469331996) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730988573316399126) (lf 891797948303196180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8657838161) (lf 8560081975002093977638) (lf 8657838161) (lf 8657838161)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 12885590080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499741) (lf 1130538757541249062) (lf 499741) (lf 499741)) (node (lf 7584161865) (lf 9076861061328427384936) (lf 7584161865) (lf 7584161865)) (lf 3408201)) (node (node (lf 11745452171) (lf 1144009971320029230) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 1044949473161969744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 70926084186161) (lf 3441021))) (node (node (node (lf 11208302727) (lf 1144008874291871788) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 792718755963994124) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 8560117990604973473806) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 10182836931262867980292) (lf 105563719991326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 828747553654112278) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 9445795906519405789222) (lf 1892547) (lf 1892547)) (lf 3440925)) (node (node (lf 1466531) (lf 16107044948) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1071953478740197424) (lf 4228243487) (lf 4228243487)) (lf 7315693613) (lf 3359067)) (node (node (lf 95119232770189) (lf 1080962874132398132) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 1130538761970434152) (lf 57729259986953) (lf 57729259986953)) (lf 132507191877809) (lf 10603749406)))) (node (node (node (node (lf 1138821) (lf 13690830915) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 1144046255204073544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625468997) (lf 7674584199774221926408) (lf 59929625468997) (lf 59929625468997)) (lf 16577880243)) (node (node (lf 42334217805837) (lf 1144014371850010678) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 738675560569667598) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728715) (lf 7674593222366639472676) (lf 1728715) (lf 1728715)) (lf 9445881521099733975230)) (node (node (lf 12416376981) (lf 100067235512366) (lf 12416376981) (lf 12416376981)) (node (lf 417835) (lf 1044925283906158628) (lf 417835) (lf 417835)) (node (lf 16443613413) (lf 9003056039848619868208) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 1035927981061849222) (lf 6715425577628246376478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744825) (lf 1130534360702631992) (lf 141300197744825) (lf 141300197744825)) (lf 140203907735787) (lf 3178861))) (node (node (node (lf 1409359877) (lf 17046683715) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 1130494775062216712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 8560117987306438590472) (lf 14027382927) (lf 14027382927)) (lf 13798700558169410289718)) (node (node (lf 918828892453707908) (lf 10939531348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508531) (lf 1071941932995690510) (lf 65424767508531) (lf 65424767508531)) (node (lf 14832730268) (lf 8707800041680603316260) (lf 14832730268) (lf 14832730268)) (lf 17248952513)) (node (node (lf 1269899) (lf 131953475846196) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 1130512369261789222) (lf 2056347) (lf 2056347)) (node (lf 16040927463) (lf 8560226106682844512324) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 7046897701) (lf 8855247897879028072492) (lf 7046897701) (lf 7046897701)) (node (lf 1614019) (lf 1130538759554515012) (lf 1614019) (lf 1614019)) (lf 70926084202605) (lf 3277173))) (node (node (node (lf 7231862348606289805445) (lf 783720904101576748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132504104607917) (lf 1130534357481406472) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271052884082760) (lf 6789140486433576091660) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2105589)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1044920335634071572) (lf 135802102669479) (lf 135802102669479)) (node (lf 827459) (lf 9445525690541763067942) (lf 827459) (lf 827459)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 139650862661696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1130504673351368752) (lf 12685058221) (lf 12685058221)) (node (lf 131957033582820) (lf 9445840980998586548332) (lf 131957033582820) (lf 131957033582820)) (lf 3490125)) (node (node (lf 24741897609229) (lf 819754094670823476) (lf 24741897609229) (lf 24741897609229)) (node (lf 125357547602052) (lf 1130534362313244752) (lf 125357547602052) (lf 125357547602052)) (lf 70926083956785) (lf 3359103))) (node (node (node (lf 13355835527) (lf 878301994572759086) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 882790748511567884) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 7674584206371291693076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1711438234930479196)) (node (node (lf 12147990677) (lf 10603905054) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 1062934734277804054) (lf 4362543157) (lf 4362543157)) (node (lf 1925283) (lf 7305739412282139934768) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 88255274414894044026257412) (lf 17046683734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1130537658700693552) (lf 12953575599) (lf 12953575599)) (lf 132507057873069) (lf 3490139)) (node (node (lf 103915728511117) (lf 9371810780636921724982) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 1130534364192292972) (lf 57729796874249) (lf 57729796874249)) (lf 141303419347153) (lf 13087637548)))) (node (node (node (node (lf 1138823) (lf 1335382) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 138004279394331) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 6789149491433807593480) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852564565)) (node (node (lf 95118293049483) (lf 1080969474624847936) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025317) (lf 1130500273023090702) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 7674638258362913259556) (lf 1663131) (lf 1663131)) (lf 8658083953)) (node (node (lf 1515671) (lf 11677630510) (lf 1515671) (lf 1515671)) (node (lf 1548459) (lf 1071946881670430756) (lf 1548459) (lf 1548459)) (node (lf 16443547813) (lf 9076861030542101807152) (lf 16443547813) (lf 16443547813)) (lf 3211577)) (node (node (lf 2617548809) (lf 864777995645616158) (lf 2617548809) (lf 2617548809)) (node (lf 141300197728433) (lf 891820488761327684) (lf 141300197728433) (lf 141300197728433)) (lf 132507192058031) (lf 3342701))) (node (node (node (lf 4630683653) (lf 783715955829489692) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 1130504670667014152) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 8560172030501967134728) (lf 16040648847) (lf 16040648847)) (lf 17114783927)) (node (node (lf 1215988393071165446) (lf 139651063988310) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 30239992635415) (lf 1130493676355878932) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523604055) (lf 9445669804630327558180) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 846763051944411276) (lf 112162400469046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 1130531060959739942) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 8560226107782356140102) (lf 16577847527) (lf 16577847527)) (lf 3342661)) (node (node (lf 7046832137) (lf 918828887621337132) (lf 7046832137) (lf 7046832137)) (node (lf 1613893) (lf 1130531063107223622) (lf 1613893) (lf 1613893)) (lf 62129856913489) (lf 3277175))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564880044) (lf 1153006725885853704) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16107839692) (lf 9076861010750892507148) (lf 16107839692) (lf 16107839692)) (lf 2007225)) (node (node (lf 12013723795) (lf 10469687324) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1071941933398343700) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 8707691956389057855526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211535)) (node (node (lf 6510092317) (lf 17046683720) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 1130512369932877872) (lf 1564735) (lf 1564735)) (lf 16040943787) (lf 3342673)) (node (node (lf 59926403915789) (lf 9371810779537410097204) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 1153035864219058256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419363565) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 95668451147822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 936833944040112140) (lf 31339638579221) (lf 31339638579221)) (node (lf 778267) (lf 8560081965106489327636) (lf 778267) (lf 778267)) (lf 1711431637323710524)) (node (node (lf 47830836371475) (lf 95669054717996) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 1153059503383511062) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 9002839867066505691184) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 810742502000967812) (lf 6346391615862070296604) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292319) (lf 1153059505128341552) (lf 12819292319) (lf 12819292319)) (lf 1080994218402152652) (lf 3490145)) (node (node (lf 6936768500368374268044) (lf 1144014369366655030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175328511995280900106) (lf 1130538762238869612) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 141303419314353) (lf 12080144436))))) (node (node (node (node (node (lf 90117) (lf 12886237248) (lf 90117) (lf 90117)) (node (lf 61026184060971) (lf 1144019866924875840) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663115) (lf 1153059509825962102) (lf 1663115) (lf 1663115)) (lf 8892402629997261095088)) (node (node (lf 9597722763) (lf 864790088998453300) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 1130533258238197772) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 6494001593950499291158) (lf 1810635) (lf 1810635)) (lf 14093889002893308969022)) (node (node (lf 12282159251) (lf 112161729380396) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 828752495148040219) (lf 12953526453) (lf 12953526453)) (node (lf 7315693637) (lf 7674737344151785357360) (lf 7315693637) (lf 7315693637)) (lf 3440941)) (node (node (lf 3691372583) (lf 7527082315773431414812) (lf 3691372583) (lf 3691372583)) (node (lf 1581121) (lf 936849887965347896) (lf 1581121) (lf 1581121)) (lf 1080994217999302828) (lf 3260771))) (node (node (node (lf 1335435) (lf 786499) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 698139315229851656) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 7231916385199915925512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 134706416615604)) (node (node (lf 112711552835717) (lf 112161125400648) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 891797947900542990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794717) (lf 7674674287159932289060) (lf 794717) (lf 794717)) (lf 70927023611969)) (node (node (lf 101165137297544) (lf 100067638165556) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564827) (lf 1153059504323035172) (lf 1564827) (lf 1564827)) (node (lf 7986815079) (lf 8707800052675719594040) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 3825524745) (lf 1080950779504394270) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151792) (lf 1130531062973005892) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 140203773485231) (lf 3342703))) (node (node (node (lf 13221568645) (lf 774708756708950046) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 936833943771676680) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065127054) (lf 9445669789237164769288) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2023669)) (node (node (lf 10671480971) (lf 1144046257687216240) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 828747553519894548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587295) (lf 9445795905419894161444) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 1098969578946330662) (lf 499765) (lf 499765)) (node (lf 15503777959) (lf 9445777915210640457808) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 11745468587) (lf 95663149350958) (lf 11745468587) (lf 11745468587)) (node (lf 97926090784102505085681668) (lf 1130537660177088582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129722695761) (lf 3375485))) (node (node (node (lf 4765048839) (lf 94568939520044) (lf 4765048839) (lf 4765048839)) (node (lf 3557187603) (lf 1130493675819008012) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879364) (lf 6789194530728616263694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153056760913526968)) (node (node (lf 46731190509587) (lf 95668115193886) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 738675561106538518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876131) (lf 8707908129171172032550) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 1351843) (lf 139651667968076) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1062946276330831899) (lf 4228309039) (lf 4228309039)) (lf 7584194637) (lf 3408215)) (node (node (lf 90673421238059478307602444) (lf 8855355988668131672116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 1130534363923857512) (lf 40136939708425) (lf 40136939708425)) (lf 132507192074417) (lf 10469531676)))) (node (node (node (node (lf 286731) (lf 589891) (lf 286731) (lf 286731)) (node (lf 25841409253391) (lf 131948912214088) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 8559928836122088685576) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395)) (node (node (lf 1155085) (lf 864791194952532022) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1153006726154289164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 9076861016248450646038) (lf 1827019) (lf 1827019)) (lf 141304358887615)) (node (node (lf 100615985488007) (lf 131952938975276) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 891802896575283236) (lf 499755) (lf 499755)) (node (lf 16443580645) (lf 9445669811227397324848) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 819750800901554310) (lf 774706003769131038) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8657575985) (lf 1062950677531951160) (lf 8657575985) (lf 8657575985)) (lf 69826438291503) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 16107724912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 738675560167014408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 8781442887394336833544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826975031351)) (node (node (lf 918828891447050372) (lf 112156629106755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 1130531059349127182) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 7674728330355460833316) (lf 6241755165) (lf 6241755165)) (lf 17249067249)) (node (node (lf 1286299) (lf 12080283700) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 1130504672680280102) (lf 2056371) (lf 2056371)) (node (lf 7449927751) (lf 9445795916415010439224) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 3288637449) (lf 7527082324569524437036) (lf 3288637449) (lf 3288637449)) (node (lf 581699) (lf 1130534361507938372) (lf 581699) (lf 581699)) (lf 9372026984762366017710) (lf 3539315))) (node (node (node (lf 11074183301) (lf 918841536971112478) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 1062934733338279944) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 9076842994153359736840) (lf 62127843418185) (lf 62127843418185)) (lf 16577798329)) (node (node (lf 11745222791) (lf 95667980976156) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1130512368053829652) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695248) (lf 8707655927592038826022) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 12885606464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 1153012774474874918) (lf 12953559221) (lf 12953559221)) (node (lf 13282160193960349040712) (lf 9076870070726705397868) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293515)) (node (node (lf 15772016811) (lf 8855355985369596788782) (lf 15772016811) (lf 15772016811)) (node (lf 125358017388738) (lf 1130531063778312272) (lf 125358017388738) (lf 125358017388738)) (lf 62129722499121) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 1130500272888872972) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 9076861011850404134926) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8658002029)) (node (node (lf 10537312403) (lf 10603790366) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 1130504671606538262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 9445804913718660546598) (lf 1892515) (lf 1892515)) (lf 3473693)) (node (node (lf 1351717) (lf 17046683732) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1130534360165761072) (lf 8523341871) (lf 8523341871)) (lf 7315497005) (lf 3391835)) (node (node (lf 103915728511141) (lf 1144013269855109172) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 1153049058358591592) (lf 57729796874309) (lf 57729796874309)) (lf 141303419347177) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 13691805772) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 1144026463994544204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 8781388844198808289288) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138)) (node (node (lf 9887797112474035109892) (lf 107215269199936) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 747682759824424974) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 8560036937906308562980) (lf 2056403) (lf 2056403)) (lf 9445881521099197104318)) (node (node (lf 1237141) (lf 105564793733166) (lf 1237141) (lf 1237141)) (node (lf 11584834534455200006170) (lf 1130531060825522212) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15906676933) (lf 9076843016143592292400) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 8486322024707295297670) (lf 7084360459103108497438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 1130537659237564472) (lf 141300197744817) (lf 141300197744817)) (lf 16175194347) (lf 3195245))) (node (node (node (lf 2483101701) (lf 17047249022) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 792718755695558664) (lf 1450033) (lf 1450033)) (node (lf 16040845521) (lf 8707691939896383438856) (lf 16040845521) (lf 16040845521)) (lf 17114783987)) (node (node (lf 1171471) (lf 131952334995540) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1130534357884059662) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 8781587017975575740452) (lf 6510338135) (lf 6510338135)) (lf 141304291786944)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 936839992360697894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577798375) (lf 8707800059272789360708) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 7046733833) (lf 7084369473998944649260) (lf 7046733833) (lf 7046733833)) (node (lf 1630403) (lf 1153059506470518852) (lf 1630403) (lf 1630403)) (lf 62129856946257) (lf 3309941))) (node (node (node (lf 1105927) (lf 878297596391964716) (lf 1105927) (lf 1105927)) (node (lf 105564995961004) (lf 1130537656016338952) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271053890756684) (lf 9445471633052583362572) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 17248985273)) (node (node (lf 82814444134824463330082835) (lf 10469572636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 1130531059751780372) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 7231952430489609371686) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 4362330141) (lf 13690830920) (lf 4362330141) (lf 4362330141)) (node (lf 12685058205) (lf 882802294390292528) (lf 12685058205) (lf 12685058205)) (lf 1925227) (lf 3178833)) (node (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 1098992668690514000) (lf 1630279) (lf 1630279)) (lf 111225898279995991998988336) (lf 3383707))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1130511268005314572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 9445471637450629873684) (lf 761931) (lf 761931)) (lf 1711438234930479164)) (node (node (lf 12147925125) (lf 10603986974) (lf 12147925125) (lf 12147925125)) (node (lf 1405158271937331252) (lf 1130533258909286422) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1990851) (lf 8560118009296671146032) (lf 1990851) (lf 1990851)) (lf 3473695)) (node (node (lf 99517413499013) (lf 16107044960) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 1107982275759226928) (lf 12953575583) (lf 12953575583)) (lf 132507057823949) (lf 3318163)) (node (node (lf 130304007577741) (lf 100061330079798) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532526851584983048) (lf 1099008061853302892) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 141303419347121) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 704579) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 698134917183275016) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852433461)) (node (node (lf 112710479093899) (lf 1144019869408149568) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 828747553117241358) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956932425629850) (lf 8560081973902582349860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8658083937)) (node (node (lf 12416360585) (lf 11677646894) (lf 12416360585) (lf 12416360585)) (node (lf 1548443) (lf 1130534359360454692) (lf 1548443) (lf 1548443)) (node (lf 15369543845) (lf 9445795912016963928112) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 7046750245) (lf 1080950779504295966) (lf 7046750245) (lf 7046750245)) (node (lf 141300197695665) (lf 1130512371275055172) (lf 141300197695665) (lf 141300197695665)) (lf 17114734831) (lf 3162479))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 882790748243132424) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065159878) (lf 7674737322161552801800) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16577781943)) (node (node (lf 1215997189164187654) (lf 131948912312355) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 65424633258023) (lf 747682760227078164) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054815) (lf 8781695104366632828964) (lf 6376054815) (lf 6376054815)) (lf 3260675)) (node (node (lf 990878240020267148) (lf 12214501430) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 1062940781927301158) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 8707800060372300988486) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 7046897673) (lf 918828887755554860) (lf 7046897673) (lf 7046897673)) (node (lf 46734412161093) (lf 1062958374113345606) (lf 46734412161093) (lf 46734412161093)) (lf 62129856913457) (lf 3309943))) (node (node (node (lf 4764803079) (lf 878307491996762156) (lf 4764803079) (lf 4764803079)) (node (lf 131954281685166) (lf 1153059502443986952) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 6789140487533087719438) (lf 5839167571) (lf 5839167571)) (lf 2105577)) (node (node (lf 14161207443) (lf 10469769244) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1098963531162615828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 9445561719338782097446) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 303139) (lf 13690896460) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 936845489918836784) (lf 4362592311) (lf 4362592311)) (lf 9224444023324234301610) (lf 3375445)) (node (node (lf 90671650296583557193433100) (lf 918833285130944564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504384708614) (lf 1153059507275825232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507192107217) (lf 3506559))) (node (node (node (lf 1122313) (lf 1144009973803499566) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 1130517865075179532) (lf 64325255864371) (lf 64325255864371)) (node (lf 680011) (lf 9076861015148939018260) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 47832447049751) (lf 98967589650476) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 747687708499165220) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 9076626843361478115376) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 1026919682631049378) (lf 8855148809891132719132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325175) (lf 882806692436803640) (lf 17114325175) (lf 17114325175)) (lf 1080994218402152620) (lf 3514795)) (node (node (lf 8707709976289488486564) (lf 1080969471201968192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 1153059509154873452) (lf 1679563) (lf 1679563)) (lf 132506789224625) (lf 13087703092))))) (node (node (node (node (node (lf 286725) (lf 12885450816) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 9372026958916594040896) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 6051171642093026263048) (lf 1679437) (lf 1679437)) (lf 9445818464107209818288)) (node (node (lf 11476770955) (lf 98966986031156) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 1071941932861472780) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 9445480645749396258838) (lf 2056413) (lf 2056413)) (lf 14093889002893308837950)) (node (node (lf 10671546503) (lf 11543412780) (lf 10671546503) (lf 10671546503)) (node (lf 1515701) (lf 828752501791981604) (lf 1515701) (lf 1515701)) (node (lf 7852564549) (lf 8560181059691454447664) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 88859811120685952352403462) (lf 918820090991411228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 1130517868027969592) (lf 4362543153) (lf 4362543153)) (lf 1957999) (lf 3309923))) (node (node (node (lf 1597579) (lf 1597536) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 1130484879457419272) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 7305703361494888349704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 112711552966797) (lf 112163272884296) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 1130512367651176462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321693) (lf 8560118002699601379364) (lf 6510321693) (lf 6510321693)) (lf 8657969249)) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 792724804284579878) (lf 2056383) (lf 2056383)) (node (lf 7047274567) (lf 8707908139066776682552) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 7046897703) (lf 1144001175227105310) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620231119024) (lf 1062957274601717828) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17114718439) (lf 3375473))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 1130517864806744072) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978770662473870) (lf 8707908112678497615880) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2105591)) (node (node (lf 11745222795) (lf 1144046259834699888) (lf 11745222795) (lf 11745222795)) (node (lf 93696104703966975552176150) (lf 1130504671472320532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338129) (lf 9445831934216913190948) (lf 6510338129) (lf 6510338129)) (lf 3449251)) (node (node (lf 2080563215) (lf 12885491776) (lf 2080563215) (lf 2080563215)) (node (lf 4094009373) (lf 1130537658029604902) (lf 4094009373) (lf 4094009373)) (node (lf 9076870068535266164902) (lf 9076861048134287851600) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 11611234443) (lf 95663954657326) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1130538759688732742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722695729) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1080958479508570156) (lf 9597689991) (lf 9597689991)) (node (lf 7717953587) (lf 747682759690207244) (lf 7717953587) (lf 7717953587)) (node (lf 12544200348022960848916) (lf 8560081961807954444302) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2089211)) (node (node (lf 29139004465157) (lf 98966650126366) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 747682760361295894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 9445777892120896274470) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 1368227) (lf 704596) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 1062946279485440048) (lf 4228309023) (lf 4228309023)) (lf 7584194605) (lf 3424599)) (node (node (lf 97318390292645) (lf 98962489638964) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 1130537662458789992) (lf 57729796874311) (lf 57729796874311)) (lf 141303419363537) (lf 13087506460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 131948912230472) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (lf 13651122103080490516530)) (node (node (lf 24740957888523) (lf 100066497560630) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 1153059502712422412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 6494001601647080685604) (lf 2056415) (lf 2056415)) (lf 9445881521099734106334)) (node (node (lf 819742003734659206) (lf 139649520484396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 1130512369127571492) (lf 516147) (lf 516147)) (node (lf 15638241477) (lf 8707908134668730171440) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 1035927981531652258) (lf 6715398556030482104350) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96718788228421268288241712) (lf 1130533261190987832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 110621361578709332567834670) (lf 3228009))) (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1130493675550572552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 7231952413996934955016) (lf 14027415751) (lf 14027415751)) (lf 65427854778423)) (node (node (lf 918828892453707914) (lf 1080976073842098252) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772796967) (lf 1062934733740933134) (lf 31339772796967) (lf 31339772796967)) (node (lf 761885) (lf 7674737337554715590692) (lf 761885) (lf 761885)) (lf 17249067201)) (node (node (lf 1302683) (lf 12080300084) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 882796796832153638) (lf 1400987) (lf 1400987)) (node (lf 7986798663) (lf 9445804923614265196600) (lf 7986798663) (lf 7986798663)) (lf 3522881)) (node (node (lf 7046832165) (lf 810742496564248620) (lf 7046832165) (lf 7046832165)) (node (lf 614467) (lf 1098986071620747332) (lf 614467) (lf 614467)) (lf 1974385) (lf 3178869))) (node (node (node (lf 13221666949) (lf 1080953531370700830) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 1130533257969762312) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 9445777875628221857800) (lf 62128917192781) (lf 62128917192781)) (lf 2023609)) (node (node (lf 11745353871) (lf 98966515908636) (lf 11745353871) (lf 11745353871)) (node (lf 105015777091751) (lf 936833944576983060) (lf 105015777091751) (lf 105015777091751)) (node (lf 843877) (lf 9002803832771928522790) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 999903581552459926) (lf 12885688384) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 1153059504457252902) (lf 12953559213) (lf 12953559213)) (node (lf 16175145191) (lf 9076897092324469669996) (lf 16175145191) (lf 16175145191)) (lf 3391821)) (node (node (lf 8633859947400709554314) (lf 7527091336166825705524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112163408068740) (lf 1062963871671484496) (lf 112163408068740) (lf 112163408068740)) (lf 70926084153393) (lf 3506557))) (node (node (node (lf 10134610055) (lf 810743601377476654) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 828747552983023628) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 9445804900524521013262) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 7852630109)) (node (node (lf 12147925139) (lf 112160789856286) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 1044920335768289302) (lf 3825655861) (lf 3825655861)) (node (lf 1990891) (lf 9445840942515679576102) (lf 1990891) (lf 1990891)) (lf 3490077)) (node (node (lf 3557138469) (lf 786518) (lf 3557138469) (lf 3557138469)) (node (lf 8523341855) (lf 1098975073886666779) (lf 8523341855) (lf 8523341855)) (lf 110016382146554406048989228) (lf 3440987)) (node (node (lf 97318390243469) (lf 7527136373262611120182) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 1153059508886437992) (lf 44535120437257) (lf 44535120437257)) (lf 132507057856721) (lf 11544059948)))) (node (node (node (node (lf 1335429) (lf 688195) (lf 1335429) (lf 1335429)) (node (lf 91277957880799342247591950) (lf 1144046255204073568) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 9445471630853560107016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157)) (node (node (lf 9887797121270128132100) (lf 105558753960000) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 1130494775464869902) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728667) (lf 9445480653445977653284) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054)) (node (node (lf 12416376969) (lf 11677532206) (lf 12416376969) (lf 12416376969)) (node (lf 1564861) (lf 1062939682415673380) (lf 1564861) (lf 1564861)) (node (lf 15906676901) (lf 9445777897618454413360) (lf 15906676901) (lf 15906676901)) (lf 3473719)) (node (node (lf 3288653861) (lf 7527091324072197799966) (lf 3288653861) (lf 3288653861)) (node (lf 106115557171377) (lf 1130538758749208632) (lf 106115557171377) (lf 106115557171377)) (lf 132507192090799) (lf 3244397))) (node (node (node (lf 4630585349) (lf 878288799225069596) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 1130500272620437512) (lf 3288719405) (lf 3288719405)) (node (lf 14966988943) (lf 9445561702846107680776) (lf 14966988943) (lf 14966988943)) (lf 16577880247)) (node (node (lf 25840603750411) (lf 131948912230467) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508519) (lf 1153059502846640142) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523620447) (lf 9002947946860493013028) (lf 8523620447) (lf 8523620447)) (lf 3187075)) (node (node (lf 1946329101) (lf 105565330604086) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 1130517866820010022) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 9445669822222513602628) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 3825606665) (lf 918828887084433452) (lf 3825606665) (lf 3825606665)) (node (lf 1663171) (lf 1130517868967493702) (lf 1663171) (lf 1663171)) (lf 62129856946225) (lf 3162487))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475564880044) (lf 1107970729612066824) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473473078755400) (lf 7674638245168773726220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 2007273)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1062934734143586324) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 7674674288259443916838) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 6509813789) (lf 786504) (lf 6509813789) (lf 6509813789)) (node (lf 12684992669) (lf 1130511270421233712) (lf 12684992669) (lf 12684992669)) (lf 7449976939) (lf 3211601)) (node (node (lf 59926672416805) (lf 9371765743541136310324) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 1130537660848177232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 111225898279994892218925104) (lf 3408255))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 891797947766325260) (lf 1482805) (lf 1482805)) (node (lf 761883) (lf 6494001592850987663380) (lf 761883) (lf 761883)) (lf 1711438234930348092)) (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 1130534358420930582) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 8707691961886615994416) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 125906229502117) (lf 17046683744) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 1130538758212337712) (lf 17114341567) (lf 17114341567)) (lf 132507057823917) (lf 3375457)) (node (node (lf 103915460010125) (lf 100062001168438) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 1130537662727225452) (lf 7181279307) (lf 7181279307)) (lf 132507057660081) (lf 13087653934)))) (node (node (node (node (lf 1335431) (lf 1597526) (lf 1335431) (lf 1335431)) (node (lf 131403519221931) (lf 1130480481410842632) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 8707610875103090622472) (lf 130306155323589) (lf 130306155323589)) (lf 13724904574675183108148)) (node (node (lf 112711552835723) (lf 1144019866924638272) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702322458773) (lf 1130504671069667342) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 9002803831672416895012) (lf 1810525) (lf 1810525)) (lf 8658083905)) (node (node (lf 1220745) (lf 11677728814) (lf 1220745) (lf 1220745)) (node (lf 2056381) (lf 1130537657895387172) (lf 2056381) (lf 2056381)) (node (lf 9003074085041038983332) (lf 9445804919216218685488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391803)) (node (node (lf 3825606695) (lf 918821191174160414) (lf 3825606695) (lf 3825606695)) (node (lf 869299194305118384) (lf 936856485035114564) (lf 869299194305118384) (lf 869299194305118384)) (lf 140203907735727) (lf 3211631))) (node (node (node (lf 9463472261) (lf 918841536836894748) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 1130511267736879112) (lf 7583703087) (lf 7583703087)) (node (lf 999913480043151502) (lf 8560181037701221892104) (lf 999913480043151502) (lf 999913480043151502)) (lf 1144050111280365750)) (node (node (lf 1215997190170861574) (lf 131952334995552) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 65424633159703) (lf 1130494775867523092) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 9445777891021384646692) (lf 8523603999) (lf 8523603999)) (lf 3293443)) (node (node (lf 990895282651873428) (lf 12214517814) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532541) (lf 1130533259983028262) (lf 532541) (lf 532541)) (node (lf 16040911015) (lf 9445669823322025230406) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 10920724719606016802824) (lf 918828888426643500) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 55531042086981) (lf 1130533262130511942) (lf 55531042086981) (lf 55531042086981)) (lf 70926084202545) (lf 3449251))) (node (node (node (lf 1543626759) (lf 918828887084204067) (lf 1543626759) (lf 1543626759)) (node (lf 131954281685164) (lf 1130481581190922252) (lf 131954281685164) (lf 131954281685164)) (node (lf 5839151123) (lf 7674584203072756809742) (lf 5839151123) (lf 5839151123)) (lf 17248886969)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1130537656821645332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 9445615762534310641702) (lf 1925349) (lf 1925349)) (lf 3326223)) (node (node (lf 319523) (lf 13690912844) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 1130517867491098672) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 3391829)) (node (node (lf 90673421238059478307651620) (lf 98961818452020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126457193447558) (lf 1062977065811017832) (lf 126457193447558) (lf 126457193447558)) (lf 132507192107185) (lf 3539327))) (node (node (node (lf 1188989884648439812) (lf 1144021519413788718) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 1044920335097200652) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765570287955020955674) (lf 9445795896623801139220) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 70927023792239)) (node (node (lf 10256632915856606773254) (lf 100067101294636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 1130494776941264932) (lf 12953526455) (lf 12953526455)) (node (lf 7852597349) (lf 9445561724836340236336) (lf 7852597349) (lf 7852597349)) (lf 3457321)) (node (node (lf 1026915284114751620) (lf 7084324429206577840156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819226783) (lf 1130511270958104632) (lf 12819226783) (lf 12819226783)) (lf 8855504637150434525356) (lf 3162467)) (node (node (lf 8707709976289488486540) (lf 918839882737614912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 1153059509289091182) (lf 15772262603) (lf 15772262603)) (lf 141303419117745) (lf 12215148598))))) (node (node (node (node (node (lf 90119) (lf 13087801408) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 1080976068271767624) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 6493893499862860808200) (lf 44535388921925) (lf 44535388921925)) (lf 9445818463007429755056)) (node (node (lf 11476787339) (lf 1080962877555081268) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 1130534357749841932) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 6789194535126662774806) (lf 1810587) (lf 1810587)) (lf 14093889002892771967038)) (node (node (lf 12282224791) (lf 11543429164) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 1130504672546062372) (lf 1581241) (lf 1581241)) (node (lf 6778560549) (lf 8560226095687728234544) (lf 6778560549) (lf 6778560549)) (lf 3506477)) (node (node (lf 100617059360903) (lf 7084324430306089467934) (lf 100617059360903) (lf 100617059360903)) (node (lf 70922862534705) (lf 1044936279022436408) (lf 70922862534705) (lf 70922862534705)) (lf 69826572574767) (lf 3342691))) (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 698140414741495816) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 8560081958509419560968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975260759)) (node (node (lf 774704907278172292) (lf 131954482479176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857884217955877012) (lf 1130517865209397262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761941) (lf 8707691955289546227748) (lf 761941) (lf 761941)) (lf 8657969217)) (node (node (lf 253979) (lf 12080185396) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 1130500274633703462) (lf 1466539) (lf 1466539)) (node (lf 7047274535) (lf 9445777902016500924472) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 7046750217) (lf 1080950779504410654) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620096901296) (lf 1130533261996294212) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 140203773452463) (lf 3457393))) (node (node (node (lf 11074117765) (lf 878297595452440606) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1044920334828765192) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 8781695088973470040072) (lf 1712209) (lf 1712209)) (lf 17249001657)) (node (node (lf 96217938911367) (lf 86871887822876) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 882790749048438804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8657838175) (lf 6789194543922755797030) (lf 8657838175) (lf 8657838175)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 112163071557696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499757) (lf 1107976778201088038) (lf 499757) (lf 499757)) (node (lf 1908841) (lf 9445795929609149972560) (lf 1908841) (lf 1908841)) (lf 3375433)) (node (node (lf 15772000427) (lf 1080959575597318190) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 1153059506604736582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 70926084186193) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1080971124496269356) (lf 10134560903) (lf 10134560903)) (node (lf 7717969971) (lf 1130494775330652172) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879316) (lf 9445525677347623534606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056435)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 792718756635082774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 9076861025044543668262) (lf 1990887) (lf 1990887)) (lf 3375389)) (node (node (lf 1400995) (lf 786516) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 1130533260654116912) (lf 8523341879) (lf 8523341879)) (lf 62129722466349) (lf 3490135)) (node (node (lf 97318390292621) (lf 1144013269855010868) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 1108013062084804712) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363505) (lf 10940039198)))) (node (node (node (node (lf 1106053) (lf 13691543628) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 131948912312392) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 6789140484234552836104) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275)) (node (node (lf 24740957888517) (lf 100066497658934) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025196665124454420) (lf 1130485979371716622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826971) (lf 6789149506826970382372) (lf 1826971) (lf 1826971)) (lf 9445881521099734106302)) (node (node (lf 10134659209) (lf 98967723868206) (lf 10134659209) (lf 10134659209)) (node (lf 516139) (lf 1130517866685792292) (lf 516139) (lf 516139)) (node (lf 15638241445) (lf 8781695110963702595632) (lf 15638241445) (lf 15638241445)) (lf 3424565)) (node (node (lf 1035923583015338118) (lf 783713203023888414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115691389105) (lf 1071957876786708536) (lf 106115691389105) (lf 106115691389105)) (lf 13503521126143666995246) (lf 3309929))) (node (node (node (lf 872488965) (lf 17046986878) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651726) (lf 747682759421771784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730823) (lf 7305739390291907379208) (lf 16040730823) (lf 16040730823)) (lf 13798732086116386390070)) (node (node (lf 7527046286980775231620) (lf 1144026466477916236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772796951) (lf 1130533258372415502) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832738461) (lf 8560226089090658467876) (lf 14832738461) (lf 14832738461)) (lf 141304358904001)) (node (node (lf 1269907) (lf 12080382004) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 1130511269750145062) (lf 2056363) (lf 2056363)) (node (lf 6912794663) (lf 7674737355146901635140) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 3825508361) (lf 810742497369554988) (lf 3825508361) (lf 3825508361)) (node (lf 680003) (lf 1130537660042870852) (lf 680003) (lf 680003)) (lf 62129856946281) (lf 3195253))) (node (node (node (lf 13221798021) (lf 1144003926154002462) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 1071941932593037320) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 9076861008551869251592) (lf 62128917192777) (lf 62128917192777)) (lf 17248985321)) (node (node (lf 783713206178758790) (lf 100066027552796) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 1130517865612050452) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 9076590809066900946982) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 999903581552459918) (lf 131954281152576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 828759098861748272) (lf 12953559197) (lf 12953559197)) (node (lf 16175145189) (lf 9445831973799331790956) (lf 16175145189) (lf 16175145189)) (lf 3457357)) (node (node (lf 1417261) (lf 819754093999734836) (lf 1417261) (lf 1417261)) (node (lf 1026932878448541828) (lf 1130533262801600592) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454063665) (lf 3539325))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 1130504670935449612) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 6493992585651732906004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7852630077)) (node (node (lf 10537312389) (lf 10603888670) (lf 10537312389) (lf 10537312389)) (node (lf 4362543159) (lf 1130531059885998102) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 7231952435987167510576) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 6778363941) (lf 16107044950) (lf 6778363941) (lf 6778363941)) (node (lf 12953575607) (lf 1098975076504469552) (lf 12953575607) (lf 12953575607)) (lf 132507057873101) (lf 3473755)) (node (node (lf 130304007577765) (lf 864791190456238134) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 1071986464089030764) (lf 57729259970569) (lf 57729259970569)) (lf 132507057856689) (lf 11543273516)))) (node (node (node (node (lf 1597573) (lf 1597524) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 138002668584987) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 6494001586253917896712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852679253)) (node (node (lf 9887797121271134789636) (lf 105564055797824) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716973625493) (lf 792718756098211854) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 6789194542823244169252) (lf 2056395) (lf 2056395)) (lf 2105473)) (node (node (lf 1237129) (lf 112161863598126) (lf 1237129) (lf 1237129)) (node (lf 1548467) (lf 1130533259848810532) (lf 1548467) (lf 1548467)) (node (lf 16443547845) (lf 8781713125362212110384) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 3825524773) (lf 819742000042917918) (lf 3825524773) (lf 3825524773)) (node (lf 141300197728441) (lf 1153059505665212472) (lf 141300197728441) (lf 141300197728441)) (lf 16175194343) (lf 3309933))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 828747552714588168) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 7674728314962298044424) (lf 16040730767) (lf 16040730767)) (lf 17114783975)) (node (node (lf 25840603750407) (lf 131954482479190) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508503) (lf 738675560972320788) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338079) (lf 9076734923155465437220) (lf 6510338079) (lf 6510338079)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 12214403126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 1044926383417786406) (lf 4362575925) (lf 4362575925)) (node (lf 15638257831) (lf 9076861041537218084932) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 7046897713) (lf 1144008871808401452) (lf 7046897713) (lf 7046897713)) (node (lf 1728707) (lf 1044943975603830854) (lf 1728707) (lf 1728707)) (lf 70926084202601) (lf 3252619))) (node (node (node (lf 1543577607) (lf 878300894926897196) (lf 1543577607) (lf 1543577607)) (node (lf 131953275027628) (lf 1130538755527983112) (lf 131953275027628) (lf 131953275027628)) (node (lf 16174948557) (lf 8707655913298387664908) (lf 16174948557) (lf 16174948557)) (lf 16443580601)) (node (node (lf 14161191059) (lf 10469670940) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 1130533258775068692) (lf 135801968418967) (lf 135801968418967)) (node (lf 843811) (lf 8560118003799113007142) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 6510092319) (lf 16107044936) (lf 6510092319) (lf 6510092319)) (node (lf 864795044384964764) (lf 891809493645049904) (lf 864795044384964764) (lf 864795044384964764)) (lf 16040960235) (lf 3244369)) (node (node (lf 59926672416781) (lf 864790090944610356) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 1130538760359821392) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507192107241) (lf 3441023))) (node (node (node (lf 13356032135) (lf 95668451049518) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 1130512367516958732) (lf 31339638579237) (lf 31339638579237)) (node (lf 778315) (lf 6789194534027151147028) (lf 778315) (lf 778315)) (lf 1711438234393477180)) (node (node (lf 1237015) (lf 139648580960286) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1107970730551590934) (lf 12416639157) (lf 12416639157)) (node (lf 8929278100447367282850) (lf 8781478938181588418608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 125905692565637) (lf 139654083887216) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 1153018272033013808) (lf 12819292335) (lf 12819292335)) (lf 132507057627309) (lf 3408225)) (node (node (lf 130303739076749) (lf 1080963973643829302) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1108015261108060268) (lf 5167996939) (lf 5167996939)) (lf 141303419314385) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 786467) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 698136016694919176) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 9445480638052814864392) (lf 114912724033677) (lf 114912724033677)) (lf 16443662517)) (node (node (lf 95118293049477) (lf 1144021520621748288) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 882790748645785614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 9076590807967389319204) (lf 6510321749) (lf 6510321749)) (lf 70927023743073)) (node (node (lf 1515669) (lf 131953073193006) (lf 1515669) (lf 1515669)) (node (lf 1564851) (lf 1107975678689460260) (lf 1564851) (lf 1564851)) (node (lf 1892455) (lf 8560172056890246201400) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 3288653833) (lf 9371864810638310735902) (lf 3288653833) (lf 3288653833)) (node (lf 9445602264933595545776) (lf 1130517868833275972) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16175194287) (lf 3244399))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446959) (lf 891797947497889800) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071971074081079438) (lf 8560226073697495678984) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17249001717)) (node (node (lf 9961448981879698046982) (lf 131954482479200) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 792718756500865044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2089183) (lf 9003074047650059616292) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 990895282651873420) (lf 12214599734) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1071947981182058534) (lf 4094074925) (lf 4094074925)) (node (lf 16577781959) (lf 9076861042636729712710) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 1071965573368102982) (lf 46734412128261) (lf 46734412128261)) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 698139315498287116) (lf 1466419) (lf 1466419)) (node (lf 133055068520594) (lf 8560027918612425900046) (lf 133055068520594) (lf 133055068520594)) (lf 2105529)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1107970730417373204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 8560226090190170095654) (lf 1990885) (lf 1990885)) (lf 3391763)) (node (node (lf 352291) (lf 13690994764) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 1044931880975925296) (lf 4362592287) (lf 4362592287)) (lf 7315742797) (lf 3424597)) (node (node (lf 90673421184014633310388236) (lf 98962489540660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 1130533264412213352) (lf 44535120453701) (lf 44535120453701)) (lf 141303419363561) (lf 131954482479139))) (node (node (node (lf 9195012228) (lf 819754099167117364) (lf 9195012228) (lf 9195012228)) (node (lf 64324987412501) (lf 1130531059214909452) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 6493992586751244533782) (lf 1827037) (lf 1827037)) (lf 69826975227999)) (node (node (lf 10256777044238822162438) (lf 105564659515436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515703) (lf 792723704772952100) (lf 1515703) (lf 1515703)) (node (lf 7047258181) (lf 7674728336952530599984) (lf 7047258181) (lf 7047258181)) (lf 3375405)) (node (node (lf 1026919682161262724) (lf 7527046286976412385308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325167) (lf 891813891691561016) (lf 17114325167) (lf 17114325167)) (lf 1080994218401956012) (lf 3195235)) (node (node (lf 8707709974640019669132) (lf 1144019866924793920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130538762775740532) (lf 13758980235) (lf 13758980235)) (lf 9445818464107210014928) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p25069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad472644438caa32d41428cad0c9232dc29683ab0886324403182b502ba192465b8655196a182c282861d0f621eb43d087bf0f061be43da84d9030a39343178553040232cc33d85e30b55110e7248e27087f10fc245844285e732bc32d8cb9070e06746488537195e192465b8655196a182c0b281911ca60aac638828505e6187465587198a1a376a30ec50508c21872179ccaf0caa32d47298c71050a1ebc3e0871905e51a3e65a8ca313ba32bc1f18cab1c5a31c41528285036a32640d18c91197232dc6578b0f1c4e36b4659821f0cfa1a3c49943db8f421d041ed4e5f81761b5e3df86d68f3f1edc3cf4e5583ae140c2098e4a9c5b143471640bd828a02f238dc7d30e360c4a4eeccaf1caa27743308077192201ac6088e5d8346328a72dc7331c81395e0188e5700f9396628485570bae15f2266c4cd07ad395e36887270e8a0f561d583d481ff11a415b80fe9cab32bc6d489dc996305946c849dd996230446578661022e2772729c03f00fd27766408cad1946192432a811d196e32d41528c7108d20a144ee4e3987620f423ddc3d70e6702ec36d873e89a31ccc3e080631c71133e26884cf099a11a41ec82b70e861eec3184e518402163a727c3fb0881393632d86490caa32e465b8cb50cfa182c3174e4b8aaa15b26abc5551aad05360a68dfc9c9308846d64e4789d213ac0154e45876614cc1ee4e439966390629583d69c7f18cc27b4cb1995e32c47178509034606d46488c991c7b14dc2f785508eff1f043bf84d88f771dcc3dd473782ca064235fc6bf0e6d38a63df87b4996338a46584e3b9bc201f271cc73d1bd138de2ab857c9c6b0b440c84e33875200d41e34e2d876238b2718c1cb066537866f087329c5f19846514e2d809a0f42715c5371b6138a632d8655197219ac65a4e27844636b2712c3810986106a3bec00f003e1df20f3c1f103ce0cca711c7430a961dcc3c74e219ba21e2207fc3d91c3603fa70fc5171bb538761d8877c9c370aa43a043d98a5a11a41ec4e198a7e0b9603583dc85c70b8c18f82e49c2f00f46fd46db8f6e1b6a154c7a10dc90a9615483170549364603b8d909c2b12fc2cd868c9b330dfc6cc4e13803202aa6d7c6391b5d384629184fd0c16152c3c487bf0f6a18ba707c163008e05e22c1c3fb087915fe2c184dd0afd38360f08e0b8f961c163d487049c13070410b4e078106029a702c0c30055380e2c2843a9c030ddc16e4dff891a10f26b0cd61042d37f604180ce9bf7020c0554dd78626375c3e140db825a036c24d4df988fe120c21d414d89820532397c7dd0e4b0c4c397872485870b0c6fbc7d70e271ef4389414f86fa053a09fc12b027d1a2e3458df586e216aa6f9c083015137c6098812b015107160b381c5005537be09a88da9bdb0dc41ce4deb803a13da6f4c52f07af0eac1eb4de784d20cca6f2c1650a7a13da6f1c53d00d2063a6f0c7c10d9d1c363db870c95bb2e4c1408adc9bbf118c3e4875f8f7a1d7a6eec5a9019e10f26edc3b100860f426ecc94f11ba054c47a460f89ee199c307849a9baf1f4c38d4dd586ba0e326e9c4a30ce10f161d483c49ba31efc39d4dcf890e12642114dcd80d610f26e5c06f1b8d37261a186729b8f01dc21e4dc5875213fc1f583c49b870fec21140b189860e0434940ad815a00440584d6386f2358a239c3470ad619da20dc12d0299105e20b84730835285624f84ca94070dd43494a01942a280c34c8a00942b1a9c34e8a149b83100433484bf0b421a4c190855a874f058c0208519053205fa1d2c3a7062a0e9235cc04d07991ade00686b90d6d36fe6ad87749b03092c6c04dbd86fe1a526ddc50f0aa136e60b2818e9b6305946d84db787660f726dac2211b6705942a1818e9b630b3c0c84daf86f636226d6c1650a6e063a6d5c271066536a61d9853507b91a563328694956705940c547b38762058c027802a8f371efc3cd46bf8d7e1eca558cab31562126a6d3c51b009e0f3a37bc7730e6d1b0e36186f6811304c40444da5843e086c1994da3886210bc1174da1890a0cca0c9c665032614f42a086949b3f05940c94d9d819a08ba6cdc1c3045d053e260812d019a053a6c6c12b1b19366633284bf0b521a4a6cbc1650a86064a6cac7350dab1edc36a4d8b8256362a371c7a10dc51e563db87949b271f043994d918a8606426c7c7950f6e1cd23b0c7d30ec11c063e387008ecf1dec3b346c58d8a1d926c6c4af1b170d3c09f46ed895e1bb26abc4d91aae1cc26c4c6650d1d361e39987c10f151e962ab857a8ba71e942e94d858e1e1ef43e447d1838608b23d2c7d10fa61e923d3c5d30d8f1b1c3d34d71868a35c26c1cd5b0f8536061a6839c9ab30c046ac4d7f82ce05a41994d7d838607f26b3c35b1acd35ee6b5838c81b7036c0a64d79876a0edc24d4d7788b6119a6bac45b08dd35ce051817303fd35c625685650ced35be1348d6d83860d441994d6b8f8a1caa6b4c35301e204f26b3c2610585359625686749ac704b4083814c8efb145c1e8472d8fba0e34365c6cb0e591ad635a877d09b1358634387d90e171ea438547098fa61c226afc0d500553576096814e8f8b1f1c3e246ef8fa61bba37ac7db0ef61bd26adc7d30fa135661a5839c9aaf1efc3be46ed825602941aa813e8d931b24376413d825604f26aac55b065a126a6a9c4010875) (q (ReplayFast.packedGroup 6 0x48408b8d2919160a0409a805d01a2003273fc14511d939f62fd85509cf701a46c84e798a3605f273bc0690f2539d60f6817c9ce701040bc4d51830239c46358e731a92196c6a881211a52045c64582e30712051415989351b2e239a739c121034a34a2738c06500fe01046608e711a92320467381971cdd39c60d88e6f824234a2736c04300fd39ae07883531b8712bc09e442b822e106a212c425090610aa6cfcdc307f611fc21d4229845214f46cf46e384521b8a07ec0d101f939a617d839c9ccf080465b4e65806e10347304e638e0a1b82730c4510eaa1d4c6c98dd109991cce02f8cb904121cca72ec269053d395e2a08db88397072c27b4e5581ba00aa726c78b0a95392671183d69c87123c24c843c9c8313942bc40bd80ba02f271ac7ab081a32ea717cd870a9538ae1b983a29b2b140c040803703ae02546ca83c49c3712bc6d34e198816371270acdc5197732ec2284de98072020420680929bc70dec1994ddb89f6170c2a540f981f21ada3d5c0370f5536ee28283c69b63167c6dc4da7869e04f26cbc3730291364601e807e9b030acc4734d6f84de03723c0c781194a323c0d08c969acf12bc09d4d55844632da65dc7570e69324e3c4854a8fa701ac6d443ff87fe02223e3cb0b161a126a3e0c4c10295133626683c48f7b14242eb85508f6f14ec6db45bf8b9e16fc65d47ab881a37123d4c489092210f23c3c37705bd1e163ea87c51ae11e063c08c9b033a324a3c0c1a5036e32323bdc2230dc714f46dc40e989820e046ae400d81d21b8c0064779898235723b9c64f0749133e03084ce832705940c947718cd23552372c3b10dc90f4629883d08edf16d472a43d987560f620b8c15b02e104de092813687830ea41e043c387520f0a1e4c3a907911db61758d66828f049c0a3418582ba061238fc77b0e3d1d463bd87788e4f1dec3a846c18e4e1b0236ec7270db91b4639386d087f31dcc1fc46bd8ee61af23a1c7730e851d3e3d4874e8dfb1ea437e40d38f7a034a387c7bd0e1d1c763e3871c8dbf1f1c36f46bb8f8e1aea3a6c7c70e991c863e987208e231f4c38847578f6e1d5a369c7c10da518363d5860c89b31e1c26c476b8f0a13623b4c78109b111f63b6847c8e971dbc23e47218ed211f238fc77108f91c763b5847c87f31d2c1fc43138e3e0c4a370c72106251b7e38e831281a71b8406946bb8dbe034a006c6bb00191af635e800c8d831b040064d6589da15ea65cc05f1c8132de0b28de2996b199470a406380c637a235cc3b10d7132ce1b88d80940719945014caf80e636c2349c5371b75037609780dc8c27199c30941cd82ce0732346c6650d191a4633286908ab71994349418d82ca063209cc12b027104ee095813a828304ac0a0417f82c605fa0bdc16302f505f60b1817c879b0ec41e6445f8cd2156a139c16904e50ede1db845e82f3058c0bc414b825a052a0a8c12d02a105260968148995b0d246b243cf87620f3a1e5c3b10795328e0398e2a990301bc72440b18cca02c262ec0771b2d27ce1d88da68dcb107c1e7418f864e0c8416f40ff805613a40c740318062045c07f43dd820200aa172c2fd04b503fe1ee8ca300621b9464082e501fe018402e8cad18ba150c4f98cab80d20594110818e9933120c2204c918b3e180a372c3dd0dc931c62d7854a8e4711f418987230ee11b963728c9081ff03fc1eec121006103fe172803101fe01ac1d98ca3034a0f746484c1187663862587c3771add1b963728ca28e471dec39147b180d218ba37dc7270df503fe07f811d0061024e09a80928f430fec213419182860f5c70d80fc81ff00c40908ca305ca32b407f83e11956064401880430e8301a403f4191834a324207fc03101fe045c64040ff994631c4656803101a203fc65b86e5192201a40c88b0e8dcb06941724191995a15040c840ff875603fa0c8c1650322063c15582210f6231743a081450f421b9407e4b0f99460b944f9c1b719311e0e15b846913e500c61728c110376328c018805b0f0632b2018c2e51822069c64880310f7301dc3c9c5431b6d062e10080ba80630b946088cad07d2069c64881650376328c3c98c990f720b3c0398111031631c43d880310e7527760b282d10a8206323dcc7b91901263626083fb08751efe0b28191031e0b2c6d247b998220b940dd8ca30f72047c63847b9982232b401887bf0f7232da3dfc2e518220fa42348e568f730b9460883e9034e32440b281bb19461e4c64c82d10a8206343d8873b8e761efc366807c8c5f059431743dd8a860f723aec7c70eb91ed623083c787520f1a3d8c2231c851ebe29283d68d1f059434747ad818a00aa3c9cc1103720b923c1c0590f060594648476588fa1d943de876c8f07016402b8c9119021a3e1678d908c5f150471a45538aae15e2172ccaf0cc20b921edc0751b510bce0a2820f13190b961798caf0a6a0ecc1728c1107b6397464843db85e632bc29a83b300ee0f72179ccaf05e638ba1e8c5e30aa10bce17983d1182201a4648806719020acc656852f00a60eac65786490caa32dc65a84690c1618c41ed87b887a30bcc007801f195a277465783e3195614341e844438f821e4a179ccaf0cc2328c6568caf0c92196c32a8cb7196a14b4305868f18220bcc64c8e5318e20a1438c8cab0c3a1eb43df87b5088614dc2988c911966) (ReplayFast.packedGroup 6 0x255425e836d02aa1a7c48a88d30b0e1bb434389530fb211342b187a69d2b32cc48a83a50d2e12f41b685870d0e1f543e2895502aa3a5474b8e990ac6254a74cc955069a0e7418f83a50d2e128c6e986770c2a0d0c74989269d2f161c4c2844d0ac608f42e94e9582aa1bb44694e9381e20a8a748c34d049634da72fce5f1d1f1ac44ab4e8d83060b02740c2511ce31ac4737c3070749397e18383a504a2255a72dc06f005538762c385d29b771c2c38a4db58f9a36963a884ca8ba7174c3434d5f84c2060c3708d518e16084a69fc62b04c234fa6a6cd850519352e19381fa9a93360c33a471f8e3e1f6a6a2c75f08c534fe39786889a6f0dc41d14d2986e208ba68cc62b0d09339e13e871a9983098438d4c8b8ece1f6a63dc04b02f131ae1b681470d0a03dc31282e098b3143c0bd4c4f82f605e426d800f1b712fe61b782fb07411efe020817c8f6b01b46af472388b61c8a114c06f045101561b182170e161b82008c4611b75003602a80110dc6003467346e380de1b8a006c00d189e068c0d38da48ab31c6c37f81e08a3717842a840d381a60c4a26ec04702f90f5638d87c30ce50b2e28c817a80ab003462782cb1a5201540d18ce685cb14c42a842cd8a1a1542165c6611a920154673800d034e313a14ec51b0f7d03e602587b480ab03e46a48e91001a313c02a81b51a310956007817e81f3003462780550372346205ec04b0a320a740bf4055802214f4635800d189e2fe45fb82231b72063400c800f00aa178c6a481bb036634a466082cd05963a5419981e5017315640e640558022088c29e818d001a313c02a84dd0b5612fc1bd8691017235242878cc1035e0b9469440b98022088c29e8db9001e06340068c4f17f22fdc0dd81b31a523304165839b1d2a39c412a40558022088c29e8db900e601dc007818d001a313c5fc8bf700aa35240dd81b31a52330416682cb1d01015669f83ab191600346278055017a0b9469481af19823a3c62c802f010201f436786cd1ba21b5c1eb83d50172135c07c40bd801a313c1f180bd0aa11efe0278e388dcb1434372474f809a3872372c0490dc91d2e20c874f0e951ed628783fd852e05fa167c5070789087e1fe845e832314d42a8418b84d20b8205ec50d1a6d00466a5800d189e02f4016818b1a9200440c88c590092011c0228d37198231ec0cc81ab0a0e339c68c8c8118d6015403e86cf1b260f1c2308e8c8023003c0098011001a313c10f8d190f6a34dc1f682cf0bf635123dac00d189e1ecc3308cc1035e34a2167c00d189e0f8c69f85350cc21544694850f035e330210fc00d043e313a0c8c18b1a92003462781911a32087e0da8e908323062c6a4802d001e00346278e93001a313c6408dad18d6080402a808100fa397c366418b805a003c008800d189e069c29081bb037206cc6738d291a323304027804b008e34dc63d8c5907de062c69f805b0322322c1678ab30402088463580811cb506460068c4f00b6034410f8c6b04422acc06782ab0321062e27f800d189e0fbc0d98cc1037234640dd8d29034e339c5fc8bf71b6a150c63587bf00aa07ac14a807d02f61b3c28c8d930f6a353205ecd4b001a313c5fc8bf7017a31640c58e6f198235446a481a7037606e41f48ce71a52346474b8d3e9aa339bc660800d189e2fe45fb86611a5206d40d18d1919ce354434980770bf634fc1f38d449cdf003462781b3035e36967488d4883170034627802f17f22fdc6d28d3f1cde31ac02a807d0d9e1b3436986d7031635240d381bb037206cc6738d291a32330474bc0770a861efc74ac1eb052a05e20c5c00d189e020402a8e95198206646738077031636b274ac535001a313c0178bf917ee143c0be81cf012a10141e78d37081a35142a885fb1a32067c67380771aa139be0068c4f1b6a35247378d1919023a4e67381a31d2319846944db580e2003462781a70372339c6da8d189b4b00346d28c4e9d0305fc0be82951ce307941994e6f801a313c5fc8bf7033e06ac6738cc100de354210fc02f043d3696295805b005e07c639d83d6817b352c0068c4f17f22fdc6d28cc1036606640d581af006635246738d191a52320429b8c6b017a07c43df80771a7e087c0068c4f07ce0f8c738421f80aa39ba05ec00d189e3694660819919ce06ac68c81b31a92320463581af1a52328c64580bd028a3a0410f8149001a313c0d98d490a1a34dc0d78d290332339c470816d11ca0bdc6588d3f07c623aa05ec5371d0202f417f87369d0314dc0c682fb04a502f66a58c8118d601dc69f800d189e328c6458537040239f46a283e719721cfc36d80bc9b4b00346278e8f1a52369467381a7033e3a02747c00d189e06d40dd8e819a3235240f68e849b4b00346278bf917ee369468c81b90cc235226d2ce8103da05f470784db09ba0a443df8da5003206340e682cd066539be39d8cb8801b00347374e81852a3a02743c75708a100360068d191d0e06746734e8d8caa3532743c00d1a323a1c0db8d489d1714640bf4e87801a34645fc8bf71d0e06a46604e8986a235f2743c04100d23542742c50f02f93a0e09a88c89d0307d40bc4e719a8a34dc28686e49aa314dc28787371b7205fc587817c82b7146c0bf405d8e5e1a0a006ce7118d63544673806900fe00f462c8081008233040ad8e6d1a6e0ea4016811d18f6))) (q (ReplayFast.packedGroup 6 0xfc2148ba915b2104c5584ef19de2013c0218a2a9de328ec0208b089b5b2e642188eee90bf217c6d68ef11de52c2e58483e316153bce5158eeb037236e429b8b109de336b442f8eeb035606b46dc8537148d36b642f8ef114c206b40ca8a7d1b5a2992778c4870932214c021842906360cb40fe885f1d56010c778886516113bc602181ad032a240c2098ba11b5a2cb2558c13512fd217e2438499026204bc3d9842910a6010418d832d03fa217c50d819f14ca36e429b81b914f9217e0eb885f10cb104c481485f9476067c5968db90a6e06e45d0485386360cb40fe886110ca0c6c19681fd025e0c8c098885f10a608b40b2802b1d561fc2429ceab10a503fe0b280fe90a7214c4338499025e123c0988ab102ca00ac760c3b308893aae7608eab15013b060e981d716292ac65588209040a2cfa558c499091e121c24a8a93040e2ac2433c131025a033a42fc86506360cb40fe8499025e0c8c2438131025a2d945348b6915fe217c0ec8429076200ac0b2822d164a214c10780cf152d219618d832d03fa12640978487026221945b28a6910ce2bfc42f842708520ec40158165164a13ac271819b0a362d7a42fcaff03b204bc098885f08262d4c1d8802b1d2f138c1e7486786360cb40fe886090cb0c6c19681fd1d2e3bd41918ec104563b0424c812f090e04c477981d710a608f44308edb10ce00ac43285e1084e3bc2433c499091e0ecc43385e108792186097813110c13bd674b831b065a07f47608499090e10dc2138ef11de729940ca81a114c23a1453e4ef1825e04c40eb885f1dde103c3d98b33032a00c2430c17d02c61384015485f825e04c442f886100553bbe777840f081629c2777ca7908262e72775ceeb032a06ac5174eeb95f6067c5154edb9db606b40d08afa9db72c440ca8b369d2f0c6c19681fd1d8204bc0988b3b1d2e00ac0b18eda9d2f0c6c19681fd1d822cec74b8edb832a2c52760c499025e121c098816500560ec427084291d822a0476d817d16293b6e1d88ba509c214f40e98861081a2f340d6851b17b93b062438499076210a476081d510c23bac76d8eed835a29f276dc48709320ec421481d510c23bac538840b1db629e2775c1d50762104c2078b9d035a2e8476dc5e10ac6219a760c4e107623b040eb8861082605f45844ec182fa2982429c12f0262214c428802a9d5707545304e9789c205f22b9c29902f515be2b7857309ed3a3e0b38165045527fe1d883b508411d3e25984b513fd0c2e1bc81070291042e1bc810b0291078e1fd84210a2e1d3c71c80a10281077e0f1830b03bd393e22b8e4e9c6f23440aa88e89b1b34c461f83e31a71348e2ed8e3691d708e42c38d168dff1bfc4758eab128933063288d1a941712fc34849f781e20a923d3c339046e1e9a4efc5110af613b431149c586a63b6a4a9c0711b6d11ce2508db508e524de11a87a783820782381c59d06fe156a37fc7a711d6348c74b834f060e1bfc74783a48dff240411981270e06022c09c8d8d01e2277c493836903820cfc0b686ff1416281c2b5861b03ba382c76046ff82da0cfc119893712a61bfc2b581dc8e071c0c4e249f58e1208424e2c12713be0da41a3813d095e04e418389c5124e255c3588ee5063e3a4c14f862109b927164ef81c1046605b40ed86ff0e0a24dc3e58a0b140e186c7604703824e037c07889c5124e277c19f81c10e05277e4ab824f12291c0e119830713ea05b41ac830d03b60e8438186b10e1e277c50549f5846605b40ed86ff0e061c1438787cb126e282c24f89df04c227dc5fc86971d65277e30d828e926f1ac45fc8cc1126d27161198a0f13be093c358833f138a2fe40e089f50dc309840c182ed0dc13ba62a0818c9d87022c09c4d2391d61e9c74b834f0b5a049c183895512021a942518565068e19dc3e187cb0e0a3ba448a836904720704761871b03ba022c09c8d8d01e211642bf8953124e113413b8d229dd325542518901068e159435286770f961c141838e97069e16b41b883a1073a08cc77481e3011604e46c680ef01e211644a98179089a00c2774c90102d605b449380f11dcf19441524707860e1c1a37ac4bd06da18ac37a4ee586963b32771c06f1565119e23387c89dc30db425e86869dbf1c3c1454edd8806022276dc0f10271174e2b1844d0ba53b6628a817c9daf12a433b4ed583821562769c34b07413b466fb86888deb03ec34486f5028d3b1e0458ec69d9f1c6c37f81dc9d9b0c0c1d04ecb8a2a05ea74dc6390d211b861b2812706261b84389870b1d3536161a78bf888ef36141454419883211dc2654ec9848605b40ee831105153b1e06f81388e0f0d3c1d046c98e0e1b2409b4ec586e2093c1d14ec3838208e40f04ec18ad612a433c4ebf895211ca6a6c61b1a993af6355859d1b5d3aee1c6830d0519119e3af84669c03061c7004eb98aea15c427b4eb786c21a1275ac2f11ba939a61b78e689d670d0c30d86748f4f1e9c4754eb185e2091c1c64eaf8b0e1a1a756c7210ebe101e20384628f4f1e9c755c15712a93aa61c68d6b0ced1e9e3d389449d4f37dc3424d4d8686353433a4ea58a7a0632751cd5b0d0d3a862cf822c9d3f06646644e9d860e0e7274dc2bf028a08423d3c7a712b23a661ba86ad1d2b0d3472fc30707411e9e72f830719663a5411987a69d2f25540aa88d28f4f) (q (ReplayFast.packedGroup 6 0x28ea4d8c04d037222ba4d6c04d037226b4457804c935b05c4026832d025e0c8c09887b3131228ec1f08a3f086208bc0d08db3145d26260dc804c8aa7144c2a9497f8932123c21d473381021cca457c1ad145520f62178b988aa71074691404d809a2d7c2a9883d16ae25fc4578a3292ff00b40dd83e9034e016c5a78b250c5e2dcc08c8ae70e760f6241ec553005a01345af8a6912fe20f4519497f8aa601345af88af80822bfc0d88121169d20f60978131036606ec0d38aff169e2c943d980570a862d4c6dc83ef107a2d6c71d87aa907b0cb41918da280af016c02c805716ae2c943478ae68aa7154c0268b5f000e214c5a98131025e20f401583b316ae0f840b8483d809a20f2429c513109710741e74553809a04c40978553005620f65af816315fe05940cd8b248aa72d6c0268b5f14d2001c24c812b090e04b41d884e109de2d4c211840d107a212c2a985ad0af1154e3d587350eae10341f5815508a901365348499025e121c098804d0aa600ac1d88b5310a62d6c432c42310bf10344094853809a0f6c37bc0070bda15f628485508aa7001c284832d0636058c27881f90aa60c6c196816303f213c402680070a1229a424c848f0646121c5ad8e3916a6108c206857d0bd6175c5bb8b690ab622bc33e8b731c8a10ea2a9c5ed0af50f6e09781311c8d024e2eb8552809b024c519804d16a6001c1ed8b5b07da29a42068dcf0a12123c19186f70aa21ef42f5864916d22ddc2ad8b730f3319f450446f78932123c298853508750f6e28485ed0cc215445a7853703462c92049c04d000e142401f83db0bda1544298809287b701345a9804115fe00fc18d832d03f229a40968b5b1b9e103437b816d07b62d5c1ef86fe87b70c6c191832907b639143308ae705c22dcc5a7829f056e27323c8c4e50b011ce62f6855081272da455f8b530636123c19183290caa196c324866116de2ddc2ad8b73169e0a8c230867d050a279a026c04f00862bfc51981af00a1001e429804d000e2d4c027804315fe28cc0d981af16be01463308b4e800f01345348b6510a60c6c19681fd0a06104c02881d915fe012c55f8041146600b4049800707de31645af4093808228cc025831b0652024c1f78b5f0cc21954151409380962afc0208a33005a001e1e287350e721b54368807d000e024a028c48709320ee4214804d14d22d94209885306360cb40fe80510082012c51987910f322d3c0dd865516bd1e663c887978a3215ca3c8cabf0f222dba028c48709320ee4214804d14d22d94209885306360cb40fe86f700a2047c5198aff035e2d3a37bc12b12fe00fc09a8abe8c1310344814171825a1bfa026c04d10a605c45258041162a06a41e4c121171505c6026831b065a07f40b881b917b905c60d58b150a1e067c0da817b16762e2c29b82f90e6d02560408094809b182418d832d03fa214c1e481d70932121c02683b9082610a40968989025625fc0aa89bc809b0c6c19681fd10a605c430486f70792075c0958a3b009a3a0c51146f78792075c0958043007e1bdc7418ac68def121c24c8043085200fc02081d708261dc455b86f7159a172c4df8195157614f46d846f78826121c24c842906360ca421789b515920f845688655054e198437b477182562ac21e4ca1b0086010401f8eab14c206b453e865514be2984538831b06522a2415383c88c1318240dc8a7d0caa196c544866b151518260b888530c121e5c3cc8771037210dc554477183721dc45d0804f10bb06ac588477187c61dc23ccc42f03722eda3cbc499090e109c30481d706360cb40fe8903081e06e45e446098356182237bc487093210a409586f7135625fc4dc861b01ce2b6a37bc4131dde2dec5d68ac70bc20a142b189b08c13182403d8eeb03ae214c18d832d03fa1264097848702621ecc025850f085206d437b8573033e2cb455d8b4308261e4623089b88def067c5944609836a05c4298885306360cb40fe8db90dee18242ca86928ee3104c6ca46f78cc22c12304c01706360ca4025850f18b23794294861f054514a619484950c5e1e620b8c853002a005c18d832d03fa12642478323090e0ca424a877110be08b40b881ab037206d437b852916322f843048b8e8def0ca424a8a6114fa29b4304c50f0a6e18bc4324529890e1264429848f092a1dc4196832310be08b40b881ab037206d42948429045e00b400a8017063607f430486f7082636b237bc1d7120518263048ba10a061dbc20983e30d871e5c37b83c48c1314ac1d581d70aaa14dc3618b0516f6143c281876f082613dc3c8885d0c121ad2361c53706521254651862f0d86143c432c4f70f3315cc30946c396122b8c58f841308d226ea294c015002e0ca424a804f16221b0c5824171865a0c8c42f822d090e123c24c84950ee2214c00a8017065205c429483b91de206b40d48a47146e1b0e29b850d0c5e13dc32b86128a5305c450d81d706360cb40fe8499090e10a44328a3a82e3214c021831b065a07f454281711de206a40908b7a82e30cb4191885f10a6010475584870932010c214803f045a0804016831b03fa05c44328a6082e316d40d481710826048453643c988c20a1c4d641718a061554095897f0ada1e443cb87990f361bdc361858f079205c428f852901ce1cdc56182d115bd2a1624c812b090e2a1452781d70086) (ReplayFast.packedGroup 6 0x24c0198165107e018c2df85291c6a0f0a304c04d0ba2001c049803302ca20fc03185bf0dc614a40978131076600ac020803f07861eac39a86d5035a2a446f48ab6878701041e145d1800e024c24c84870066059441f842300c616fc371804d0a520cb4097831b02622e842068e43076600ac020803f03f22c4456881d30ee116fe3718499091e16fa294c09300c6001c24c848f0dc614a453e85bf956210f2294c04d0126018c371803302ca1264097848f026214a4020802b076610f2294c1ad14c1018e294803301260594026812f0262018c5e4897f076600ac02081f1835a00c2031c0330126059424c812f091e04c4031804103e1018e0268033012614a40318499090e059441f8423065a0c6c0fc85d10c120f0e5d081ad161107c6015808d876610ea031c1cf011a0f0c0b2883f03e2018c1f58a7d03a62c42031c165107e07c4097813100c61f1c1d9802b005a17440e9840d162216fc70a45d19dda2982294c4990066123c3e9843a878729e40e9803083e314a45384093865a0c8c098812d107a024c11680ce812720f439d831b065a0f0c0fc8093009a04c409681f1019e1f1c2cf890b0ba2173c5db47c78932123c243849514ea074c3e3483d809a0cb418d83c303f2001c24c848f107a138c2788441130a3b6a41ec033107a20fe09781310762010c015483d809a0cb418d83c303f2001c24c848f090e108c76d8e5908811cee1e983c3009a25fc76d85d1800e155c18d832d078607e428489848aa713c42c0452983a62c221e1c093026204bc3d98499090e108c019804d000e0f0c53280410a2a06740bf830514d90f0e098812f02c6010401587b310be2cb41e181a10cc22e821e1c19d16f50b960b18041005507c61968323026204b406784390459024e5998a7900660134097812b026206840ca819d179200c45c181630f66010407c83a700562e745668bd308c204d441f408d80822182031c3d312fd00ce1728033148614a40268499091e10ec21e819f0dc62cca019c007009a154c1728529011a142424c832d025e0c6c247813100c610140498033087610f42eb8e5903f21ecc41e86e303e210340cf8b2c83e329d4532852f03e100ce097813100661ecc4f3409380c61014026855305ca14a4046800709320cb4097831b091e04c450d840d14761ecc0fc88a080c7001c026855305ca14a40468509093204bc243813100c60f0c51587b30846024c4bf43c38a520b9424c848f08760c6c196816b03f20134003855305ca14a404685091369018e003804d0aa60b94294808d0a120cb4097831b0262018c1f383ed17321ecc0fc83c3136a2efa1e1c499091e380a031c04d05ca154c294808d00c606d43308a6c80c701340d5802f009a0b942a98529011a12642478487092a0f0c3e3805b036a1cec03143c3809a0b942a98529011a0f0c0da866116fd0f0e172804d0aa614a404683c30e7e1d5c0cf81b50ba113365d484cd153d174622885d10932123c21d843d0dc62ca432e8b4a87870b9402685530a5202340da83c2899b1b8c59643c38cc2016c098812f0f6600bc5bd83c31b261332031c499091e121c24a87c7160a016c0318ca30c5e2b8c1ec8b1e936b155c4c2c5d70af5018e0318afa9143396421d40e3805e01f2046c499025e04ac243813114fa291c5e48bb7005e0f9c1d5805b137e26d40e98b1102c61ecc2118ba1130a2284452808d0056012c56880e307871b3c03e40e39b261adc07183c2936b29f45238bc9176e26fc02d83e7005e1264097812b090e04c40d58b1102c61ecc2118ba1130a26d4452802b009605cc56889db01ce01f46f083c2937f04bc098840d137e2e82558c5090aae175c2a18499090e0b34211857895130e1c33e89508a531e4c29449ad8cc226b2294ca89145e14a4026819d1517198451b46578a120ca424a855709ee195c3258612951314a4026819f036a198459446f78bae15e2294c5530ded0b9602685530a52291c544832d05ca0c8c218822f033e36cc59b4a898aa614a4523804d14fa0b940978131137e2f845db852b148e00bc5d083e303e3016c0f849bf8f66217237bca47137e0132294c52905ca126424786f70a6a1112542cb7f07c62dea294c31b065a14a40fc80070bda0b941918693045a219a52fc5091c8215424f3c02f006a29c24e6c499091e11124dec9bd139a23fc11c894e939b08dc11f890a937b23e448f8245122526b60d581b5160914a600385090bda15ec272855085cb001c2ab85db05ca14a4284857a806700cc0178a608a53001c1728553009a14a4523498987c62732294c557033e06ac0da8b3716222e1c0b2853d0a2a2184294801709ed0b960038553009a0cb418d81f9131226b453e85db0a2a0b944de49cd885e2eda4dec9bd0a7a26fe0cf8b36937b10bc5db805b137a2f9c296819f166e1b8c6dc8aa904021eea4dec64d137706d45c347bb81021eea4d6c531000e176c18d832d03f214542a849898aa6001c18d832d03f2291c29885150bb61542172c131025e1ecc217883d05ca291a41ec83d07c60b945db483d85ca2e822a9c007065a04bc18d813102e226b44c4883d0f6607e42a9483d885e26c41f783e9107926c651f83e1147526260b8804d025e04c44dd87b3131222ba4d6c171025e04c44d689b10f6626ee4dd83ef07e22e724ddca4307d6)))) (q (q (ReplayFast.packedGroup 6 0x2f3400385fb0932121c38c842908b1182624c848f1902389c22243db826204bc3d9809783322c5203ec3e30dfd016624c848f088e0f6c21e809700b22a04024807d026204bc1d8806b0056138c71c407d949601f41ed86088d9f04bc098816500ee00aa304c48f0932111c21e407d87b601f458a84470932123c0d5819916ca2cec03b8572812f111c243849908420f6c03e8b1500b22a04196831b091e025c6f881fb001e00f45258199167615ce3bd844087b701f458a80591502111c24c8487026204b42b98b650c1201c41ed80cf084208846f88b3b007a20f2304c57316ca01f458a84470d9e0194525806f0c111b3e24c848f026204b4067822508750f6e02c8a810092111c2b98b65012e01f458a8131025a01c406783db0442093459d82cd03362f722b9c07d00b22a04223832d063608cc0fd8097893204ac2438131015a029c024842080fb01645408447093204bc2438131008e01f43d9857280fb025c2238499091e01f421e46cd808e04ac09886cc80fb01645408047025604c403e8b650d9b07b4053407d80ca292c03e819f167515ce2108df0884f02cc21e409780d6292c03e8b3b00b22a04223809703da0b960cf8b64815f0c6c1948661054605fa03ec4470932123c6e5807c812f011c24c812b090e04c40578e79084101f602c8a81008e058c2238499025e123c098802b076610f402c8a810262011c2238499025e058c01583b3091e1b8c21d4059888e022c3e98aad00fa01644298b3a80fb212c1728a4b088e1264243808b084e0fb44f98ba480b30b945258059030200bc3e98aad03461cec5c5809700e201b45dd8af100fa1b346e883d90c962fda04bc84b01f22b5428782e5149600bc09781310f662e94206813500fa1b3c6c986d30022025c5f981cf0ae5212e1728a4b162a212c0d98bdc90a701bc00383f1844201bc3bd83f090971f4c556808b10962cec640806f0065212e58a82e5107b0664525460983322cea172c7d3155a111c24c808b091e01943048007044a088459d843b07660b941e4cb15032e0f22172c12f02620b923e9c4470932121c04584270fa6292c24780b3087a212c5d2840d00d6001c1d98441107a2cec097831b065204c4429802b007e010456a8b1503362f741e8850b17e60a9c143846113c1214e27188a307a20fac5ee484b80d6010c74b883e907b1f4c52580b3088e1264045848f00d2001c6aa84408fa702cc22384990116123c3e9883d1b8e00ca41ec7d30166111c24c848f088202cc2238499091e088c3b8843c8fa72cec0d1873b0cc22e2a39dcb3b034e2f72304c131025a019406743f18932123c3e9404d8932123c304804d0e7617d41f882210fa71dc421d47bb8a96361c3d543f18e7617d42f985ef0c120fc232bc19b0061018e095812d0cae04ac096806287e3048408f87bb0646123c2ad83f10fa625542648beb034e2d2a3ddc12b1486296450d8a23099237ba1f8c11907e2193417f883d025a25b4479893f0f7625d241ec4c90fa72f240d38b3287e32f641f88bea8e770134304873a8f8f12b41a486768f7703ec3158af68e7700cc0388499091e10ec019806f00ca0e142f685d081272d7c1f48b56809b182419683230e7617d42f685f1045e05c40268033001e04841c287bb16be2f840498bea8f770fbc0dc885316a501360198a97155201340dc8384809b01340358a9f07c22a8a3b8c0771b651cee29486098c12175c2ed85dd00661264247873b070a371c2e8473b8932123c6e646578cae231c0ab88da8caf05640a988f28c1317742eb803300de01941c285d18ba22c940dc8b368ba3067c0d38b5e8a5312642478440878706d459443858066003c5198385143e01bc294831b065a0f0c0fe8e851dd50f0e2948033070a287c038806f00da28bc519832d0646067451b85d1149e08b4103864b0785174600e801f0a62195a294c033070a287c0378a2f1466068452343c3944e28bc51f8323065229541738469057a27021c2c033070a28fc03a8a27146601dc5178205064602cc196822b0a510e1601983c300e6289c50d8a33063604ac191812d028a231c09a8a23023e0e7451b838511d116fe4d88a468a5304b40a288e2899b1c6c3ba43c387a602cc5198033065a0c8c517822b00f2081450d812b119604d40898a2283e31f943f58153100d024e1c582091225018e71b894c809b144c021884a8067024c02684cd006614a401f804103e201340d68a61156e0c6c1968033008207e409a8063009a001c18d812b06460f0c46485f104820e8c4684529812601340978131005604b43f5812b0fca13840a9880707b60c6c1918d591cd205fc39b8eda899b058c0b28eda878700cc026832d025e0c6c095813111ba1f94121802b119201040fc41f1806601fc019809314fa0134196831b008200fc0fc8b1115a2074c0958e828127018c0038499065a123c19185090bda154429885370a6a08b4433844480c7001c0498063078607c42df8bc883e300cc04983c300c614f402680070e6e07c428a804102fe06dc17c8b8283e30f0c0f8804c878700cc0498165107e174430483c307ca0fac5cc43c38c12174404980630a7a36e410085290b0a00cc0b2883f03020f0c5cc84cd0a4a017c3dd43c3826204bc0498165078600ac2948499090e00cc41f8864878701342e885cf000e) (q (ReplayFast.packedGroup 6 0x6e45a7409793762d7a028c0970a661ef4028807d006601241c28171015e01bc03b89cc82e3192c04bc09700a201f402483850a6e1984057c0af07862c92057c19f03462d3a04bc05100fa00cc0078e85003e058c2848329092a195430984f70ae215f203ec04703ed01460248051146628ac02481a91515014602889ad15fd01460d781ab00a101660258058809b001c024831b065201f402680970a2a01640f7804b02f60a8c32a817107e202ba0b8c171148e28bc0d28a36815f126403e809700b2003c2478572812f01340248191012e28dc05782cd148d025e024804d0322025c16682e4812f01240268191059a025a0c8c3d1145628bc0cb8a36809b01f4024804d0cc20642026c499090e04c4096805903de011c007804f084615fc2ee804d049e033c29441918932123c0c883f10ae6123c24c8dc7032306441918a4683e71afc30e417183e605c21e8c3d1035e068c57d43d19652066458242e5970e06cc58240978376025a0c8c191166e06645884191834e06cc57d4171970e069c594407d809205c403e8191148e0f441728a37034a1e4c51743d18092003c03b8059064728bc0cd8a2a85cb04b437f807d0092291c2a485f5065a0c8c2178431143e0b9451782310336095c0f78a2a85cb04b43478a27028a23d20c8c17100fa0b941e8819085cb06ec0d187b9166d064609686ff0bea04ac0c8854907de37641838b7a832304b437f807d0bea0cb41918ba10f722cdc0cc8b1103de095c4c48431046105c609686ff00920644172841d07a205c454281b30cc22edc1f18ba0883b04b437f8191009228dc33085bf07a3107428983ca85cb17d4024851500b207bc027817b04ba0b9454585be85cb0c0c54241918bea012424c831b091e0c8c17481910a2a01640f7804f04ae09741d0865b0af6155c22282210b7e07ce0dd81a3166d06462fa8049015e025c1668a5f083a05c40cb81af145d05c65858a2a815f06c40dd8a2a812f291c0d78b10809312642478191012e01a46aa80af0a86012422240af8322025c6aa8499091e32ac73b8444812f07cc0c880970242123c19180af02e214242f783d10afa14cc34a82e5167e2d1c57d831b06460ca432d865507422d2c1508b43071219f414189d885cb0c8c2478191012e07cc09080af02e214241e885ef0afa14cc34a832905be0c6c0cb8b19163e0ad432d83a116420e2433e89f083e70644090812d03e60b3437f806902ca20fc3c982e4883f088422242cd8a1238f20f9c191012e048418d8323015e2e1c2f781f315360b3412e865b07410b36032812d0262033c659806283e704840c88097015e2e1c594832d025e04ac191813101660b34033841f03e629b42868231171e083c3fa88cb0fe604d4015803f1585143628483d0883f17bc284832d0646095c3d28230859b0484574814506520c8c16e80b30322048404b80af170e1424594832d064604b4473818311c60f44118419182420cb4191812d022e0b340328069045606445748b4f15362ca40a2820511c50646166812106520c8c08b806905ba019418d839d0322107c096814511d20bbc473441f9526067454b42e5970e2dfc1f08b7a83ef14540fb817c859b3644019419195ca06740cb8ae7012e2b8a0b8cb11032e2cda057c0af0362069457d40af960a066c59440978082016203ec5ef0a12064203cc4e50af501660f78ed8809308844334007800e003c03e8ba502e2107c59d8049155a01c403280588093107c59d817100fa2e94003800f00922bc4033807500b3292c5dd83e917ba1df404b8e2d0a1a02ba024c079149603dc20f8b3b00fa2e9402c8bcd02560c8c194812d00922a040a288c7026a2b5408d8b8b05ba360203cc41f01ee001c059807b00f201f45d28059179a0b9439d85350bf60b32172c41f05ca2cea20fc17100fa2e94003800f00b22f3403b80691776292c1f48bdd0dca143429b8e7d065a0c6c5b281fd03563a1458a407d825a1bfc003800f003e01f452583ef07c62f745dd86cf1676025c003801f001e1b3c59d853500b22f3417283c98a1e39f203ec007001e1264196831b091e0194034806b16762eec1f08bdd00fa143c74283c903fa0f6e1e8844487931b340908b65033a2e2a03ec3c91675001e18d812b065201f45ee83db1502107c5d2800702e20fbc525803f0082048456a8b1517160a7c09a82811199001e1ed800700fa2f74098812d0e32033c1108b3b034e01fc5254719883e2e9403e8bdd00b22f34097813102e20f845dd83b3085e00ac556816516760cb41918718883f01f45ee8131025e1ecc58a83b1083e00ac0b2819b16751c665f78231041e1fca20fc131025e1ecc58a807d17ba010c0d98a4a87b701f45ee8059179a04b40248ba507b600f452583ef0dfd0f6e03e8bdd07b62eec1d9812f02621b3c0158b3b02c6066c58a43db80fa2f74096841f0dfd012602483da883f01645e683e907c2292c5d2803d07b7107c6f8407d87b601f46c88a4a80fb0f6c03e8b3b033e06645b28b15008e07b4430407d80b22f341ed86e5174a0cb418d8323065214dc6dc807d0766368c36785fb008e01142a88b1515aa142c5f982a7050e1184495407d80b22f341ed86e5174a04b403e8bba8c130f8c1eb43db87b636a45dd43db825a1bfc00383d30c122cec38c8a4b07c60f6c5d2471980b2) (ReplayFast.packedGroup 6 0xdc41cf49d793ae274417889ee93af0bb417789d69677011c7454045808e011414f45a7867207722d1c5a30b4d2cde00c800f01552cce0128017014d2cb61a98b20965337ec32880b8964b2bec020829e964303c426e89c495372a6c1184b1f824600f4709807e962b069460f4b1194a619ac5264b0b8392026c1ff4b098a2215ea54fc54d153d230644b869d11812c160e48edc95ff059c0b2822c8ce7382c3394afb853e1d740be4af78a2a15ea578c62b0d11187613486210c3e1872576c6691c612ba605c8e068db3199c36c40b9808a011c1524087810e02e2573cc8b08d52b960c082dc95c7058c0b482a089bb1d7426e829e95bf0dec74d475d853e1464151468389821a0a07ac35301ea0a94023813888f71d343ae841508f6118a56dc34703c22b6670586788d7f09a435f49f593ea1f0a56ac69707852b4628a87a485770dac38482ba841b0d8c6ad8711041a1c6a357c3750d5d2b360e081da945f1ab45174ac986c61c6a563c6ad1dc92b0e1b98d5c957f188430f8592957713047274ab78982358a3bcc0b30ef105c637886f30dbe1c2c0b84ab186e63562556c1b119911abe35782c095531c140ed4aa3821a048a54fc5410cc52a6e6588444952f04143e04a919522326c74f8c2695232a440d381b319192a4e0848e00952330340cd8c1695170dcc1d04a858a7a16aa245c48b01320222540c1b50372067c66b4a7d91421f0253cceb908bf117c27b4a75890a1742538c3e1187529b61a880f5013e04e2534c7c314cb356c18d414d825a05340a44a6194b228e40db8a4894bf11fc241844494ab301c52a8c6294b328d45a881bb16c129560dd8c6480bb0ab402e4a4f980a30240d88c0a936b2e5c5f681b11645156e5cb8bed0376296a1dbc54113690b961db849a852712fc16782e50ab5082e149833280bb0d8c15a820b00b9291e0838a4707a1292e66d8c1f035e32524eec4c1083627746ae4a4785c215046dc806f0291290e1ba83a0947f01cc3bd4a3b8d2e0e8251bc0691cad28ce0348736945f18e41f84a2b89721632513c1c313cd16661be8d6c8aeb15d42cc49e786fa279a511c0f70835286e7528a1a943f1ad46494a1b98ba3b8c21f4a0b8d560b024f0c269135a2c3c33389e08f271a9c3c949f1867a19d234ac59b0d2911e623c868493cf167c6ce4683863e09ac4508d5c841b083434149e184d22c3c1bb86690c39277608088a093b70fec14e84288583166c16049d9897e166c16249cd8232106a4e0c3bb082d26fe260859f019a393a2cec1690ef907de12681c306fe16740fb86e50a821f424ddc59d016126d60378db8936319a40e38332935b0d440ba862105410aee15d82129313052c1eec10507b926160b58615054925fe032807e917f1a5c31c8a0a917b15940e081dc828302940a048af82ea188415248a384a61812450c0c91c090b0625f855a841b0c4410682c08f5b1f1433b40cb81961eb2097c12f04d635b2433c21106220b223dec0c70f7921960b980f3054921860b98df290bf37f40078dfa90bb182c0f9485383fe17cc0fc484b8986358a41fcd8f0ad912660838498907b01cc6dc47d383060bbc663432d864e0c6419681ca8f7b030401547b3876a3b02309c26d0c2507ce0f980108f430a84151804b02f91e4e45e88bf09ed117e200845e8efb09ac01547458c42198a0a0c4af02811b9611686e5045d072e6bf81cb06651cee0238e848e33011c70346e580de1cda36dc6ab07851b661368332811b0ed4046419380e6064a369c7891ba232e20e6c08703990a4614883328da3130c1c086948b4f169c27b46cf8d563662366c355014a07f235fc37906651aee38287a68c77011c73a46378ac63b5a30ec4f70c12062416f46098c6a18ec27b45938b26165c27b45d186a604f22ccc351049a05d40e181fa8b2b16542cc84f68b7f0f7c732458d86d63aba2b9c4b31ae902be29080ae8ae3016c304450d86a63a4a094c1290d750fe61d683f889af12f4286431b86ce135a167c4bf063500ee01d82ce87b3129c759401180720042030c06107b114ae6bd8dc88a5316d429582090aaa163a24cc4c10931144e0278e788a1b0db434244d78972346224cc37d019a054224ac37904d2041c17b863905c1123e2ce841d8d5602c215dcd5b0d0e1a0c23c82bb0e350fc626183810d210f46083837905b90f0e2cd80b0870b357437f4329845a08bc0418e5a86470d446a582a08637169431b868c858b0b1422042e58b4213da163c4570f410b166fe8071087507de1bf859d1b11064631b8e3e82e30ab410840e3858e0c3416240d18aaa1632057c4fb18e1013609781310099025e036810c81270adc1408922810317b42bc4057803e37aa028c3a30cba0e72026c163008e00aa024c4ff078900be003804d00a201242e8805700fa00cc03b80510092015c03e80330ba201bc017405780ae2d7c0d98afe80af06e442e402f80921264247802f088901260288049070a28cc523807d115d00be2ab8051065212542e8853d012e32bc02b81b903562edc5548aed16220eac02d851500fa00cc53e801f001e00bc0408de502fe05f414b8299039e2b4430980d113ba080405d86d90db61b4c35b873f012a135c304840513e62e8202bc051012e024c5ab8b5f00ae06cc2928aff07ae01f43a28a690da2038a04bc0970376))) (q (q (ReplayFast.packedGroup 6 0x7f2046c65f011a179c2ef86e30e311afe0d38b268d731e4452c40b9817237ca0f1c48d092e10ea064c34b1bd9025e09686be811b1ac432f80970cbe078c4a985fd06a2130406180c9011a1ae24a9c6b1060a254c04bc651175a03c4286812304d209ac04b4953860a13040668d630cb6254a35cc65110ca167415082a302c61ae24fbc813089220324a9cee30e311e4653081b503722e2238cca811799154e0b381fa858f128424f89fc83c70c142a985f30bfa1e441fd871903c619441528ae901e610941638e391bf2136c4a941e386a612bc0f189f68f231ac42a98c310f21154e358855308ae10d42fb8b290f231e445d64b29860a03346b18ee317911e461828b291389154e358855307f61e442f58bd3187739ac5d64bd387f60c1426080cd0876358c62e8bc996be2f323c8c3050c061c642a7864f13ee0a9457480f317a5154e18286b11792154c3288c1f138a2eb22a9c5530f220c1426080c90d7219446db82a51aa6302628a858097930c141e586b10c06193c60f89c5179230245af4719853a301c38c8424986303341294c1f817237ea22fc54d0a9e193c2f587a102d20c9c22f4c1b8aba00ba60bc4a1093e256a5e4c0ad17e6305c2248bc91a11305e46a8159128d1ae6260808d17b1145e75f88e0879727cc1e586b90a2e0a92285c50b0a1e0a82164c3671d4e0b22606c90d124208dc4a84c09819a2eb2540ca81181206840db8c1898132a0460d819d18610b96135832b04da0b92603c4af08410f3e1e7801509ed30162b581c115b5154e27185528f7f14543df479189b61e425fbc8e1048223a25f9c94502b2234a5f7c945047624525f5c06b17cf010403f4295808225fa148c29505212f8633282691bc52f76087841a97b303cc07688a097a738e42124bcd979a331c66481bb182d2f365e68c27034a30825e6c1a7034633ca5e4cc55082633fa5d6ce3702b2055c4634b83922e08dc4814b5f97062d7a3becd7f0efa0cca5afcb5f122513b6471823b11d107361a9812b09da073436c4b9d86c63a325c1c23b048223e2235c4b308d52d7e11a88fe935312ec07d814688eb0d841af89a8843308646cc84bf08e92b7e30d896688eb25cc48e823d125e0dd434886251406161456f893f05da09841b181831d1a1c54385821303823a544844219925e25d44b98b5f04323a4449f826105da11d25bfc6990b1908665af897304320d3c484893f17061e94479812716fe34dc48e4b7f86ce090c19f8b7e9707095c1b8870696bf361410c45098a263b2c707842487ab05b41218ca0843325d449788db173a23cc10c82e905da24fc1d284bd06da2e0c12583d489cb159c04881de87ab24bc484816d12e61a642b28d710f86356c3428625175a330c284857b09da13942be8b64843324bc4b98975043224fc1308b5f1d220f525afc93f12e625d423ac91d0b0e2bc44b64219843223cc4b9892f12ea11d47488bc888eb25cc48e823d05fa2d7c1a68474843325d44b98bcd0432092c1eac92f121205b418383d4843325d44b9891d127e0c1c10c4bcd92e625d45c1824b179324bc484816d05fa0f525cec92f09822e741768d63127d2e762608bc9029e25cc4ba892f074a0dcc48e823d0b0e0dac17e893f04c22e725e4c4c112ea2f240a7892f127e09841b3823306e625cc48e8587173b060c5ce4bc9829e2e0a1eac6990aca0f525c1cb8304ad2ea65d487a4977f16346c186368aaf360c33b447592ea24741b589730b0e242434c85650aae11d43ea8ee0977709845ab4bb78212061c1714bad8596316433145119c1e31ec09c45098a1214443314a43869e290a5a1cae5168613da06cc0d906650b5e04f80ef0271036616b80d897530fc41a78a8b0702130c20d82d301d202c4095866501b20ccc04381e7022204e2071c183042a36ec0714b4380ae00940674a4f949e06ec5a1461198b631a40d98a4e81b30364308827280ab070402a4af186ce18ac5788df71d19028625780ef01411cb6396831a974b0cf417583d9174335ac6ea4b9d8836357407b80b3057e36ec10a4a238982288a10cc1830d3208647528cda8d8307043604b9981f603922abc6990432155c69544dd863e1372373c03d02450b0e09282c30dce04da0a0c35502812e2e1b98e5e970f0d9c5784b83869a2fe21eacd2b1d9632a20e8c33f03a20a0c13b83d496bf0dbc5af4b7f8b0e07046af4479841e3342146c33705190286050813a841b356c23c820c96f70cf433b4a9791422a5c015460f8a7e183a5abc1c1067e1b7a3d2c34f1c551b362bb86cc8cf30d0c33c427d8e021b7c13e81dc88eb15941a387c516f611d433b45578f4a155c5ab4b7b83820d1c38086df04ee22f25bbc5150af12b96011801d019d0846188825f15ca084245fc37b117d0a2e130828a96e711fc64c4b6f86ce3b441644b6986fa03347474b658c46198a578c4b915e12d7e17e839e96b70dcc74e4b5789b616aa5a9c26f05c10c4e76f8312969f02c411280e88a6b14d427b4b4b862a3572373c28104f2398c0ed42c3867e0b0a113c181016608aa043c227010d1b061b18587097234fa161c6e70dd61c6c382831104ee076a072c3670c560b0c18d40e181c203943604b478a1e05fa0c7c21b031d086634c85871a59085610c830f04292d0e0d78c5e82b712b40738d4c809f013c0ad49ef849e) (ReplayFast.packedGroup 6 0x13c0208b4702fe14540bc832517ce0194246806702a201a424b848503da10a40c283e117be2aac5778b3b14fd06165d18b2f024206945be405397ce019424682f3092e014c21e4175965e06845aa405397ce0194246801f05e619a424b866702c6014c0ba8bb90a1e13b427b417597ce0bcc07ec069166206940908b8080a72f9c034805307c205d417481a5063a0cac597811d01f905d618e832b024204745be80fd9c3e0a8a029cbe700ca019c034805305e605d41158aab16722bbc173820101fa0c145c440fd8a5e0acc0c286f90552051407e811d15a50b9e5778b39064a19a4332832b07b617a42d5825b0a720c041738be9171211a415a893c87b7123424b844484572f9c03282f3092e123428783da82eb2f9c032848d00ce01a4179849702ea08ac276c531088908ae192832f045612340a88aab16c22bbc5e68301028a13b25e6cb39033a2e220bac325065e2f9c03280690456007c334866702c613dc287817516c235645af43eb97722e8c1ef8bca85e70bcc5f583ea96970cbc18e817902fe14540fe42f385e614d45a5829d17452f2600d8bb19672067c5b04b4b85e6069c14e87b9165d1bee2aa85af0ad914fe5d38a5516a90fae179829d14790bce0b186670cd20ecc29f84f70a76147c2468485092e0cc4307801b05e60fac1f784ff07522fac5228a3114ae29442188a21041e1bec0ae8a5914aa29342aa858f0f3a1dfc3058a53034a196451c4a2994621bee0d08a348a7f0bcc1f583ef00ea291409087b909b32e140d28b3480eb146428a84ff07520c9419584311696014c03a807700d628a45188a4d14a62884293842f14a2155410784d914ae193416e853e89b3057430582bd09b21bec0c24b4b89b636da59dc4131cfd2c465888a5a85e714d41798b2997d6292229ac1630a1e14d2179c3ed17962c1408c8b2915de19345f48cb116720af4197848d064a10bc2188be304622aac0a882f296531934192832b0f720b9a582cb890f722ba60d18b388a7f199c332853f0c792b8e5f28ba317d22b4c30587a8958f00d470c401b8cd2199c1d9801a8abf00dc02445418abe00143bf42db8cce19942a082db0c791e36743878c957f0f840084a8189fe0fbc71945358cd2199c1d9853494f3011c0f68dfa94ab17d452a4a758cd62f1a530c413078929563348a5494b319a42d685af149a29560f78af6949f10bc5284a4b87d20fbc5cd4a2797660f8c52d49fd94ae2f141f18bb093df28c459883e3165d26ae5d688f3129a054c46d43e593560f941f58b9a93572ed41f08b9e93532ee45d183e3149113f627f84fd175d26260348be690c31a8c75b483d8d620c0c4f748098aca15ac4b047b3869e04e2000c3df0816140c1eb800107891ea614281f28f470a5c707476f88361bfa3b2c381158d1cee02381ed02fa136c41e472f85322cea38cca4b0346065c60a46dd832e3342369c1ed0e7511c63b284708d870dc47694613882600dc361876e8c23104c0ec89aa8bef2a2c1d2834d04ad165e4bf84448a570cdc12285650a55160e1be84c301d2106c08087bc8a5309141c645018982358c46744b1829e2eb2248c1c10e5e1632233c3d90c36119a0a3c36d028d10fe6db843e88bf293c3084255831a2acc26d825482f705e40bd800f09b61cda1b2c365135111061a78a8a885b03145824403897a31aa200c3631abd0ca657f832887970cfc76442e587be3982148c12b052e29d414841c786d6211a05fc4e109de1602046c3470ce9002e358808d017e179c2fe800b038d02fe17285df017e0d4c07886510cbe0a8c134859f0b2e063438c4323896a12dc47b41c796e6071a172c65f0ca21ac4005808d05ca09a42868bac85cb2eb46b480f10a1a297c091826b00ea0432136cebf11fd071e6b48bac820b123424b8440817f002c3588bac8037150c27b400b8016179c00d83510bb2154c2f285df0982023432f80bf0b061ea421e83cb076a194432281c70c26164a05fc5e706a217642a983b3157e02fc1a8855306460a8c0ba8860817f044c3e0400b8036130404687b30ca2197c00585fd017d002e00d86510cbe130404687b3001617c405fc44108060d4457184c110ca2622005c08d0982393c00d86510cbe0c8c4f981750cb6180c513835115c6191435887b3028609b422284910c26042c28f82e50802002c05f81b7020902fe61683e1185d002e6138c4b1892311c6058c39188a30f4104860b0a0215541d4805f0a521e743d1877f0dba002c05f4401880206e40dd83ef19dd100620081b51a020f8c68244019a3e0f8c69042e597de100452a82e5184e30ac6148c250da602ba172c1bb1a1a344c6808d0f1a0a344430583a90a0615542b8873d10121dfa136c3510982393c096842d04da12c417287c102260a8a200ccf319ea308467b8cef19e202bc7108570838f18840ba851c821713dc0e38a78820b308c1f08c2480371304046801b0be217642208e4f0802197c32885810a2a27f200dc08d0982006c561814f04a5006e085865f0bee17940468719029e059426087b306162acc00d800f020a29f2136c50d063e3572085c65f011a042c2608b4b0a9e193c2ef87a10f6609b422f410b8c0632442cb810b0e3127f66ae8953863e0c54150410b9d4a042c6dc486184da164a010c021002602aa2a9c1630aa51e461a881fb10c2)) (q (ReplayFast.packedGroup 6 0x73c01b80d5078a1cd402d86d5167202543718aaa81ab013c2828be50cb22e242678aef022e1ae202dca5516c2013c3988dd100c2067c5778117149100e601680090a5a013c3348039175613fc02d8bf100fa145452a8579150e2dac20280370b9a0a5202dc4ff0a5a013c2e0854b0f1237440308af5022e15c452840398a5a013c21b805b0e7a1d0c6c9878f055200e42e6854b09f60b9a01cc43700b61cf46c982a90e861e3c296804f007206142a581a5034e170403280d516cd0aa6027866900fa145452a8579055210142e68a6b0abe2d5202dc04f00c21ebc02d805f1442045c54742e7955e2e9c02f84ff1c910aa6027866514221a6c5074185809e19a401c818516aa2a6402f87af0e7a1d0c6c9878f0a9617045b3807d0a2a15e453584050abd06160278a5501fa2a5459e805f0b82392207ec6690cca088c54240d594aa02f60908b8c80cb293452a8a34807313fc27d853e805b00242968081009e2fb45fe8bb309fe00e45fd802d16f217142a587891ba210dc3d7805f156900b601c8bfb0cd2199401684db0b56088c5a681a5034e2e5c02bc12114b500b6027802d0c762a3420980490e6237440308af900ae28fc5a64057834a069c5cb811514b500b6016803702fa07b4546403989fe013c334807d0a2a15e457b8a8d080a073c01b83c50e6a1b5404a84371569002602b8065001216ec2d785b716f229545fd40098102002426d805700ca14b4312804f0cca00e427e86630a961e2c6c9804b01aa30045d98abf15c1012e02583fc80730f4c040800909b6015c03286250b0a1514296804f0cd202f432c80fd17662b8427f80390a961e2c3c48d931ba20f14030840515f215e40398bfb08262a346c8855a81fb013c33280d58cfa2842032c69700ae18942c2808107a600242a2852d088e013c24b848d064a121433286510d66197c27e806501aa03f42a587891ba2018465c8a0f1422128c33f84cb0eea1bbc0a3899b1586106c11084590e7610a2089cb8d0376293207ec31d064a0e7206ac5af0225015e3128081001213a402780570ca2197c5c48ae30096013c246832502c60352032c31d064a019202bc04f0cca2fb433e805717be29545b085bd12ed015e33e85b105510026040804f0cd2199c3328163001213dc02b80fd030a19445f6867d1151061629683ab009e199417384fb03090b9e32c808107ae1ae417982e687af005c03f40fd82c6199c33484f7002e05fc02b852d01020eac027831d0cca0cac07e84fd030a0f5c1ed82a3023a0b9e1738a4c87b7199402783ab0a5a13f40c28275052e229c02783e687af199402783ab0a5a13f40c2827507ae0a5c1ed83e7822616ec52a8ac116aa21745b843db8cca23140d3867d0cbe0be439b8b4c87af020403d86b905e729540dd8b8c81fb005c0bf827502fa013c5d18be50c1607cc5698297023a03f45ef82e794aa1ae207ec04f114e157424b84850b6a2d840f6842901f900263128081009e13e428a85190012044c2d785b117462fb432f8b8915c60474524803505ce1cf46c98563078903563b786ff070a035445041138102013c5ef8ba717ea16ec2db860b16ce2fec32f8b8d0f522b5c0dd811d14b1002604085190a2a13e4296804f00122f7c5d38bf50a961e2c3c48d931ba22afc0308ad702262bca004c5550a3213e429686250102111c1d5804f001228645f2860b055219fc340867d17da197c5c48ae305ce1cf43bf815f02c222ec336866f099a132a173c06102262bba154c665142100262aa852d075619942a5878900121ad4506862714210026296854b0f12374400487ae852b38bc1e241858b5e15543ef88c5116e189c50f40fd8ac6204a040c08101fa17ec0c2845881fb143c115804f065e0c9407e8693045a245433289590b0e255a07ec54d0a1e013c334866702c6203427b40818102143c1158bab006a016c02781630dfe03f45b58a550bf60f245f8851f0a06053c1eb82570e7a07b46c98a61150d03f63348667101a067c27b85371681020607e80810bda295451a850f009e0cbc192866504561a4c5288a31045a081c4e489c7033a1a6451c865d14b5020604080fd8a1e0f4c24b848d04560a5422240818caa196c58840518cfa2942027c04f01fa143c02889f305520b9c32d8a2705e60204526866b0caa294a040c66901010bce027805113e60aa407e82e70cb6289c287866907c60bcc5d783e70af20f6a1f3c5ed07b719ac5d342f38caa03f2173c2e707ce0f8c5cf42e7948a0f7c51e42a9809e01444f982f301fa143c5208b9b07da2ed432d8bc7055214dc32a8739178619ac5de42a9809e01444f982f301fa29044f7866103462e02028c29d01fa143c02782f3063a0c940ba864913fa061411582a917822d64028866505ce196c5e342e78cfa0e2c4a842a9809e03f417981750cb6289c192831d030a0e8c287822b0c9227f424282a90dda35a428842a9891a0c9433289ab139a0aa45288a35151228e2154c3e316aa06d45be422b8a62146a0c2c175092e121452a86d3085105d624b8485084601f421040fd81fa013c179829d135103f602782f3053a019e5258a4107c228f2032ca550739014e0d381a51471013e179804117ce014c5a3804f01fa2ee2027c053009e01045a38be700d20194033815182ea2e8a033c3e116c204845e6406580a6) (ReplayFast.packedGroup 6 0x2ee52283a7170901be32a80090002013c0ba850f0176000c5e881ef16ba01f453d8733154e19a42bc85eb0cce058c05e853700de1cdc27b801702fe0be45ed8b5d063a0c9406a40bd800200245ea81750a1e02ec0018bd103de2d74029804f065e0c9459a822d040e06745c280f9159e11844e140bb80120f4c0f1800100122f3c28783d3009e19a41978667063a0c940b1853109ee005c742817f0176178c2ef8b5d03fa2f6c05e80d5970a0e7c1c38892817b0004004872f0cd62f5205dc6690a62125c24686650b5610f43718225166a2d740ce830517090006029800902ea0f4c33484970cce1234332816307120004287853109ee005c742817f000602ec2d5843d0dc6089405e8b67167a06741828b8c817b102c40940bb865e0c742f181fd002e12141738d691be5000e33486f68003014c000840b081a000c5ef807d14fd000e001838900a60004205840d017616b40048175009e07bc5ef8a830c7629e428c8aaf01aa0aa205dc00902ea0f4c24b848d05e62f7c54183ed099900061c48053001205d4027800105e602ec5ef80bd16c2172c50340bd85e62f7c281804f01fa2ce41738a7907fa29fa05dc001001205d40278a070712000400180fd001205d417985c3167a069c0d280bd1499000e0048455071100061c4800902ea0464000807d03de29fc213840f14b900062d6838900a6013c14885e7099e2f7c5b0800115561b8c59c819f033a29240908b888003140c02f845105ca1d543a980030886364c6e886d7000202ec26982350ad9133e1c482910bce1336004845587a6125c246843d081f1b8c2078b27037206dc51881211655103e0d381a1034a28d40908b50852304641c4800902ea0f4c24b848d0c0e06142078427052229e453381a7034a28740908a6e85230cbc1928a9514ba06940f68a9d1c1e0a44056442787a6125c2468426881f0f4c24b848d14fe0fb602381ed1bf610f208cc5ad0712014c00483d3009e125c2468119030a0fb45ef8b390a060ff6268805a87db014c02783fc8233014c2d683ed006e0e240048175009e14540f785d907fa2d845f6811915561b8c59c411980a600240ba804f0cca067c0ce8a4917120e9c025811917ca2b4c1e284610e6a284c3ab869b08a90ff629284ff0f750fb602f85be87cf2aac54c81a115290f6e24b848d03090f060f681791ad202b2179c66916ed0b6e13a885c80a700240ba83d30cd20b6c5d1850f05e6014c5d342f385b62e8c0048b9f07a619a424b848d0cca0bcc2d685b30b962eac5aa85310b56089421e42f385e60e261e9800903c50bce179855d05b62e8c2878009173e05d4334832f0cce0c740b1853109ee005c0be838914e607f420785e311590e2616d8ba30a1e058c33386690a6213dc00b817f02fa00240ba832f090a18ec6b4879085e70024173c3d3092e37fa16dc009173e05d4027852505b62a8415487430f1e0b9c5aa81ef1bb62e9a0f7c6690a2a07bc2c042e7809e06dc0dc85cf16fa28f41d384fd0a950b6e00483d305ce2df40d282da85cf00241e98121147a069c16dcb2f0dc6078a154c05f0f5d0616371843c823313fc2828be4810303c4056405b806e2982029c5790bae078a004c0530232002402d8645172a06ec14a8a5680b70614029861502320024040805b0cc6013c2468325037606943b782db022e28c202dc325009e12345ca876f05b6045c02d4053830a0464004808117d219145f6805314aa19ac5ef4185801202040c28be50c862fa20c2c119030a046400482a90c862e52154c1bb052a190c52b4185972606ec0d28a5313122d1208cc0090cb204643268bfe82330024326808117d2046414a8a5703722dd452a866b0019046632f8c0281ab13f42928e2281a306e45aa4009801200e608c803880c3013c2a5405189fe182c2a5878b1b262a041e383c10a82293201cc04f005b1234192876e801300e4004802d0b5a020402985fd0bd201445f14053809e123419281850d7101460408bed171214b433e8053022e292435c81a300a22ce2029cb890c4a0c94332832b15de0b8423482b713f101460408a5517be140c01a804f0ae21cf439f8d930f3e0f14068841304021cec53f4039805a00242d6852d0102013c27f803900a2152c3c587891b2637443cd806115d6045c51c86b9006a069c52a85e900922cac5c68b910826034453782010e750146040831d064a19940dd82950d7217f452d83a10712254201cc03903760a5435c85fd0bd2014452d403989fe16b4296804f00722e5c33e854b17221e242f48dd10d72018408b8aea807317f45a886b903422624595402d81022e8c5be81bb034a28f44c48b2e801300b432f8039005a002418e83250cca0a5406a86b3073a03f4029405b80b62caa14ac04f091a0c940c2c1170edd00e601680090c4a0204027832506562f8c32f8b890072045c57782e10f0500e65248b8900722ba206aca5103762e42029c053146206ec595405b834e28e201cc0fd0d7100b60048081005a00e45d18be300b603545b08bdf030a013c24b84850cca1a642b28563136e28240f68428830b013c18e83250cca284434e866b13f62f9432c83a081ab02045d1805b17be013c33486670b92035459c88a71bca19ac28c8be481ab02040ce8b890cb219ac5f2405b809e19a403e851514aa15e457b8a7f080a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b543c58095154a02ec3718bc10a42152a004c005088e05d40b1800900220a54526851503de006c514401180120ecc002844702ea19a41978667064a058c5ef8ba300fa14540f78a7f003613dc5b0840d167214ec5f1822d040e245a004c04f0012004401c802d17c500e6192832b0072012c65840538ef6014611081048097304408b812105c100e601c8b41034a04845c84039809e00b6246832508720e12008c009000a013c5248a51147a170c20580110f1a376a008ca490a4e148c5188a5700ee1dec31786b8801300140278beb149228f42908011146a00b450e80090f5500b60028585088e05d453c8104802300145f58a3d08160ea4524852109f616cc2c2855d0766111c0ba804f065e0c9419584930466014c309860313962874008822d008e1ae4038868f0c5e0ca432c80dd14ae294c14b80510c36278a008c2330b0a0cbc192822f0ee2272c10483e68013364c3c58dda800b00040028011001200b45948bb8805b143c29a8a410456012c5e04009802200140048001005a2ee401c8659178619ac32e8bc68093147c29885330a6e2f045e28b310aaa182c0ae86b4807300045c08039079206d45ac4039970214dc0d18b30805b004429a8039160900460088005005a00040248295148101265f58a4e805b00140048001005a012432c8bc30cbe29d2024c001017900b60088005085e1ee40d38b40802300142a3802d00de004435c8005005a004406a806f0a4200242d7806100d6364c0dd800909f6013c246832516fa00d402d804914de101453c838480d714842d785550f3a069c0dd81131655018600484fb009e393451e800909f6013c6c9805b143a01d431d401181aa01bc29080090b5e155427d804f00c21e2c3c48d930f3601ac32c811301fa28f4529805b0022287407c8a24822739443b840fd8cb2364c00484fb009e069c5978b4500b600445338abd01f307b43d1406b946a01ac35f4061801213ec03040d580de148400485af09f600040278b9b16b2290405e8e2f009e016c53b81ed0e5e383c5e1829700222b2a05ec1bb170101be5f5804b8082161424b848d0b2d00b6002802d17d6012c0dc8a3c809700140168521001216bc27d804f0c2601bc0dc8a1d0e5e294c717804f0022289403a804a80df08cc2a386b880a708041038771146100b60008009009e13ec5cd861314ee06840dc8b311cf62902004c001009e00b45cd8bbd0a2a29545ac8053177201bc520804102fe09d405e8bc10b7606dc5c083a7052e2f0c0048aca817b01bc52087bf039e01f453b803700a62ee452a8b59009e176c179840500921cd436a8095154a1b8c05dc1a1166101be0298bb914aa01960dc8b5880a729545ac85150bda014c520819f0d262cc2029cb59009e0cbc19280410e8208ac5988bc1045a081c4e385bd033a2f1c32e8b80805b058c29a802d17be145452a801b16c22ce40cf8b28805b014c52a8beb149a013c08981a7167a150c657802c80a70cbc192805300de2c9c0d38beb00c901be0d081b917d628c2035c32f064a014e6d18770800b00040b18175176a14d45e58005179e14540f7801b16ba068459a400580a62e7c0008bb50a6a2f2c27f804f000a2e140358bd1015e1e2c6c9805b14f607b40db8b5c80d700145c28001176a14d405d8bca800b00045da8535179601bc5ea8053039e2e7c50b804f00d62cd4658807705560b445eb80050f6e2f42002c5230c1613fc1d485550b5e02bc708878b0f121a0433f84431b261dfc71486fb02be00140b08631081210443378723078d01ae0008bb500de2f540298b9f00d614d45e581a702362912035c0bd02ee14d45e5852709fe0ecc027832f092e0cac2498163159e00446c9878b0a9602bc2e28bd1034e2d74522843903da01ac04481151ca902f629a8bcb0a4e057427f83a90766013c33484970cce0cc4246848502c6183c02584f717ae2b3c29d860b0022355c5e8406f80022ed429a8bcb02c6146400d865909b1014e0008bb50a6a2f2c0ba804f00a629ec0408bcf00de03545ea406f973e13fc02d8d930f1601bc5c280af17a202ee0db81bb034a2d745228d55166902063348c0880df19ac32f8bda80a700045da853517962e7c027807d008e383c5e7817d04ea14645ea8053052e2b3c0f980090c1617045eb864717b5014e0ba8080801313fc00881f31b2613547264001809e0f4c004817500a600040378bcb0a4a13fc05d8bd501f22f3c05e80fd14f6383c0408297159e2afc6c9878b02322d742e2854a82330f4c24b848d07d90206023817d1c1e0c7419580810eb903f6004817500a600040378bcb07a602ec5ea80f9017a2f3c27f8525009e125c246805b1b261e2c07e8c7b052e2e140d28b35015e06145e840fd89fe016c6c9878b08262f545678461137215942a540f9809e01f428a81ef16ba06e40db81a1148a2e1459a80410f62012c5a58bd705b62b3a05ec1cf00a60024000806f179613fc0278bcf017a2f442aa85af01f229ec209883f00b503e6000800900de2f2c02381ed16ba06e40d08a450e822cd205ec001001201bc5e583d3092e12340c28b35034e06945228121170902ee27f804f092e123428c80bd16ba07bc31d8bcf14f6104c02d87350f2a03540e786fb17a2061459a81a7034a02ea06ac51902fa1e5c0208b850376291205ec1b9036e) (q (ReplayFast.packedGroup 6 0x6b467f403b80a216b41d9850700761cd46c9870d0f1606140d6854b0a4a340a0c2cd411a0e07540d58195049230fc7338cde8073014408c81b513fe11fc1d8842509c20ecc1da80390bc6350c0c2863b0cae338201cc119076634f43f283b11a6a06dc1f18039188506de08c8d0b00a205640da8d47076234d421284050b5a138400b81b7006205f40bf81f502a601ac06641b783aa06ac01d819518861cd4670870d196e080412441b580a2138400b85770bb2176c2ee85d71a16350c0d6817d0061067622b805082330ed41d884470232301c2128017004a029c02887e502a603340bbc25102bb0d345ad41198992057408c80510aee157405e858502ee12bc419819d0faa1f14251867706860d1c6b48856833b12d402885851dc21a1c1b5859f108d05de4208837106a128c1a3815f8aae3b820aec11900a217742ec85770aba02f40ae87a502be05d634d86a9113d057e028855d0aee04640ae85d90bba1e940ba84a302be19da0bac44707620ed4028855d0aee04640ae84af0846022c2ec85dd0f4a02f43e187cb1ab61c140ba886b113e1e9c4df887c82eb01442c284b50d0e0d841b5859f10e9057e19e834710b5057602880bd0b0a210441b84b50d36128c1a3859f0cee20ec3e1836b1d45046602885dd0bb2157405e858509921f1c26287c31ab620cc0668687074a0d9c17d8800819b05644034051904a012c028406789de13841da83b102be0572028c82b0b0a13bc27485ab00ce033441987eb097a209434f80510fb61d4408c8a15102d02ee00081fa80cf209421984e909de16ac01484f3029e05d41b8815302560d3c03383a107463b945fc811f043a09cc6d0813c80cf20940a983b3003e005c1d8807f0cb6116437f80bb00ce26a20bac4e909de16ac0a780d1104903361d983b50982033421e4161896a014c77040d181a2201a0afc57b180d057627784e107622ccc2bd842481fb03f441541538fca05543f54151869e0e72089c04b104903f6226881280c30dd407e404b817a199425f811302a2116405d867b009607c435680610fd5054625f83b3003e0ed40128ddd0875044e0748121086e044c05e8119097e0e04215802d1019048605886450da10466415844f101900b61d983b1005a36341f083e9186d044e32d864907e103f6356870680c30554403830700c102f635580bc805b0ecc1d88d2f005a34e207cc3b5076217842eb8c06817b12fc05e40d58d5227c2068c1570fd502f638183b3003e0ed4012859b088a0f0c06740bb825612bc6bc40af9cd602ac4e240959d7a07da03ac34b00e902063eb86c5144611ba03bc3431af60f6203ac26905ea0a8a038c26905ea01be1b782dc80d70dcc7664065854e047c15040618fca290c419405b8f8a0f62029cdbf099501463f58ee11065013e18080c880971f940a987ea809311fc09e4039803e0f5a01bc6a50d36231201ac82b0aca1fc2016c3ef14e1006e1268e8880230d2c41e400d86960e8a004c34f1d8900161a38565094619da001c23d1c39000614e8005088e0004006877100ee014c0b18001001a006c27c80030a6a0024002804f00222e8c5b0803508160f142e58cba8023058c000800d003613e465880030a6a002403d8005009e170c0088ac71b261e2c0dc86b905a22dd4291854a80230344004400d8012000429a800d1762069c0dc8b26801b000c000853500120014027800d17462ce401a850308160f1439a875703462e2433284510b5a171c5f6839b0d650036004800d034e2cba006c005000600240278ac71b261e2c0d381bb1656376c291864d1691000e0008535001200345ef8003034e2cf2001c00d000200445f880770ef6000a008c003001a00140008011167a1dc42c2844700a1004600680010a6a2f7c0d38008801b00340008535000a111c0ba816300fa14540f7801b0022103453f8a6b0342299a008c1630002145400d8005088e05d40f7853502a10036002844702ea00345d381ef00050036000853500120014223817502c600345ef851503de2f22006c009006a001427f8dc51b261e2c0008009000a111c0ba804f000606ec0d381ef171a2cf432680770ef600345f885230b72152a001c003000214d4004816316c22d9c0d3851500362c9a001c0010a6a0ecc0048005088e05d433381630372067c5ef8b3905e602042a18eb880030024002844702ea00040018bb900222ef40f78064802300045cd8003177200142238009009e125c2468ac71b26069c3c58b31030a02bc5e04003801200045cd8035000a111c0ba804f02c6143c0018bbd0a06102c1e287350f2a00b40e7803700222f0201bc5b31c9500b60008b9b000a000c5de840b001200d40278503078a1cc428783a90cd2199c0b18c591d0a005c27b853700922cc45e181a305322e02004c005088e05d4000804f02c6002428785351736000c5de840b03c6004633486670a62229427b4003800214d45cd850f000a111c0ba804f0cd2199c332816300fa0bcc0018a770bd62f042068bc7114a13dc2998799178900260028001009e00245cd8a41177200445de840b0b8600b453b8cbb0f5500b60168041000a111c0ba8485078100b60008bb916b202ec002844703c6001422383da802300045cd84ff000a111c0ba804f00fa07bc179808114ee2d642d681cf006e10343d587351b26) (ReplayFast.packedGroup 6 0xcbc05d81f90bb203320f1c26905ee0a8a0ebc4a70e390756203872083a709f433c40c5838602640628edc839716942d0803c838f0adc1598cce838b322415a8c8280ff005400e807e8373357418a813e836f116c259846c802f005c3da41b5802e160a0d9c017079d042e00b810a835f005c2ce41a9802e2f620d0c0170ef9067e00b8a96833b005c1ee4191802e29f20bec0170c3905d600b85a282c3005c2c94153802e0a4a08fc01713b9046600b86828197005c0654113802e2282082c0170f7903fe00b81ca81fb005c19640db802e2782066c017065101ee00b819080d3005c75c4067802e1652032c0170c11013600b856e8087005c0e2403d802e13da015c017005500b6033803d00ae019c032802d009a1944000832b063a0a7c021892680cb0474033803d0002019458381bb145901960d881b3147100b60168067007a1ee4032806907d201ea034c001145a06c451c4065864a0cac034811700c900b63dc8497091a00b4111841e805b019c01e8547005a1ae2049c45b007f129c233402d864a019c18e839d0656013432880cd01ae0c740348e5300ce010c000832b0542013401685f1012500b618e84851ca604f41928067073a0004197848d03f6364401f8117135e106c01640d78cca1aca066c6450a7a28cc08b82e081271ee40f1407b80022e040d88b0c80cb395c1708ab280af00040328057160d019600081b1034a2bf202bc1b103362caa01ec03d0cb60132021c00100862c1c58e82851571010e56e8283050e2b1201fc00100ae2c0453581d916cd00f6033803d00022c4c5c481a916c100f60008b1300ce2e2401e81af149100f608b804d00ce01945e5800116262e2424b831d090a0cac03d85f30bce2f7c082897f007e010c01e829f15a604f45d1842114fe0a0409a840b130501ee033804d00ca1234192841b0ede024c5d18043179600045898b89092e0c74242832b023a0a7c569813d050201ec4bf843c80f72bbc03d8b89064a199419583d318220fcc5f482e10e8e1d2415b8d5b0f8a26444ea89d313023b842d987c681272bbc0008b1317120c74192832b07720334608811d17d20b8414f809315a5019606b800116262e2418e848d064a0cac3288117182201945f28aef08362fa4170843105060adc55581451321035e0008b1317120c74192832b1772194408b806517ca1914577828317d20b8423482b7139d034600081ad03422bf2066c3e507d502fe0d681951671015e00080bf00ae2c5a05fc1d503a62a0a033c65f0099015e0eb8a62809b01340008b2300ce2fb40d9805680cf1984026cb9700022c8c02681af14b501365cb8001164601340d48b78809b2e5c0008b23065e125c18e8485065601344da819715c20a7c5a682811cf601a41668a8d1cda2fec0ff84290c222eca026c001164601345cb81af023a296a026c0011646046c52d81b30cc22fb2025c0d701b60c5409e403b82da077a01ac017009a00ca016c02d02aa055c4be402d92f205644c34029866e3ac200bc825002e00a43fd4017802e034401a8113103a02fc40b849f106605d46b4802d08fe132c6b1877514ca2002014c029006a205c00b80d10226207422d80bf093e20cc0ba83d908ce1f0c06f8d5b10c20c6c312880106f20bfc6b1810708fe0b8418b813c805b111c01a802d076637e46b44035802e209406687e48053005c4034025889e029200bc029004a00ec4158035104a00b4251804b002e20cc03380bf0d3e1fd4052c0530b1900a64128153005200d425780a5033900a63f5803b105600d4412802d09de13a427083b3076a13cc07e88130942005c0338b430fea111425f88330d3e161c0b040258076209401683b3088e263407e401f896a163200bc035005a13a400b83710496070c08c86e4802f00a400f8017004a03fa057cc6708f23472033c37104961f4201dce81006900e634d8ebe806f1e0401b81a9035a065466b40378076065c5564035806a019c01b830b086a358a01bc035060e044c27484f30c7a0dcc033882509c200e434b80371cde3b942fd8b64807320942518067088e044c05f84cb0eea356c41988010636207201ac113104a054c05780390fe213842798623002e05f427788170ff605b430d8cc50d6215ec01a8cbe815f005c01280ae819f0dac24840bf896a12cc45c4067819e019c05f40cf819e02fc01683b3002e0ec401280a71b3d033e05f834f095e00b427483b3003e009409e898d087e033c08f8371049e0e720c2c34f1cd102fe41289f70766007c00b83b1030a02fc69d8d3300fe20341f18c40833b20946c58152830b204c2b587f081770cbc05d402d805a20920bfc00103f101466478c97033e303a01dccc7033633ca016c0510b3e00ec34d8585005a00ec25a84a302fe2adc0c2417f89461614016803b096a014c0bf418589961dd46ad868706d60d9c438417f9dc2071c343411985f632ca016c02d13ed00ee01d805081f3328465e81a1192902f66da83d8807702f4419402d80a202f401680398d3620ca016c11900a20ed41d8802d01f212bc0ce8c07084617642ee8d0b1a8606b403e8030805b01443f2802d0bca17a473780cc805b014408c801f002e00e42ef803b00fe00b201dc0510072179c2ef81190fca06d40ac8119080a138400b803b006205fc0a98ab1019900ee1d8803b1a62))) (q (q (ReplayFast.packedGroup 6 0x2d02011c82709e2138c2bd87ed0aca05b400382ab1afd00561c98399104e13c42718165002a059c00e802300de15ec3f68565000e06841558b8d032e2cf2037c3930732209c27884eb002a059c00e802304961fcc356882f0b56161c0378b8f17220682037c7f302d2058c14f882709e213ac33d85870b5601fc0c1819703461ff4609810f00dd01fe0b2801502ce00740118b3f1682068202bc02d104e059402b834b074206541b7837506e21ff441787f30d32161c0c18cea80af1fdc016882702ca058c41086a500ae336c654819900fe30d202bc2ed0ffa2fe4104834f0fce05543f0402d82ca00540b48163004600b412782510fe61fb402b87e1014e06cc0f387f702da07143fe836f00de0b7c3588639104220bc34d8c53195204d438c810f18e5079e01686b1005a0d2c0d9816902c60a7c12787f309e213ac271816509ea0e841b7837506e61ff441787e71686060c0f38c6119b6051438c810f190906ce016825100ae1f843f6824f0fe60e3c1ca81b302da0c0c3fb41b3836635fc09687e702aa20820d9c1650566060c17e87fc80af00b412887ed02560d3c14c882f03661fdc0b68057071e0e6c6bf81d903cf1a6c4104057805a09443f6824f0fe606cc3fb816d069e05940e287fd03ea0dbc02b83a10bf20a9a0e2c16502c6060c1768c8e805b08cc01680970fe506ce1a980f103fa271204bc803067a0a4c139848f105e0d8410487fd10320bbc396402d900609cc1498233100602bc10082530dda203c1aa812b09e213ac271816509ea05a416d80970bde17ec0ff802d0366079c1bc87fd030633a4670840b19b9025e0e2882f02ce0b6417482f105de0ad43fb80970ff90b6619e8dd50e52356c2608d6305b21ff216dc0af0402094c1aa81c50466059c00e816310a60b6c3fe8379020e053216dc82f10060cf41778dd50e52356c16cc31b103109ce354882083ff059c0b1835503fd06ae354869b113501460b2816300a206ac13941af9d4a3ba4346417382e606ba16ac2d905aa0cca024c04908350b46392860c859b18d413882e0858709346be417d85f205f20d5c233035501ae1a5806a856f04b42cc42b5800226d2116c2390459007e34f801e828f12f40a340fd864203f205dc31d01750ace0008afc8557000458b42a980022c6a153c001162507660008b22800b1a9400241d183b20742107c34505850176107805c82e30d8c0b84211861a0842106c36304190a761b1886685230cfc360417d86ee05f2085c161021508b61a388bc81b70be406d411982d2046207ec32f01f908ae0e186cc819b05a40b2822a815302a43f6816502ce08cc11680cd062a0d341aa8ea1053902be0578802819b0054013823305221fcc0668e9085230a443f9429786ee1ff2148c23302ce279c14940cd86e2033414b422d81521fb4119822d054e0a443f942a7853a2da4149429d907221cc0ac8878815302a43f640af8fc2056441040a9815208ec40140a982ce058c119834d0aa607e414e8577046608040b28015004602a435887a515ca02bc2eb80f8853b0d3411985530aba00bc14c822d0fc21f1c3e18d5b104e20bc00f8820815f08cc0578c6d040a33aa14cc16702d219941ba8332835b0dfc199419589e213ac1ba8df481f3059407c819519a2066c68a4195832a06b467241ab82ca058c028819503563062124c24900650a36175826105190a5e1b8824b0491087610e888105de21fa14ac39305271f9c410815710050a4612583711d2232cc13e824885031a6c18d422b85fe0b7a104c16502d20bfc1e840d5894603520e2c12d0389080e0e085870575071e32683f0838b19941c08d7e81a303440e381c5190d071e15e81c7198d034667d81c7191100ce01980d1062a05940b4816306060a843b9803683ef05940b18ca10dba33f2068c0d100660dc41ba837306b208ac0fb886910aa210c42888630686098409384bd09461a6c0c1867504121f0c6ad871b04061a1a0fbc22b00660dc41ba8281111207dc43d4281868e08ac068803306e20a04436887904c205b41768477040d0a06115818303ee221434d823504130344019816519a20e44666816502c60822115c0d100660dc41b7837502ca058c42c889110fe21bc447823502da1a6c6508c9d072208263278036840f128c34d808c83ef05940b18235030605b464640af8b0a02bc104820718c10346737803306e20dd41b984f109d6138c358868b0af60344421884d109e211411c822a81a31fb427884e30d6215ec27580330d1603441b883750502222443681f711d6221a140c347096e049c358869700660dc41b7837506b2186c1408877111a22cc13080ce85030d1c44888c310f6098400281c11bad0346442861b116100ce019831d07460344019827d8cba02fa068c033063a0e7205fc16502c602fc5b08b0103362c9a05fc16502c6034405f8b1280670a0413e816702d200cc1994281874a1ac40b18165006e13ac271855084fb0e5c73740f982ca058c07c4273984206646634033802a0074011812b014e00ca124c16702d20d342a98c1b066508b627884e30dda0d542bc85528457161c2b28d16844305940b4878680df05940b4806e843b0bb4178888a83fb005401180a71b8602aa0fbc565110d07d6095836f069e35fa0f8c8091206158c48541ef845e2bfc08240cd8002) (ReplayFast.packedGroup 6 0x57449640838986358c49e814f1236389407b80e907022594041892d07b22e943e1823f0e2225bc3b686250209020e53689c5010602fa0c8c0030d5a39ba001c96d0006246c0c8894b0317055c0c54047807a011a0c8c003123625b41b88191060e05420c8c8d902aa062e0a788f0800725b44b8800312961a8c0ab815911e2236419e80cf120e070411b80a7125a2adc49e815d974a2592053c9c51cd6022c053895c819f056446c815711e21a8c4b2807f125a2adc49e823b174901fe5368d69138a03c42408099017e01fc18f80dd0195000e4b8836b12da12d406788d91ce225bc34f801f0faa1f1400289070dda25742b1844d0005033e25a812502aa23c41b98d59125a0d04738896f0d3e033c0ae8906819f161c0e08239019e05a413080b3061624f20bac63301a101be25f86910c6601ba0b2c305115d058e00f811282c3026c05f4113829e246a088ccb50b3618cc167803d01a2153c2ff40c38222208c0ac8155100a1fa440d84b302261ab471283f101ee030a089c111024a208c25281550fd2206c0b0883102262adc3ff40c38c4a030a0b0c82302c6044441181550fd2389407b869707e2189441184c70db6208c35288b5018704442568125075e0eac1d68470802f030c00b41118222206a08ecebf046e2e82088c7e30222058408e8165104612cc402881102ae1aa43f4818b089a20a455b87ff02ea1b6c418418b87520eb426584730eee1fbc3a683551d8610520bac4b9075e0eac3158ae706350596411811d0f66022c0b083a9075a12cc4088165082a1d34030877702c6132a0b2c449101504760b2882301e2037c0b084b302ea20541d483af075611943ad876108d618940c5811d0ff1062e34b86a90d3621241f8889c82cb03c441188150ff20594030816282c3128c0b04175824e055c0ba41119046044440a87e91cd61fe40b286970d52058c5d4880482fb0dcc03441119046049c2598e6b102a04443fc4175912a0444441414986fa015c0a44165894e0472088c3a9075e0eb4253861b0221058e34d883082c312a445541538d6201aa0a6c06b1751047e1c08068823b0ea41d783d90237186c6ef411581d6032a089c3af075a12e438f831a8223351423e410b8696379a082c4bf0d2900ce13482f90eba00cc0c540ab83d202aa07fcd27189a068c672404783860c5c13781fb0586011c00e40f9867214a2025c4b5096e269200bc4c107f612bc032804b064a0c7420d80170279012e095804b0935005600a81ca802f005400b40db802a06d2068c0150215033600a81a8819700540cf40bf802a0672057c015032102a600a817c812f00540ba407b802a0582037c01502a501a600a811e80cf00540654065802a044a02bc0150209014600a80da809b005403d403d802a01a201bc01500cd00ce00a8064805700540264027802a00f200ec02b002b007400a816502c600dc32d8026803b0c1402880270d2e007405481cf00650146013801504fa01ba00ec0270cba007444080270ca6015c00a816502c62a440288115012e0a1c32382ff191a31fc64f82bd1115025e00a816502c63274666819b1a2101be01380150722092202bc027002a05940b1811b00ad0076013801502ca058c00e80578cba2a4200ec383015e009c08d81150cba015c00a80bf0706007414987f7066e033403781fd062a025c0a6406f82360ba40138697002a0d54037813d0aa60d6424e855d1d51033609c813b062a01fe23f841a80af0e0c01381990d6500ce00a8033100609043f64027802a39bc0134051802a05940b18c6f18ea066c63c40279006009c120838b0151009e07c8027003a03fc066810d002a05940b181f7006e03440888051043a254c02b82c100fd044608e819481f303e40ca801502ca058c02b807f196a192c08d8a90819b033400a82ff00ae07da07fc015022203fc0fb4111822203e47128056822304440ca40f9802a198407c4195802a059400e802702c606540d08057019a04341f88197022a192c5484197802a05940b180370c820a9410e8c97032e31da0d0c19500ae06667128292832f058c1528197050e0662068c01502ca190417180d111161aa44474197802a0594666819719f1066644086a91109065600a80f90cc207da0b4c36b1ac1059e4a98bdd054903fe02b83c300fd03361bd8639019901fe27884eb09c613d403f8793112d035e38c8cdb1952066461a40bd832e3392053c56b1c1a3afa03fc6a90d4a2262037c12b06aa35fa02bc1ab118100b625180bc80471f243e7870f0d963aea00ac01500460c1c4014023802a0ba4016823300460d6c1ae836106be1ff43f9882f0fce03a471284c3044a0b4c6de4023904e1a9c19e8383071a1cac3e280af0d4e0cf431b880f0dda1fb40028820802b00b400a825d00460d540574023802a008c016825b104e200c353805700fe13ac27184f502d2058c0ec8ca901fe0bbc14b4057802a008c016825b04ba209c40186a709d6138c27a816900ae029c5cb806e814f00b400a825b004601fe03f80d71afd01fe1be829480df03fc1be829280af05940b4816305e20bbc0cb87f70ffa0a841108b0f0c7e2d32011c12d05250056016882700ae0e641c980150fee008c12587f300de1ab4417406f89e213ac0b281630cf616ac2c3806f1afe2e3c59f8197163101be1548b91032e)) (q (ReplayFast.packedGroup 6 0x232446f8237092a233c1c086a902b223242518a0b11ba159415b40d5860a0e0c33d84b50d460b8c00182df01e227146b4808b08fe358c06a826f05ce0bce12c89bd0d6615fc0f88d1a85cf35a423f8d63138a128c18280f505cb01ec2658b37060a111c5b98df91c2e36a462e800b01fd03d628680f50231035619e8b83120624e40e082810faa1c043e281db130a035216fc15900060cf4464823705bd0b8e19e81591cd6232411b800305bf1a8c0ac84c11ac6233c079c2ef057501be1c0806f02ca03cc08f42d792d60c6c49d42c98ca209ee7358c1f1389066e6da819a84ef02cc55d422d867e07041b48ce70459021e0968665070202c41f880e9010e38920e9c4bd01f618ac16441d195b20772081c10316a506ee1a187c503a5069e0e0856501ba09dc0e882d681bb3b3c13d867303b9036618b80dc8027004c007810c810f021c06c41a5834e0b7c0d281bb18390b7e67181a31889069e6928c33034e336216dc16d13150b6617f8a4681f303e43ea42d784723b52169cd510fb10b0e17b82b480bb1c2c02e8212857b12f41b580fb0c562e1c5b787d90622354215dc3610e59038e17780e2856f0bbc75442b584d22cb2159c44b13810aae07680f300390a9e2b582a71d7d0aa65348ebe854f1aec3e542a58b0e057a13fc27f0ab10a7e25e8220853712a40cd42998a9e009a14bc565000a382c01d429586962fe2149c23515990a263e18ead0f910256355809484b71abc49841c98392096a0bfc351038605fc15b428786220a22137c7750eee356c3e2831b04dd04a64a0801f122102ee09480ba8077090c01d427d8d3623da139c69b126509c634d894284df3afc47e425b86ee379a01ac0010069095625087510e4e1062124c349044108ae34d88de844b113448f42218d322efa053c6a7014d0456077811483371a9c0cd409f8536027a085c36f021506e61048a0080d70d2c03541b18d4e14aa0cdc56316f502ee1df83bd0175061e75f89b2823b0cf408e40899aba0c8404481b8806b070c01a404792ee11344b14035830e011c01a8332808f09c40c48046817b02f40d281b1192903fe07f819b186a069c66d40bd817a32f210ec1830539082e35486a5129d0826354869b0d4a28120ffc3511ae507f61ad835d122102761fd84570875010e021809d003906b633281c3035907de17882ef124507d6175893a8087010c00e419b833603fa04fc0010415010e02183fe8113120c04440998132027a0f7c449142907ae34d86a512ed07a625a802c83cf1aa434d895083cb007c2268052813f027c00e41d98d560b3c65a859b0c6600f4300405786fa070c1aa81a10092052402b80bf09163572024c10101d601220e5c373038b1ac43834113802a044a0dac4df1ac906ce2c381c105761f0a0d5c149091203ac6b741a988ae020a0d0c35505ad067e1838cb2833b161c0b440cb8132120406580bf01b906361278e70809f092c027418b87f2062a05dc0bb031505860c684e709b6188c54f40178982028425780170f8205840dc403386a204b4134810706f20c2c4d880cd0065066e0dd8b1483330c1c35685f6832f07940f5833281c3199c6d540c3818603820cac0c30ed1062e061876a825f030c3bf40bb81861af2051c0c30d6d01ee30f862100f5006e1be812d0aee0d440e1824d0aea006c36c80bb014600dc09781ee82c70934115415d80ae2c2a089c63f0da104461308b9c81f30dac5dd40cf888e020e355811080d70dd43568ecc800725b4001894b00d603e40418971019e044a001c16300061ab44b84003800625b40b1839b00d609444b786a50496246c07c8233003e161c1b587d50fae1f640ae87c50e261c2c4ae86ed11b232b430a818b125a2adc49e818305da098410a82bf0166063e07b8d96831703e41b9886500d1058e07c83731d2a01aa0aec4b50d4a174a035c06b12da252c001818b04a501ae4b68907068e03e4001815d11b20494035896f000a1f0c6ad816312e2212c3568765127a2d3c496826112360704564406b860e03e41b98347000608cc12786b112362a2c03581c1062e24b40b68a47127a060c17684010b0a063c058869b12e1063e66d82551951057648380f902ba25bc00287c31ab6058c4b8814d8d5a05320b1c16301f105761a7890701f2000c12786b1123601ac5fc892d1752144449e816d12e2060c34d8c95020b3b8c55980731b2d03e608280f9129504160ae88f081f304144b880f900c2236207cc0f911e104164788105129605760ab896c820b25b40ae810511e20db425e80030466063c128824b0dda25bc48d895d0b0e174a0c7c907031e24f4082896502ba23c40ca896f000a15943e187c90f96356c3878705003e3b8448d8585032e24b430d82ed0795065e1b8834f060e35a473580f1138a2c8423f848300422cdc55183271c2e2a6a0cac307120e0d3c35883a1063e2c844968511032305b41768ca8831f04141a78bf9031e1ac44b7418f85f60d1c082896502ba23c40018233000a15943e187c90f96356c3878705003e135c48d8625031e0644496816d0c3600ec0ee808b06221ecc06f828e83230dbc0958d69090a042a0aec69b12d9041647888d901f305544b640a79ae235ac07c400392da000c0c8894b0107055c47884c31ac624f40a7891b02b22364354833d0106241c0e08237014e) (ReplayFast.packedGroup 6 0xe4092815901f2212c08f89051256252449d834504c2212c49d80e901661ab473780b104662d3c2c28055123103e601c8159024a004c098811f120a24ac4a48003031a246455b896b127603e416b403f807e116c001413180720494009811f120a24ac4b589690006053c55b8919052224ea08fc0390006116c0a7800b010f039c01f403991ae00e408f86af00260d5c3558086823f047c090c14f0331047e001845b0966389407b8013119a047c3e187c90c3600b43b0875f08c606dc1ef8bf28073235c55b88df029e002c00183d90f86356c18d88ce8027128c01c80131ad227147358483026223b4090814b000612cc0b38777099623b4223844d13b223d20b3c7c50a2d052e73589c5166e00840788305021a0232098c2750175048601c80131cd60c1415a88f7096a1bfc06a84cb0242238206ac44911d9004e009827501762eb2039c8df02b22542009c2750176035c180834b007201ac09886b100063b945fc831f01aa185403987c90ebe004c06f8d7711dd004e5928013024504c601c88e100d623d419181308177053c00540398072055c4a481430072055c25b80bb1876251c0c28ebe817700e40ab88fe80bf03ec22d84b7024e11342b184cb04aa1d2c3ba87770f9a0fdc1fa86ef0ec21d3431b8dd306ca15cc23682b3082e0c2430b81f30c5a017c05d403980d6052c0b381431876055c25b8949128e23fc01c81858f9a05f63a881ef0dfd059e0ab89508297052c0a180d682970d2c0aa814b0d62000c46b88df17f2044c467414b82aa12dc0a188c911ba04c604086fe822703ec08941218eea1ddc6ad87c51d7e26544ce831b133d04360788353025609a41bb80a903c5035e18280f10f6639ac59b8021056a02366c88aa280e732b404689788027004c57d80d704d601cc086411984d22a4c15581310391045e4e28e6b00422cdc08640978c3e025a087c1171c4903fe32f81c681ab1e8408780d50e89025e31080ff012e02c2054caed0151043e28587a081ff188430f863f021d035e07f8e8501ad043e04b86d081eb1aa4226819a81ab137c26d863c819b1a6c48640278a9a178c2f7821f004d02f62b28347054902ae487800b013a01ac01989211cd603c43d9869b122e022c05e8e81008a089448f80030156244205ec09d0066238c735891700d6248434d84b711f2021411284728157158c14082550fb502764718157122502161a5830501e2071426e87b28103128c002844f1b6901166b4848501e204ac180834b06de09a40c281971cb900ce47181551195007e02280850155002e00580d5003e243a00ac07f0029007e48983731dca000c34b84b30eca095c01989211232244422d831b0c560202005c00b01aa0274492834d015e002c06a8925000624cc05e8931003e08f43eb87d90e261c2c1b984c1156e106c6ae892301ee02cc315821c817b002c06a89251d020272057c6ad1715027600580d5124a027413986a504b5027600580d5124a23ec0e0809d126202bc05e84c3109603a449180b306c600143e18709042e16143568a02817b002c04e8931015e0354492800309660dcc47d81c11266161c3bc8168813b002c06a89250d5e002c499800b01aa249400183730d620c1c5458317148e248c082862b030633b404e8cdb1ce6192405e40af847223ea00fc933003e24c204ec0d718b203fa005c09d00de002a04ec00b0eca002c06a809d137a125407480b311fe24d44a781c106c6060c4fa8004802b0c141c080e901ea073431080150241027636d800a8083085418880b3031e2dba005c17d01aa002c4a882090082000c0198187129e24d400f862b0fae1b143ea87c500060d441828cad129218542b9886501ee046411b40418412061c47f894f0f0a007a005c0d512a21a6c06a818709820c1400583510066000c4a489350c560c6c3ea87d70f8a1b1465685730c2a03dc432814b02320334151400b86d60c1409280d511fe0d140e0809d0016000c2608d63126a0c6c3ea87c50dbe081c12f861502ce01040348315054603b408780ae813b23fc00184c1013a251c13687c31ac6356c18d8934813b000c0e0834509820dac18281251ac624d4315831b0faa1f5c36f86c51292116c2b9846b01ee0abc15c83d30296336c114809c830f061c0bec3731dca0c0412b817d0ca2219212bc15306e6095c6ac426f86e63b941808d6900fe11fc1648ac2830f079c0c388d0846f0a8c07680ae830f25443a78e6b00fe0bcc735830500fe000c07885d108fe358c0c380f5058e0b944e241878eea1ddc6ad87c50636061c4f641f78b0a09da08fc8dd000a2322089c62b0636322c2b940d582b2035448788cb0d5239ac6b4807f122e000c23f88f91d7e12cc6b187c3122211cc6ad822506361b6c49040d582b203540018113119a06840fb811f126507de19e86a9156e03cc491411382b201fc0fb88df00df03a41c0830500de01a4066886502ca187c08941f782b20cf43548033119e000c079c23b01e503560ac80d511f6233435482371266212c00b892903ee047211bc6a9002e24a475f87c31ab62adc4918281000503561c1830501aa08dc7358d69094611fc1378d5d04f60b7c1058259137a15fc0f88cc084df27140458e6b063e0e04137850c85bf27140458e6b09461b6c07a826f921a30344b18615180908de19e835d02b2)))) (q (q (ReplayFast.packedGroup 6 0x20a015c6ab0d9e00aa041c0830012000c259808502ae001447780cf005902160018009010a12cc041800902ae23b447a88ef089a00b2041c0030966004400480050dda251c4a4802d088e1134041894e8113002400c8004810b1bb4002405f8116017a034c94100cb011449840119d320042011c3750d5a397a008c0050013004410580690d52008c03280110012264c1828697010a0b0465a831f0c861432015c4570055021601180111759019603280110415019603280698022079a015c59b196a0b3c451863300550196008806900ca050c34b8bad01e2059465a82cf02e901a6032814300221a5c5d68069138a052c6b48b3710be166c1678db714bd01a60088c3a80cb004400486a91249004600881eb00d6004400486a512610136740808480231abc0088e8101990046357804d0022073c042822b0012002c0aa827c809b1abc00482728047002434b89bb00150026004802303d50026004802303cd006603280eb022a013400c809880cb0684034831f06aa04e4065813c809b130407780eb022a0194044400982020d3c34b800917f23a040e58023009a09c413e80e70199040601181e700463a040668e71049e008c183833f0d2e0134115812502aa09f41b98a8b062e0b6406a8270809b1a6c49040238046013410540238046013409040238d4a01340308022809b1abc02640bf849a1f42026c04d0d2e366434b8cb5059e115c319808304a602fa026c697117e01341e18bac81ff0bb4088404d95aa01343548934809b1a5c6cc82ed04c2132413a8697013a060c07f804d097e32d40d78cc70c9207645af404d830608cc12981a102c233542fa85fb196a370466b86ff079a1894321804d19a62e7428e83ef0e2a05ac37e81bc81ff1a5c3268cb481f309840e0816d05da0c4a073c33f01fd035611a816d03820d8c13082ed1d9e19ac18940bf805618143038591053102f61dd86fe81270cdc11d8eb480cf158c1758ea88097098405f403f8d3202f201cc2f70231009e2a780268047046c4b94005800a241400280390096008c01f834f0d6201845fc890d01ce23f2025c0051216001401c804b096e00b422789008097004c47d403f82aa232201cc00500722382002c039007e008c049806100960d3c183801311de24ac251800512d21ac45fc8511032224ea002c06112d60db419f834f060e159400280bd02be1f0c3e589190b0a356c38283710d0a0544312823302da0a5c0ee808b037e362c09c842d08fe120c07580ef00ce03e454d4093807e00e4477815511ad02064b18b7f122d00fe0118039002600fc04081c506de018408086ff00c2000c191861b07b2024c08787c901be1c3c6d380d5095e24e2080c8e51266248c073c1130005020601c8023007e0184191800300261bfc07380810126043c06f8e1b12c1039e37f8081126100fe001803f0966008c35883070072004c37f81011ce20cfc1ec810f012600b412787c301ce111c46388cb11aa05b409381c106d2142465482790e35046e47a815511b900fe08d8039000612cc37f803f02aa020446e403f800612cc01f411b802600e4080c8e502aa233201fc03f0102269c04389a2807f02044bd4023807e23fc0118039007e004c0808948821f112423941018202000c75f87c90ebe1f0c250845b08e623a449281270c360752080c4b3096e266207fc1c101fd008e01f8023128d035619f816d0239028614381da8137046c75f403f82ae000c0118039002612cc47288ef005a035437f40238072008c47f815711c1008e0808013021e008c08f8949124a0f643e587050f921c3c3e18d5b0c360cfc25b80a102da00fc045809b0526244c367895106da04c4342411f8046047a098c62501f224d408ec2ed051500fe4928d671292037c01f402382ae00e4009810111ca0ce45fb816d05e2008c04588ef06720f6403b87cb061e2aa2011cd6711de037c30d802307b1043e009810f0262049c4a78925067e00142b287c30f921f2c3878705023a26f44898369034e08b41e5411d821e253c00287cb0e0a159400989250202028412e817907aa00ec359808b0b520472098c10f023f00e4474411d814212bc6b3813f01d60c5418c806704ba08ba087c0390026055c19c88e511ea0914087825911c60d740e084a3000a15943e58ea90e0a069c2d38b630506277c5b6410f8072055c47a88ef000a1f2c3828565048a00e4009815711ca0ce4080861b021e022c01d410f8f921c3c05084af1ace04fc21680df01d60c5c011828d003a0ba454988e6820300e45d640ff846a1b8207ac4a101e903e617f8bb706ee040c00e40d982b224d205fc2ed15e1015619b8054807300e405f814d1c4a212c2618381029e064c00b86db137a09642bf81f11996043c07f8c29034633d205fc0f9029e002c05f803912d624144ad8919096a0cfc11089690396252408e8ab703e902fe08f80f9029e000c55b845b0016127c0f4834307b2186c3e187c90f96356c3af87050636118c488893911fa103420589368163358c08382ff016211fc07786e70275012605080490202057405f404986fa052420d80eb0092122406c411f823e03e401c8003029e002c2598951005a0dcc0e28046823f053c1c1800b156e24846068ba5128503e600b80388163358c08381aa810f116c043405585d60aea01cc4a30026) (q (ReplayFast.packedGroup 6 0x356c38889090636070c02b897511e60dfc07d8365044e0afa00ac00b0026005434e86a7000a25cc75e8974802b001400980150032058c058800b1d7a11d448482f10482007e03b89668033002c00a800500263af44ba80b111e612ec4af801912123afc3e18d5b1d6e189c3148343095215ac0af8127040200144af8ebf0f8612a440f85ad12ce116c39083f50b1e1e7409783bd0135006601a8012802b002c00a8005002625cc376890915be001405888f306be0bc40d840158016001400980b112e6257c479829b06be1f3c36580288027001448e80050026007c00a8061060e00b4220826f03961a5c4e889e513d627a400c84a7063626bc3ea83470aca1eb2016c061002e39ac026800511e624fc4ba895f12e612ec07d862b0442161c184818316dd005601680331cd6271403f808b002a0112025ca690ce90116002894d12ea257c484869d054d00ce0028013125d00b600f802d000a253449f8975067a1a74079402d800a004c00f8017060a03c44a6893f03fa00b44e28e6b022e2c7a016c005129a1bb44af802d12e61aac04b402d89520cf4353823f0ac60ada00fc013003e005c02282c2803f2adc009801706a603c40f18615003e00144a6897512ce0cf434e845b094e19d43e4875f1cd602f44af401f86a603c417f82691cba04ac5f089c51cd6007a00bc005125d004e002891d000a00b400b834300261b6c4ba869d156e24fc13082eb0c5608343e18046805b001400b80130396253200bc005002600cc00b8973005a25d2023c3d912cd005e00b884b000a0d741a1897312be24fc353823f0952019a019c033000a25cc4ba869914561f5402d896680670014030894c805b001411f86a100aa2adc49f40138026009600288f280270014012801312ce24744ba869d00590096002801312ce247401686a712e6001434b845b097622fc65a893f0c4a03ec3b687170ece11ba009c005004a0d0c13a800b069e3a0435881c5060e2fe41ac85110026263c4d0898b132e0b6c30d82ed160603e2009c127000a24744b3861b002500960028343129a24744798973097601844b389750c36129c5bf86991a91004e0028909127e0cfc07c4011800a0862005c005129900264ba80058026001400583830961001600580130012001400184b30706018c0ab80110dda015c47788ed11ee0094472805111ce0a040be87da804b004c00480050016015c00186ed0176055c477801111ee0f643e180351ab60a04473400b808e002400981590066000c012800b11960cdc2608d6301e6233a023c089004900ce0128009000a004c0ac80110032237a012c0130012001400184b302ae0e0c00889ab013a23dc1aa86ed182e23b401288f5067a00cc47280f1138a35a423f848301e6239c0f1861500f627c416287cd088e3692019c0130012055c477802d87b21f3c3658092804b00240f24013801200140098e810049004e0168025001200147408013026626ac489800b0026000c099801100e626ac2608d6301b2032c1404025804a053c01280130012000c00580871232009400480130006002c0438969004a002401980130006002c0438587008e012c49d4047956e0092019c009004a004c001800b010e00444b54025801200140098133135600940cf8032804b004c099811b0022055447b8003094a1bfc2598009004900b600981330961004e05f8013005a053c05f8013005a002c00480470faa1f141ec88d6808f004446f802d00060a04280402d801200140cf803311ae00b400488c70022237c002834d0006044c4678e6904a2046c22788d2805b002400888df000a000c25984a31d02029408d4013811202fc0098009000a02fc0168e8100120014376800309660044023805312c223b4040895b02261f5449c87c5008a0f644944053801200143768011008e000c25984a3089a25a447a845b024e044c0628068805b002400280bf1d02002400286ed000612cc2518011005a25840298080805b002400280bf000612cc008802d0156017c4b4896b11de24ac2b182210b0e0dac0228e1d061224ec0e982050de9017e0048005005a02ac05f80030966128c26587751ab6017c5bf80650131017e0048005000602fc2518011105a25dc47b8933008a271402f8084805b000c2598011068600b44b4896b0442246205fc0bf11a1032e31587d70e2603fa05ec0bd08c502fe00480050dda000c00889511292251c04488e9024e044c49a80bf08922512062c3d90c360a2205fc009000a000c4a4845b0dda251c1aa84b3094600b426589250eea1ddc07889c50e421f140f1808b0c2a11ec20486708133002418d8128810b00444a1403d83860d440bf817303f100d61aa812b018a167c12681c306ee038405f8189006a00f40fd40138012067c00240118022002404286ab0026025e505831f196a0c141678633135a0342041c09710c900460418009010a004c00889ab00061bb404c80bb8966055c47680f511e902664d5800900262714045800309661bb4251894f1292251c2b1844d09961ddc3a682b30dfd02160428083810602ea042c083002224940ab88e48107021436d809900120044042884b0106056446788dd0962232c11f8ba511ad02660048011000602640438948805b12cc004802c8133004404188d0810b020c0088bac805706a401540838112) (ReplayFast.packedGroup 6 0x1f5c3ec87dd0dbe1c4c38586cb071a0ac415782ad004207dc14e402186d60b4c34440078012013c1b58035038200cc20284ab012202b40038021060e39c411980268043011402740078ad600d2002c033004a001402484ab000e00241b689ab060e008401a80ad0122008c7388233049e00040e0856b004f00d41a281250ab2016412f80df004e0d2c151861515b5009e01a801700c205b41078c50804701240108035001212ac012804d004e00a4011804e8053012401a8091009a159c10080010afe090c62b4027860e00fc0364021860e0024024802519663a0402780210099008e026801706820a7a003c025000e0da40198005009212ac09289ab00d6008c18386ad002e0cd41a683a5006a08cc048856b0382016413f8ada800f26ac18386ad00020e92002c005000e1abc002802b000f0014003806b1355001e02b89aa800b0094004803313560c1c2568349000a08041b88cb3000200d47378e71073a1a5c0268317063235c42b287c302be1bbc6ad85851a5202cc2018066800b00cc01289ab0012013c0028e81009a001c0288587047a060c15e8002800f00cc004802506da12f44d5804f000a3a0402680070faa1f643858027037e1a643e28cad0c2a161c1a484ad02be15741a6830706de39a400a826900ea0a8404f81ed090e276a013ce81009a1a643e28cad0c2a0d2418381250dbe097c00a8587069a219415180ed047a05a410980b30302060c0218051021201c2002c04f069212b418384bd06da10140928005006a070401f804d1ce21ac41198027002e0a5402880470306000c31580fb08b60af42c5858908ae286c014802d0072075c3b18d74805b185c13382d0805305bc30c856903a1009e256804f006a00fc02686b11ce208cc0e08349060e0db42028125000a09d4370816d00a20dbc5fc83170632000c22b8509006200b43aa8759004e051405b80b5018600a404780a308ba098c0694029841e00a2013c23303820db401380f7028e1bc4379870116ae06ec385803b04ca1584704858b025d009e17082cd05ba009c1db8a3708bd01b60278001019101a615d800280c7389403680e880bf12e4001405b840208ec55987d280770d1c0b7856903b900e6093819503161d5c05a802d028e05c466a402f849a366a014c33f00be04da00ec14f009d00462b28699036619da007c00b0476013a003c4bd16fd00060278001000e00a41258035068e004434b805b005e003c01c8015003a053c012401d809e00a400886970002003c003802f049e01341258035068e016c01c80170466049c0b686ad00120db406e831106e21f0c3e487cb1ab61c3c38284d7007618940458103176e10b400e8063006603bc3d94063826a0a3c30d804680b70144176801700d6002402384a70cee1f0c6ad80648023093c00783711da6004201cc371069609a405482a08053001c0078001049600d401c801702da329c127805b009a15f40148ca48073003c1a58371074200040078ee70496093c000800f000e0d2c0318035009a03c401c80330d861a5c6b887c31ab6008c004806780a2019618d800280c70cac3348b8d16120a82003c24b006a093c0034059868a1b240f0400f849e0e6c181801080030c1c125800f1ce63164765824f009a01640d28001044605ec34b86991b5e002202cc035000f15940264001801e005c12582cb1ce631ec62c8ecb000206940bd821b000e34ac63e82851a9d001e003839905aa048a007c16b049e092c1b88233001e013401a8565068e001c02c803300c6011c25386770f961c140ef81dd011606fc04f87b280c70d2c1b88a3a80b3093c026824b006a003c1a5851302d60dc41198a3b0aca1f1c3e587050d8e077c272808b0092109422385d500531524014400f849e092c02d8515036a03f42ae834b00b201f409c837107421a5c568814f1db2003c0008033004a00bc3e3806302161f0c05980510dde0d94001406386e206d402d80fd0462042c39b4061989e3b2c62c8e730349017e37586e90e0a1c3c050405b89b601e202bc6ad0021015602685630091014e00586a700990016002881e80a3001449f404f800a2472026c00512e50126002895e808f00144b34035800a2422019c00511b500b60028452805300144aa4021897a092200cc00513ad004e0098002802b0014023892e8027004c00a801906e235a402783011dca11fc01082c91ab9008600980150032013c06b401f800a242449f895f055225d200cc013029e006400a89c51cd6008459b830500260434078808c8033001400a80f10282004c02b8305021a2534479895f127e0cf425480fb003225d434e804b0c2a143412f82ef01c90066002801500262534086893f01e205044af833d06a604ac04a81ad12e6097c35382ef00310056002892f002600541b881c5002600541b88029060e1c1c0a88233003d00a6009819f0029007e0028697069e25cc4b3890902da0cfc30d84a707b215940e887c90f960c443878705051e3b1c0ef4015800a002c00a869d0d2e004c6cc8974802b001400a800b002624fc13082eb003e00a4484803312be01244798b99005900ce00282a9005b1b3c4ba4029800a004c02b809511e62e644ba401f800a24fc1ad82eb04c20d0c4b9801912be1bb44848245003d0066002835b002612a42b1829b1d521f0c11982450dde))) (q (q (ReplayFast.packedGroup 4 0x1f74365800f07190036028800b06b60cec00a804f012a036c02984ad003a00341748083003100760268247001500360e180951d520e342ae80550e5607fc006401581d202cc71280f7001601441008015083a1aac2c283f1001e189407140158016014400a806f00310056026823f06b60cec353838d0e561f14037801480232adc002400d8f8a0052003c00d000e013401a800500660044027801d145e002402f86990f0a163200ec04d047207042b28033095a0de41a281250016014c1858b7b06ba02cc3e18ea90e361c241748107042100460068499000900360038033006a0014092800d0022005c028804d00ae000c0048291003900460068051000e013401a8033001600641ad80a6801b0144003804d006a0014019801100160c14006800900c6053c027825900b500360068345024a017c00e86a1048a07042c382030b1a067439487d900ba3752008c04d068a0dcc0358d5900220022006c35906b60d8c1b3800b00020024356800c802312b411980110001001e00286db000a001c24c8007031a002c004869d0046007c0014023800e26fc0024007806600d41a28005024a013c003804900460dcc18386b10742054c18b801705b20144082818305da035466d40238012013c1b580350382017c0058b5f156e014434e80650faa) (ReplayFast.packedGroup 2 0xcec004804d0372002c12382ef00d1003e008800b00a20bbc0198005000e0044006800900161a74028800f002e09840ad8046801f00cc002800700220034004800b0d3a12b419d8051025a0d44182800f06fa09340e1857500361b6401b8003005e012c06380c10c2a02e401e400f80161a741ad833b00ca)) (q (ReplayFast.packedGroup 1 0x144005834d060e2a2c0578b5b000605dc34b800904660004315831b009a060c02f85870fb200843858040801700440288007000a00cc006800f0016) (ReplayFast.packedGroup 0 0x4c00280070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25069 : (runProg 6 (evenMask 217) (s25069,get4 s25069 0) p25069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s25069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4004 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R Z5743 u112 112),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6708,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2888⟩,⟨⟨(R u1 Z195 1),Z4426,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,Z6082,Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z7312,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3229⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4803 u8 8) u72 72) u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1451 76),Z6356,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2527 49),Z7646,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3528⟩,⟨⟨Z936,Z5115,Z936,Z936⟩,⟨(R u93 Z1595 93),Z6500,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2785 u126 126),Z3769⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4030 u8 8) u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z5960,Z1180,Z1180⟩,⟨Z1971,Z6818,Z1971,Z1971⟩,(R u124 Z2987 124)⟩,⟨⟨Z291,(R Z4553 u100 100),Z291,Z291⟩,⟨Z1355,Z6132,Z1355,Z1355⟩,⟨(R u45 Z2331 45),Z7511,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3273⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4825 u8 8) u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1490 93),Z6398,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2576 49),Z7699,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3594⟩,⟨⟨(R u20 Z996 20),(R (R Z5293 u106 106) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1655 u80 80),Z6546,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u103 Z2827 103),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4188,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1212 20),Z5996,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2027 103),Z6858,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 Z3080 124)⟩,⟨⟨Z340,(R Z4706 u112 112),Z340,Z340⟩,⟨Z1382,Z6188,Z1382,Z1382⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7559,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3327⟩,⟨⟨Z722,(R (R Z4845 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1506 29),Z6436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2616 113),Z7803,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩,⟨⟨(R u29 Z1044 29),(R Z5526 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1733,Z6588,Z1733,Z1733⟩,Z2851,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4336,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),Z6046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z7106,Z2156,Z2156⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z465,(R (R Z4769 u8 8) u72 72),Z465,Z465⟩,⟨Z1409,Z6232,Z1409,Z1409⟩,⟨(R u113 Z2509 113),Z7611,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3405⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4872 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z6472,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u62 Z2743 62),Z3716⟩,⟨⟨Z1119,(R Z5618 u106 106),Z1119,Z1119⟩,⟨Z1821,Z6658,Z1821,Z1821⟩,Z2872,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4009 u8 8) u72 72) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1158,(R Z5760 u100 100),Z1158,Z1158⟩,⟨Z1930,Z6737,Z1930,Z1930⟩,Z2893⟩,⟨⟨Z244,Z4466,Z244,Z244⟩,⟨Z1328,Z6090,Z1328,Z1328⟩,⟨(R u109 Z2318 109),Z7341,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4808 u8 8) u72 72) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1469 29),Z6362,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2549 113),Z7662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536⟩,⟨⟨Z980,Z5213,Z980,Z980⟩,⟨(R u16 Z1625 16),Z6512,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2802,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4035 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z5968,Z1193,Z1193⟩,⟨Z1975,Z6824,Z1975,Z1975⟩,Z3016⟩,⟨⟨(R Z295 u72 72),(R Z4588 u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1359,Z6146,Z1359,Z1359⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7521,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4829 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z6406,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2586 49),Z7725,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩,⟨⟨(R u20 Z1000 20),(R Z5306 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u103 Z2833 103),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4211,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1225 u8 8),Z6008,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2041,Z6871,Z2041,Z2041⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u103 Z344 103),(R (R Z4753 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1386,Z6198,Z1386,Z1386⟩,⟨(R u16 Z2455 16),Z7572,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3337⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4852 u8 8) u72 72) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6444,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u20 Z2647 20),Z7835,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3653⟩,⟨⟨(R u93 Z1082 93),(R Z5550 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z6606,Z1737,Z1737⟩,Z2855,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4366,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6054,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z7122,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z480 u12 12),(R (R Z4773 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1413,Z6250,Z1413,Z1413⟩,⟨(R u113 Z2513 113),Z7626,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z6478,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u62 Z2752 62),Z3733⟩,⟨⟨Z1127,(R Z5643 u112 112),Z1127,Z1127⟩,⟨Z1828,Z6668,Z1828,Z1828⟩,Z2876,(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4015 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,(R Z5785 u100 100),Z1169,Z1169⟩,⟨Z1941,Z6798,Z1941,Z1941⟩,(R u113 Z2934 113)⟩,⟨⟨Z267,Z4510,Z267,Z267⟩,⟨Z1335,Z6114,Z1335,Z1335⟩,⟨(R u109 Z2322 109),Z7493,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3260⟩,⟨⟨(R u76 Z594 76),(R (R Z4814 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1477 29),Z6378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2553 113),Z7675,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩,⟨⟨(R Z986 u84 84),Z5235,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1639,Z6520,Z1639,Z1639⟩,Z2815,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4047 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,Z5980,Z1200,Z1200⟩,⟨(R u103 Z2010 103),Z6833,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z299 u72 72),(R (R Z4654 u106 106) u112 112),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1364,Z6154,Z1364,Z1364⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),Z7541,(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4834 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z6416,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2602 113),Z7742,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨(R u20 Z1004 20),Z5439,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6564,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2842,Z3847⟩⟩,⟨⟨⟨Z87,Z4314,Z87,Z87⟩,⟨Z1242,Z6016,Z1242,Z1242⟩,⟨(R (R Z2053 u8 8) u39 39),Z6948,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4757 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z6210,Z1395,Z1395⟩,⟨(R u49 Z2493 49),Z7577,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3359⟩,⟨⟨Z776,(R (R Z4858 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1531 93),Z6452,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2677 u84 84) u100 100),Z7848,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3677⟩,⟨⟨Z1101,(R Z5593 u112 112),Z1101,Z1101⟩,⟨(R (R Z1762 u100 100) u106 106),Z6616,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2860,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z6062,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,Z7207,Z2215,Z2215⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4778 u8 8) u72 72) u107 107),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u20 Z1424 20),Z6274,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u113 Z2517 113),Z7634,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨Z908,(R (R (R Z4893 u8 8) u72 72) u107 107),Z908,Z908⟩,⟨(R u93 Z1581 93),Z6484,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2764,Z3739⟩,⟨⟨Z1135,Z5662,Z1135,Z1135⟩,⟨Z1837,Z6676,Z1837,Z1837⟩,Z2880,(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4026 u8 8) u72 72) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1173,Z5930,Z1173,Z1173⟩,⟨Z1948,Z6807,Z1948,Z1948⟩,(R u62 Z2963 62)⟩,⟨⟨Z281,Z4538,Z281,Z281⟩,⟨Z1348,Z6124,Z1348,Z1348⟩,⟨(R u109 Z2326 109),Z7504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u62 Z3266 62)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1486 93),Z6386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2557 113),Z7680,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3582⟩,⟨⟨(R u20 Z992 20),(R Z5262 u107 107),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1647,Z6534,Z1647,Z1647⟩,Z2820,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z5988,Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z6842,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4692 u107 107),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1374,Z6180,Z1374,Z1374⟩,⟨(R u45 Z2394 45),Z7545,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩,⟨⟨(R Z718 u80 80),(R (R Z4840 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z6428,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2612 113),Z7770,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩,⟨⟨(R u20 Z1008 20),(R Z5474 u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1712,Z6580,Z1712,Z1712⟩,Z2846,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1251 u72 72),Z6026,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z7029,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4762 u8 8) u72 72) u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z6218,Z1403,Z1403⟩,⟨(R u49 Z2505 49),Z7583,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3384⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,(R u113 Z2720 113),Z3696⟩,⟨⟨Z1114,Z5607,Z1114,Z1114⟩,⟨Z1789,Z6626,Z1789,Z1789⟩,Z2868,Z3884⟩⟩,⟨⟨⟨Z139,(R Z4402 u112 112),Z139,Z139⟩,⟨Z1310,Z6070,Z1310,Z1310⟩,⟨(R u45 Z2305 45),Z7232,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z525,(R (R Z4799 u8 8) u72 72),Z525,Z525⟩,⟨(R u124 Z1443 124),Z6292,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2522,Z7640,Z2522,Z2522⟩,Z3503⟩,⟨⟨(R Z930 u84 84),Z5058,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),Z6492,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2781 u126 126),Z3762⟩,⟨⟨Z1142,(R Z5697 u107 107),Z1142,Z1142⟩,⟨(R Z1894 u39 39),Z6684,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2884,(R (R Z3999 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4006 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1152,(R Z5746 u112 112),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6712,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2889⟩,⟨⟨(R u65 Z221 65),Z4427,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,Z6084,Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z7320,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u76 Z541 76),(R (R Z4804 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u124 Z1452 124),Z6357,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2528 49),Z7652,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3530⟩,⟨⟨(R u20 Z941 20),Z5118,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1606,Z6502,Z1606,Z1606⟩,(R Z2786 u126 126),Z3771⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4031 u8 8) u72 72) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨Z1972,Z6819,Z1972,Z1972⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z292,(R Z4554 u100 100),Z292,Z292⟩,⟨Z1356,Z6134,Z1356,Z1356⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7514,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3274⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4826 u8 8) u72 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1491 93),Z6400,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2577 49),Z7707,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩,⟨⟨(R u20 Z997 20),(R Z5294 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1656 u80 80),Z6548,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2828,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1214 20),Z5998,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2028 103),Z6862,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u103 Z341 103),Z4718,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1383,Z6190,Z1383,Z1383⟩,⟨(R u109 Z2424 109),Z7560,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3328⟩,⟨⟨Z724,(R (R Z4848 u8 8) u72 72),Z724,Z724⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6438,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2617 113),Z7807,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨(R u93 Z1070 93),(R (R Z5544 u100 100) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1734,Z6592,Z1734,Z1734⟩,Z2852,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4350 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1260 29),Z6048,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u44 44),Z7107,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3100 124)⟩,⟨⟨Z466,(R (R Z4770 u8 8) u72 72),Z466,Z466⟩,⟨Z1410,Z6238,Z1410,Z1410⟩,⟨(R u113 Z2510 113),Z7618,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4875 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z6473,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u62 Z2748 62),Z3718⟩,⟨⟨Z1121,Z5621,Z1121,Z1121⟩,⟨Z1822,Z6660,Z1822,Z1822⟩,Z2873,(R (R Z3979 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4011 u8 8) u72 72) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1160,(R (R Z5770 u100 100) u106 106),Z1160,Z1160⟩,⟨Z1936,Z6742,Z1936,Z1936⟩,(R u49 Z2895 49)⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1329,Z6098,Z1329,Z1329⟩,⟨(R u109 Z2319 109),Z7390,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3246⟩,⟨⟨Z555,(R (R Z4809 u8 8) u72 72),Z555,Z555⟩,⟨(R u29 Z1470 29),Z6366,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2550 113),Z7666,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨(R Z983 u84 84),(R Z5217 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1626 16),Z6514,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2805,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,Z5974,Z1195,Z1195⟩,⟨Z1976,Z6825,Z1976,Z1976⟩,Z3018⟩,⟨⟨(R Z296 u72 72),(R Z4603 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,Z6148,Z1360,Z1360⟩,⟨(R u45 Z2338 45),Z7523,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z6408,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2587 49),Z7726,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨(R u20 Z1001 20),Z5434,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2835,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,Z6010,Z1229,Z1229⟩,⟨Z2042,Z6872,Z2042,Z2042⟩,(R u124 Z3087 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z4754 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1388,Z6200,Z1388,Z1388⟩,⟨(R Z2456 u44 44),Z7573,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3339⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4853 u8 8) u72 72) u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),Z6446,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2649 u60 60),Z7844,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3668⟩,⟨⟨(R u93 Z1083 93),Z5555,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6608,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z2856,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z6056,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z7165,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1414,Z6252,Z1414,Z1414⟩,⟨(R u113 Z2514 113),Z7629,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩,⟨⟨Z883,(R (R (R Z4888 u8 8) u72 72) u106 106),Z883,Z883⟩,⟨(R u29 Z1568 29),Z6480,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u62 Z2754 62),Z3735⟩,⟨⟨Z1132,(R Z5646 u112 112),Z1132,Z1132⟩,⟨Z1830,Z6670,Z1830,Z1830⟩,Z2877,(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4016 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1170,(R Z5801 u106 106),Z1170,Z1170⟩,⟨Z1943,Z6802,Z1943,Z1943⟩,Z2942⟩,⟨⟨(R Z269 u8 8),(R Z4516 u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z7495,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3261⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4815 u8 8) u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6380,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2554 113),Z7676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨Z988,Z5236,Z988,Z988⟩,⟨Z1641,Z6524,Z1641,Z1641⟩,(R u103 Z2816 103),Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4048 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z5982,Z1201,Z1201⟩,⟨(R u103 Z2011 103),Z6834,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 Z3026 124)⟩,⟨⟨Z300,(R Z4658 u106 106),Z300,Z300⟩,⟨Z1368,Z6156,Z1368,Z1368⟩,⟨(R u45 Z2383 45),Z7542,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3314 u112 112) u126 126)⟩,⟨⟨Z671,(R (R Z4837 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1499 93),Z6418,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2603 113),Z7743,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R u20 Z1005 20),Z5443,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2843,Z3848⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R (R Z1248 u72 72) u84 84),Z6020,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6958,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u124 Z3091 124)⟩,⟨⟨Z429,(R (R (R Z4758 u8 8) u72 72) u100 100),Z429,Z429⟩,⟨Z1396,Z6212,Z1396,Z1396⟩,⟨(R u49 Z2495 49),Z7578,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4859 u8 8) u72 72) u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1532 93),Z6454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2681,Z3689⟩,⟨⟨Z1107,Z5594,Z1107,Z1107⟩,⟨Z1765,Z6618,Z1765,Z1765⟩,Z2864,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z6064,Z1304,Z1304⟩,⟨(R u45 Z2299 45),Z7214,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4779 u8 8) u72 72) u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1436 u12 12) u60 60),Z6276,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u113 Z2518 113),Z7637,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3464⟩,⟨⟨Z926,(R (R (R Z4894 u8 8) u72 72) u112 112),Z926,Z926⟩,⟨(R u93 Z1582 93),Z6486,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2772,Z3756⟩,⟨⟨Z1137,(R (R Z5666 u100 100) u107 107),Z1137,Z1137⟩,⟨(R Z1842 u44 44),Z6678,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2881,(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4027 u8 8) u72 72) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1175,Z5954,Z1175,Z1175⟩,⟨Z1950,Z6812,Z1950,Z1950⟩,(R u62 Z2965 62)⟩,⟨⟨Z282,Z4550,Z282,Z282⟩,⟨Z1350,Z6126,Z1350,Z1350⟩,⟨(R u109 Z2328 109),Z7506,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 Z3267 62)⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4820 u8 8) u72 72) u107 107),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),Z6388,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2558 113),Z7681,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩,⟨⟨(R u20 Z993 20),(R Z5273 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1650,Z6536,Z1650,Z1650⟩,(R u103 Z2821 103),Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1206 20),Z5990,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2024 103),Z6848,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4693 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1375,Z6182,Z1375,Z1375⟩,⟨(R u45 Z2395 45),Z7553,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4842 u8 8) u72 72) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z6430,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2613 113),Z7771,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩,⟨⟨(R u20 Z1009 20),(R Z5475 u107 107),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1723,Z6582,Z1723,Z1723⟩,Z2847,Z3856⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6028,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z7084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4763 u8 8) u72 72) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6222,Z1406,Z1406⟩,⟨(R u113 Z2506 113),Z7587,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z6462,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2731,Z3707⟩,⟨⟨Z1116,(R Z5608 u100 100),Z1116,Z1116⟩,⟨(R Z1791 u39 39),Z6628,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2869,Z3885⟩⟩,⟨⟨⟨Z141,Z4418,Z141,Z141⟩,⟨Z1311,Z6072,Z1311,Z1311⟩,⟨(R u45 Z2306 45),Z7285,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨Z531,(R (R Z4800 u8 8) u72 72),Z531,Z531⟩,⟨(R u76 Z1445 76),Z6350,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2523 49),Z7641,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R Z931 u84 84),Z5069,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1592 93),Z6494,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2782 u126 126),Z3763⟩,⟨⟨Z1143,(R Z5713 u100 100),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6688,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2885,(R (R Z4000 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4007 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,Z5749,Z1154,Z1154⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,Z2890⟩,⟨⟨(R u65 Z226 65),(R Z4450 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,Z6086,Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z7331,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6358,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u49 Z2530 49),Z7654,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨Z962,(R Z5148 u100 100),Z962,Z962⟩,⟨(R u16 Z1623 16),Z6504,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2787,Z3773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4032 u8 8) u72 72) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,Z5964,Z1184,Z1184⟩,⟨Z1973,Z6820,Z1973,Z1973⟩,Z2999⟩,⟨⟨Z293,(R Z4556 u100 100),Z293,Z293⟩,⟨Z1357,Z6136,Z1357,Z1357⟩,⟨(R u45 Z2333 45),Z7516,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u62 Z3278 62)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4827 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z6402,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2578 49),Z7718,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3596⟩,⟨⟨(R u20 Z998 20),(R Z5297 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1657 u80 80),Z6550,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u103 Z2830 103),Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1216,Z6000,Z1216,Z1216⟩,⟨(R u103 Z2029 103),Z6869,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R u103 Z342 103),Z4720,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1384,Z6192,Z1384,Z1384⟩,⟨(R u16 Z2444 16),Z7565,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3333⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1508 29),Z6440,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2626,Z7810,Z2626,Z2626⟩,Z3651⟩,⟨⟨(R u93 Z1076 93),(R (R Z5546 u100 100) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z6596,Z1735,Z1735⟩,Z2853,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1261 29),Z6050,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u44 44),Z7112,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z476,(R (R Z4771 u8 8) u72 72),Z476,Z476⟩,⟨Z1411,Z6242,Z1411,Z1411⟩,⟨(R u113 Z2511 113),Z7622,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4883 u8 8) u72 72) u106 106) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z6474,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u62 Z2749 62),Z3719⟩,⟨⟨Z1122,(R (R Z5633 u106 106) u112 112),Z1122,Z1122⟩,⟨Z1824,Z6664,Z1824,Z1824⟩,Z2874,(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z5775 u100 100) u107 107),Z1161,Z1161⟩,⟨Z1937,Z6794,Z1937,Z1937⟩,(R Z2916 u61 61)⟩,⟨⟨Z255,(R Z4486 u106 106),Z255,Z255⟩,⟨Z1330,Z6100,Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z7489,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3258⟩,⟨⟨(R Z564 u107 107),(R (R Z4812 u8 8) u72 72),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1473 29),Z6368,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2551 113),Z7673,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩,⟨⟨(R Z984 u84 84),Z5223,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1628,Z6516,Z1628,Z1628⟩,Z2809,Z3795⟩⟩,⟨⟨⟨Z35,(R (R Z4045 u8 8) u72 72),Z35,Z35⟩,⟨Z1196,Z5976,Z1196,Z1196⟩,⟨(R u103 Z2004 103),Z6829,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3019⟩,⟨⟨(R Z297 u72 72),Z4608,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1362,Z6150,Z1362,Z1362⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7531,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4832 u8 8) u72 72) u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z6410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2589 49),Z7729,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3619⟩,⟨⟨(R u20 Z1002 20),(R Z5436 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2840,Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4238,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1231,Z6012,Z1231,Z1231⟩,⟨Z2044,Z6873,Z2044,Z2044⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z4755 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1391,Z6202,Z1391,Z1391⟩,⟨(R u49 Z2490 49),Z7575,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4854 u8 8) u72 72) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),Z6448,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2659 124),Z7846,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3672⟩,⟨⟨Z1091,Z5589,Z1091,Z1091⟩,⟨(R (R Z1760 u100 100) u106 106),Z6610,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z2858,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4370,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z6058,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),Z7169,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u62 Z3175 62)⟩,⟨⟨(R u76 Z488 76),(R (R Z4775 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u20 Z1415 20),Z6270,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u113 Z2515 113),Z7632,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z4889 u8 8) u72 72) u107 107) u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1569 29),Z6481,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2757,Z3737⟩,⟨⟨Z1133,Z5654,Z1133,Z1133⟩,⟨Z1831,Z6672,Z1831,Z1831⟩,Z2878,(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1171,(R Z5865 u112 112),Z1171,Z1171⟩,⟨Z1946,Z6805,Z1946,Z1946⟩,Z2946⟩,⟨⟨(R Z270 u8 8),(R Z4527 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z6120,Z1344,Z1344⟩,⟨(R u109 Z2324 109),Z7500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩,⟨⟨(R u76 Z599 76),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),Z6382,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2555 113),Z7677,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3577⟩,⟨⟨(R u20 Z990 20),Z5249,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1643,Z6528,Z1643,Z1643⟩,Z2817,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1202 20),Z5984,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2012 103),Z6838,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u124 Z3029 124)⟩,⟨⟨Z314,(R Z4679 u107 107),Z314,Z314⟩,⟨Z1369,Z6168,Z1369,Z1369⟩,⟨(R u45 Z2385 45),Z7543,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3318⟩,⟨⟨(R u16 Z682 16),(R (R Z4838 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z6420,Z1500,Z1500⟩,⟨(R u113 Z2604 113),Z7747,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩,⟨⟨(R u20 Z1006 20),(R Z5464 u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2844,Z3850⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1249 u84 84),Z6022,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2056 u8 8),Z6974,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4759 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z6214,Z1400,Z1400⟩,⟨(R u49 Z2496 49),Z7580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3375⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z4863 u8 8) u72 72) u100 100) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1534 93),Z6456,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2682 49),Z3690⟩,⟨⟨Z1108,Z5597,Z1108,Z1108⟩,⟨(R Z1787 u39 39),Z6620,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2866,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z6066,Z1307,Z1307⟩,⟨(R u45 Z2301 45),Z7215,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z502,(R (R Z4780 u8 8) u72 72),Z502,Z502⟩,⟨Z1440,Z6280,Z1440,Z1440⟩,⟨(R u113 Z2519 113),Z7638,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3465⟩,⟨⟨Z927,(R (R (R Z4897 u8 8) u72 72) u112 112),Z927,Z927⟩,⟨(R u93 Z1583 93),Z6488,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2773,Z3758⟩,⟨⟨Z1138,(R (R Z5667 u100 100) u112 112),Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z6680,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2882,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4028 u8 8) u72 72) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,Z5956,Z1178,Z1178⟩,⟨Z1962,Z6813,Z1962,Z1962⟩,(R Z2970 u60 60)⟩,⟨⟨Z283,Z4551,Z283,Z283⟩,⟨Z1353,Z6128,Z1353,Z1353⟩,⟨Z2329,Z7509,Z2329,Z2329⟩,(R u62 Z3268 62)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4821 u8 8) u72 72) u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1488 93),Z6392,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2574,Z7684,Z2574,Z2574⟩,Z3591⟩,⟨⟨(R u20 Z994 20),(R Z5279 u107 107),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1653 u80 80),Z6538,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2822,Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1208 20),Z5992,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2025 103),Z6850,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z3051 u107 107)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4694 u112 112),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1380,Z6184,Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z7556,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3325⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4843 u8 8) u72 72) u107 107),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6432,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2614 113),Z7775,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩,⟨⟨(R u20 Z1010 20),(R Z5476 u112 112),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1729,Z6584,Z1729,Z1729⟩,Z2849,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4333,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6032,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 Z2096 45),Z7087,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3096 124)⟩,⟨⟨Z455,(R (R Z4764 u8 8) u72 72),Z455,Z455⟩,⟨Z1407,Z6224,Z1407,Z1407⟩,⟨(R u113 Z2507 113),Z7596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4870 u8 8) u72 72) u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z6464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,Z3708⟩,⟨⟨Z1117,(R (R Z5611 u100 100) u107 107),Z1117,Z1117⟩,⟨(R (R Z1815 u100 100) u107 107),Z6654,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2870,Z3886⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4420,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1316,Z6078,Z1316,Z1316⟩,⟨(R (R u45 Z2312 45) u61 61),Z7286,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3216⟩,⟨⟨(R Z533 u12 12),(R (R Z4801 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u124 Z1446 124),Z6352,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2524 49),Z7642,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3512⟩,⟨⟨(R Z932 u84 84),Z5091,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1593 93),Z6496,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2783,Z3765⟩,⟨⟨Z1145,(R Z5718 u106 106),Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z6700,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2886,(R (R Z4002 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4008 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z5757 u100 100),Z1155,Z1155⟩,⟨Z1925,Z6736,Z1925,Z1925⟩,Z2892⟩,⟨⟨(R u65 Z232 65),Z4454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z6088,Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z7332,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u61 61)⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4807 u8 8) u72 72) u107 107),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6360,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u49 Z2532 49),Z7661,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3533⟩,⟨⟨Z979,Z5211,Z979,Z979⟩,⟨Z1624,Z6510,Z1624,Z1624⟩,Z2796,Z3774⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4034 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1190,Z5966,Z1190,Z1190⟩,⟨Z1974,Z6823,Z1974,Z1974⟩,Z3011⟩,⟨⟨(R Z294 u72 72),(R Z4576 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1358,Z6140,Z1358,Z1358⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7517,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u62 Z3279 62)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4828 u8 8) u72 72) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6404,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2579 49),Z7722,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨(R u20 Z999 20),(R Z5299 u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1658 u80 80),Z6552,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2831,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4200,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1219 20),Z6006,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2030,Z6870,Z2030,Z2030⟩,(R u124 Z3085 124)⟩,⟨⟨Z343,(R (R Z4751 u8 8) u72 72),Z343,Z343⟩,⟨Z1385,Z6194,Z1385,Z1385⟩,⟨(R u16 Z2445 16),Z7567,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3335⟩,⟨⟨Z750,(R (R Z4850 u8 8) u72 72),Z750,Z750⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6442,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2628,Z7811,Z2628,Z2628⟩,Z3652⟩,⟨⟨(R u93 Z1077 93),(R Z5547 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z6600,Z1736,Z1736⟩,Z2854,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1267 29),Z6052,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2159 u44 44),Z7117,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z478,(R (R Z4772 u8 8) u72 72),Z478,Z478⟩,⟨Z1412,Z6246,Z1412,Z1412⟩,⟨(R u113 Z2512 113),Z7625,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z4884 u8 8) u72 72) u106 106) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z6476,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2750,Z3722⟩,⟨⟨Z1124,(R Z5637 u106 106),Z1124,Z1124⟩,⟨Z1825,Z6666,Z1825,Z1825⟩,Z2875,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z5779 u100 100) u112 112),Z1167,Z1167⟩,⟨Z1940,Z6795,Z1940,Z1940⟩,(R u113 Z2933 113)⟩,⟨⟨Z264,(R Z4494 u112 112),Z264,Z264⟩,⟨Z1332,Z6108,Z1332,Z1332⟩,⟨(R u109 Z2321 109),Z7490,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3259⟩,⟨⟨(R u76 Z593 76),(R (R Z4813 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1474 29),Z6372,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2552 113),Z7674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3566⟩,⟨⟨(R Z985 u84 84),(R Z5230 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1637,Z6518,Z1637,Z1637⟩,(R Z2810 u39 39),Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4046 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,Z5978,Z1198,Z1198⟩,⟨(R u103 Z2009 103),Z6830,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3021 u60 60)⟩,⟨⟨Z298,Z4618,Z298,Z298⟩,⟨Z1363,Z6152,Z1363,Z1363⟩,⟨(R u109 Z2364 109),Z7540,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3299⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4833 u8 8) u72 72) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z6412,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2591 49),Z7733,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨(R u20 Z1003 20),(R Z5438 u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2841,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1236,Z6014,Z1236,Z1236⟩,⟨Z2047,Z6876,Z2047,Z2047⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z4756 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1394,Z6204,Z1394,Z1394⟩,⟨(R u49 Z2492 49),Z7576,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3352⟩,⟨⟨(R Z774 u80 80),(R (R Z4855 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),Z6450,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2665 124),Z7847,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3675⟩,⟨⟨Z1095,(R Z5592 u107 107),Z1095,Z1095⟩,⟨(R Z1761 u100 100),Z6612,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2859,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z6060,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z7203,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 Z3176 62)⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u20 Z1418 20),Z6272,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u113 Z2516 113),Z7633,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨(R u20 Z896 20),(R (R (R Z4890 u8 8) u72 72) u107 107),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1580 93),Z6482,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2763,Z3738⟩,⟨⟨Z1134,(R Z5658 u112 112),Z1134,Z1134⟩,⟨Z1834,Z6674,Z1834,Z1834⟩,Z2879,(R (R Z3991 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,Z5922,Z1172,Z1172⟩,⟨Z1947,Z6806,Z1947,Z1947⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z273 u8 8),(R Z4534 u112 112),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1347,Z6122,Z1347,Z1347⟩,⟨(R u109 Z2325 109),Z7501,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3264⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4817 u8 8) u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1485 93),Z6384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2556 113),Z7678,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩,⟨⟨(R u20 Z991 20),(R Z5253 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1645,Z6532,Z1645,Z1645⟩,(R u103 Z2819 103),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z5986,Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6840,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3030 124)⟩,⟨⟨Z317,(R Z4680 u107 107),Z317,Z317⟩,⟨Z1370,Z6178,Z1370,Z1370⟩,⟨(R u45 Z2386 45),Z7544,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3319⟩,⟨⟨Z696,(R (R (R Z4839 u8 8) u72 72) u100 100),Z696,Z696⟩,⟨(R u29 Z1501 29),Z6426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2605 113),Z7761,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨(R u20 Z1007 20),(R Z5472 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6578,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2845,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4320,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6024,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2059 103),Z6977,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z6216,Z1402,Z1402⟩,⟨(R u49 Z2498 49),Z7582,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4864 u8 8) u72 72) u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1552 u126 126),Z6458,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2708 113),Z3691⟩,⟨⟨Z1111,(R Z5603 u112 112),Z1111,Z1111⟩,⟨(R Z1788 u39 39),Z6624,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2867,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4394 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,Z6068,Z1309,Z1309⟩,⟨(R u45 Z2303 45),Z7227,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z512,(R (R Z4783 u8 8) u72 72),Z512,Z512⟩,⟨(R u76 Z1442 76),Z6286,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2521 113),Z7639,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3496⟩,⟨⟨Z928,(R (R Z4900 u8 8) u72 72),Z928,Z928⟩,⟨(R u93 Z1590 93),Z6490,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2776,Z3759⟩,⟨⟨Z1140,(R Z5668 u100 100),Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6682,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2883,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4029 u8 8) u72 72) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨Z1963,Z6817,Z1963,Z1963⟩,(R u124 Z2976 124)⟩,⟨⟨Z290,Z4552,Z290,Z290⟩,⟨Z1354,Z6130,Z1354,Z1354⟩,⟨(R u45 Z2330 45),Z7510,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3272⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4822 u8 8) u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1489 93),Z6394,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2575,Z7691,Z2575,Z2575⟩,Z3593⟩,⟨⟨(R u20 Z995 20),Z5284,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1654,Z6540,Z1654,Z1654⟩,(R u103 Z2823 103),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,Z5994,Z1210,Z1210⟩,⟨(R u103 Z2026 103),Z6857,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z326 u39 39),(R Z4696 u112 112),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1381,Z6186,Z1381,Z1381⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7558,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4844 u8 8) u72 72) u112 112),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z6434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2615 113),Z7789,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩,⟨⟨Z1042,Z5477,Z1042,Z1042⟩,⟨Z1730,Z6586,Z1730,Z1730⟩,Z2850,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z6034,Z1254,Z1254⟩,⟨(R (R Z2133 u106 106) u107 107),Z7089,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z459,(R (R Z4767 u8 8) u72 72),Z459,Z459⟩,⟨Z1408,Z6226,Z1408,Z1408⟩,⟨(R u113 Z2508 113),Z7606,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3403⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4871 u8 8) u72 72) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z6470,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u62 Z2742 62),Z3710⟩,⟨⟨Z1118,(R (R Z5612 u100 100) u112 112),Z1118,Z1118⟩,⟨Z1819,Z6656,Z1819,Z1819⟩,Z2871,Z3958⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4422,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1317,Z6080,Z1317,Z1317⟩,⟨(R u109 Z2313 109),Z7308,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3228⟩,⟨⟨(R Z536 u12 12),(R (R Z4802 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z6354,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2525 49),Z7644,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3527⟩,⟨⟨(R Z933 u84 84),Z5093,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),Z6498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2784 u126 126),Z3767⟩,⟨⟨Z1146,(R Z5742 u107 107),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6704,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2887,(R (R Z4003 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25069 ok25069)
