import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s28512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 963880284506996808) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7527055302971760164908) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 7231916388498450808846) (lf 16712016101) (lf 16712016101))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 106114751783081) (lf 116558702215196) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395977) (lf 9372081019704308629600) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 12080234548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (lf 8121147509)) (node (node (lf 1368227) (lf 810743594935025710) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 918826693429919772) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 90169080578056) (lf 876611) (lf 876611)) (lf 8120967233))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 1144026468625399884) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127557309112456) (lf 7379508373079091216430) (lf 127557309112456) (lf 127557309112456)) (node (lf 68726792233005) (lf 96766955749396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 10940039198) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 117658348077086) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 747682759690207244) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 129754184122416) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 1044931880975925296) (lf 8389402717) (lf 8389402717)) (lf 991337)) (node (node (lf 6641602578041397330052) (lf 98961281540148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 7379508364282998194206) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 135249057988616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 9371846808334429126708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 91269531746326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 13087719478) (lf 43432789794823) (lf 43432789794823)) (node (lf 93091568025198314593337364) (lf 16644374648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 882790748645785614) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 9076843020541638803512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 105564391891008) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 138551887888456) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 1071964473856475204) (lf 16980353181) (lf 16980353181)) (lf 2072827)) (node (node (lf 127005875364007) (lf 1135007169977540662) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575609) (lf 900818892795478068) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 8559964867118130970636) (lf 16443613413) (lf 16443613413)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 1144050655733727352) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 9150593972437638709312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 9002803831672416895012) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 14362632278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 98967723868206) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967255) (lf 1044920335634071572) (lf 8120967255) (lf 8120967255)) (node (lf 136905775440055) (lf 135255500439656) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140077751713934) (lf 139651064332414) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 123159530176596) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 16846340214) (lf 14967038111) (lf 14967038111)) (lf 140204310388927)) (node (node (lf 97318121808009) (lf 1116998268757762112) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 109962437705800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 7527082324569524437036) (lf 7047094345) (lf 7047094345)) (node (lf 16712016041) (lf 8560117990604973473806) (lf 16712016041) (lf 16712016041))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 138548935098396) (lf 11879686313) (lf 11879686313)) (node (lf 15101206729) (lf 1130485978969063432) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 135251071254566) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777031044682629126) (lf 1008895937198424092) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 936839992360697894) (lf 1827019) (lf 1827019)) (lf 8121147497)) (node (node (lf 29140078338053) (lf 900815593925050414) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 7527055294175667142684) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 7674638242969750470664) (lf 1990885) (lf 1990885)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 136352529055822) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 9002839851673342902292) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293049477) (lf 1376323) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 139648580960286) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 10403020812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028053) (lf 7674728341350577111096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1515671) (lf 900827138461597726) (lf 1515671) (lf 1515671)) (node (lf 16711622839) (lf 116561118134336) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 12348489755) (lf 6241820701) (lf 6241820701)) (lf 136905775554793)) (node (node (lf 8412526040113556504708) (lf 1116991671687995444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9150449838557864919070) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 78074720927756) (lf 7047258181) (lf 7047258181)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1144031961552699459) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 900819986267308086) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324271) (lf 96767089967126) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 13422362659) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1044920335231418382) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69827109511223) (lf 129755526299716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020038606860) (lf 116561320149076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 13959913552) (lf 8523620447) (lf 8523620447)) (lf 2072701)) (node (node (lf 8486322021408760414342) (lf 918839882200670272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118384) (lf 1135006073419169844) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 9002749775282748817420) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 1144052852273938499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 9372062987713613070400) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040927409) (lf 9076626836764408348708) (lf 16040927409) (lf 16040927409))) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 112161863598126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868937) (lf 10403102742) (lf 8120868937) (lf 8120868937)) (node (lf 135805995245751) (lf 135256305746036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843359) (lf 900814494413422636) (lf 1843359) (lf 1843359)) (node (lf 4362575917) (lf 123159664394326) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1130538761970434152) (lf 794719) (lf 794719)) (lf 1148555360443547838)) (node (node (lf 128104447385737) (lf 1135014321366990912) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 1135017068535447624) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1144024269602144328) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 7822239236948668891180) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 107763951239216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 1144021518205829148) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 109963377180726) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (lf 66528440295481)) (node (node (lf 10773348927598900822020) (lf 954858784151855150) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1008922875703066708) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 900815588220796974) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 127553281785876) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 13087637548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 12215189558) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1044920335097200652) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 127555697705016) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416360585) (lf 963859941058854942) (lf 12416360585) (lf 12416360585)) (node (lf 12416622761) (lf 138551351017536) (lf 12416622761) (lf 12416622761)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (lf 136905708437736)) (node (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292319) (lf 864785697729937452) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605)) (lf 3162391))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 9298167919530025418806) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 114359276273686) (lf 17114718443) (lf 17114718443))) (node (node (lf 95668115988618) (lf 13691543628) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759972) (lf 112161729380396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 738675560972320788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 9002947964452679057476) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8117414155484147122316) (lf 123158389915744) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 16846225512) (lf 6376054815) (lf 6376054815)) (lf 1139548161054703836)) (node (node (lf 92919941079177) (lf 954868679756505152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1116992774421282870) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 96766418878476) (lf 7986815079) (lf 7986815079)) (lf 3178789))) (node (node (node (lf 1188989884648439812) (lf 3162479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 35737416622125) (lf 94568469331996) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920481182758551566) (lf 9371864833728054919240) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906513073) (lf 129753378816036) (lf 15906513073) (lf 15906513073))) (node (node (lf 14295408787) (lf 16644595832) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248285167688) (lf 747687708499165220) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 135805189939383)) (node (node (lf 15101075613) (lf 107213927071788) (lf 15101075613) (lf 15101075613)) (node (lf 4094074909) (lf 136354475212896) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 76974940848136) (lf 15101305041) (lf 15101305041)) (lf 8523849825)) (node (node (lf 6789194545579406164104) (lf 918844280247222307) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 1117010366607327318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757368004680) (lf 6124994650483552600078) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1117004865827602499) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557309112516) (lf 9150503889449974857772) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943819) (lf 8781713106670514438158) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3244417) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 109961766567966) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187076642734132) (lf 8781532981377116962864) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 783713201077731358) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058732695604) (lf 117659958689846) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956932425629850) (lf 1130504673351368752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121131065)) (node (node (lf 99517145063557) (lf 864790095440904244) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 900812295054622750) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 127552476479496) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1135023662652096579) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 6789140491931134230550) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 1376334) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 1071933685383413772) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 135252279214136) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 253979) (lf 1116979577060089886) (lf 253979) (lf 253979)) (node (lf 136902151184553) (lf 116561655005256) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980353237) (lf 13154345028) (lf 16980353237) (lf 16980353237)) (lf 136905708339384)) (node (node (lf 127005338443943) (lf 1008906383028650038) (lf 127005338443943) (lf 127005338443943)) (node (lf 9371810785588483047582) (lf 954857690277511212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 8781316788803793485836) (lf 15906709733) (lf 15906709733)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 1144037463741677664) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 9150485886046581620800) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 91270471270436) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422740499) (lf 639043) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 828747553519894548) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672231) (lf 135253889826896) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551960982613777399830) (lf 138549740404803) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 16643981390) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 16846274670) (lf 15101321431) (lf 15101321431)) (lf 9335178535360133824700)) (node (node (lf 101716168335497) (lf 963877535526600768) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412161093) (lf 1116998271979421760) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 101164465455116) (lf 7986798631) (lf 7986798631)) (lf 3309861))) (node (node (node (lf 145140366778372) (lf 3277173) (lf 145140366778372) (lf 145140366778372)) (node (lf 167130062790700) (lf 105563585773596) (lf 167130062790700) (lf 167130062790700)) (node (lf 1712209) (lf 9298276015816687157320) (lf 1712209) (lf 1712209)) (node (lf 130857723101360) (lf 7231916401692590342182) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12147925125) (lf 17046986878) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322663) (lf 100067638165556) (lf 135802505322663) (lf 135802505322663)) (node (lf 778315) (lf 11006861348) (lf 778315) (lf 778315)) (lf 9150697582724241866934)) (node (node (lf 319523) (lf 1116987273641484332) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 139654620758136) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 7231790284410349322248) (lf 827459) (lf 827459)) (lf 8523620417)) (node (node (lf 8560118009301034123400) (lf 954873077803057219) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172895966150788) (lf 1144037461929738336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 90169483231246) (lf 15638257865) (lf 15638257865)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 1117002669690388552) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 6715425585324827770924) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 8707655914397899292686) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702697) (lf 117658213859356) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556937) (lf 9372081032898448162936) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 878297595318222876) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 116560312827956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (lf 66528440393833)) (node (node (lf 1400995) (lf 819750794189783086) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 1144006674798854172) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1729451534465302592))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 116553870327875) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249731208) (lf 7527082325669036064814) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788191944845590572) (lf 9002803822876323872788) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887797121270128132100) (lf 10603749406) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 792710508485935116) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 135251742343216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237141) (lf 864777994370547742) (lf 1237141) (lf 1237141)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 1130531061630828592) (lf 6510321693) (lf 6510321693)) (lf 8121032761)) (node (node (lf 8412526040113757855906) (lf 954862082686738484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 9150395795362336374814) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1117010363385823299) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 8781397859094644441110) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863667727) (lf 12886237248) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 16912810108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151127) (lf 10403037198) (lf 5839151127) (lf 5839151127)) (node (lf 9298276040562678857908) (lf 9076897063737167347768) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 107215269986368) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 139651399532616) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 1130537660042870852) (lf 1826911) (lf 1826911)) (lf 2089211)) (node (node (lf 6715398561535624495238) (lf 1144014369366499382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575601) (lf 954862088324022324) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 6493992581253686394892) (lf 15906676933) (lf 15906676933)) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1144050653250650179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 9298167925027583557696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960209) (lf 101166076067876) (lf 16040960209) (lf 16040960209))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885321) (lf 1098963531162615828) (lf 8120885321) (lf 8120885321)) (node (lf 136905775308983) (lf 130857722298476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302685) (lf 783720904101576748) (lf 1302685) (lf 1302685)) (node (lf 9224227824150015983770) (lf 136353669906516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1071984265065775208) (lf 17114587295) (lf 17114587295)) (lf 140204310257855)) (node (node (lf 128104984289445) (lf 1116999922857476160) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 954873083440300104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 8560172032700990390284) (lf 16040911015) (lf 16040911015)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 1135017070347386952) (lf 15771984011) (lf 15771984011)) (node (lf 5436416009) (lf 7822230229749414133804) (lf 5436416009) (lf 5436416009)) (node (lf 15638012073) (lf 9076626824669780443150) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 139648446742556) (lf 12953460909) (lf 12953460909)) (node (lf 123159329734856) (lf 738675560167014408) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 101166881374256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 1116999920441557020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1130517866820010022) (lf 2056415) (lf 2056415)) (lf 991351)) (node (node (lf 10773132750418740527108) (lf 900815587818102830) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091053) (lf 6715425576528734748700) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 138546787237955) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 7379562416274619760686) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 107762072190996) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 1597608) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 11544100908) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 16845471756) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 8560172056890246201400) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416376969) (lf 89620801503262) (lf 12416376969) (lf 12416376969)) (node (lf 106115288703145) (lf 117660629778496) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 12349300792) (lf 8389369933) (lf 8389369933)) (lf 136905775554745)) (node (node (lf 1368103) (lf 1135006073083625524) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 9150593953745941037086) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 8559928838321111941132) (lf 7047258149) (lf 7047258149)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3293529) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 1144031966183538774) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 8781442895090918227990) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 783713206178758790) (lf 13423108168) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 100067101294636) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1071941932995690510) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 130855037943876) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663780156267462668) (lf 117659019165763) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079)) (lf 8389566573)) (node (node (lf 8486322024707295297670) (lf 105564055650368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 1144013272673927220) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715618958) (lf 1144052856904466556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806735) (lf 9372081002112122585152) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040730801) (lf 107763145932836) (lf 16040730801) (lf 16040730801))) (node (node (lf 10182981046450943836164) (lf 16643981347) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 11677581358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967241) (lf 16845553686) (lf 8120967241) (lf 8120967241)) (node (lf 140204310323415) (lf 9076897090125446414440) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15101075615) (lf 918828892922937388) (lf 15101075615) (lf 15101075615)) (node (lf 4362575901) (lf 136353804124246) (lf 4362575901) (lf 4362575901)) (node (lf 6510321745) (lf 5460866824533992112136) (lf 6510321745) (lf 6510321745)) (lf 1148555359906676926)) (node (node (lf 101716705222793) (lf 1144019869408149568) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 1144024267790205000) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004680) (lf 134149814779916) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 112163272900684) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 7527172396562072010796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 135249460641806) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 10402988040) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 7674728336952530599984) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708439) (lf 92369916772382) (lf 14429708439) (lf 14429708439)) (node (lf 1405158271937331252) (lf 112162400469046) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (lf 8121147449)) (node (node (lf 99517413531813) (lf 1116988373153112110) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 9371846795140289593372) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1008922877850550356) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 7822338317239982850094) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 129752305074196) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 12886278208) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1044912087619141644) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 129754720993336) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515657) (lf 963857187447791646) (lf 1515657) (lf 1515657)) (node (lf 136901614280873) (lf 139650862661696) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101305037) (lf 1130534360702631992) (lf 15101305037) (lf 15101305037)) (lf 1121531563521933496)) (node (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325175) (lf 900814494748966956) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 1135030259721961539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 9298276005921082507318) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 127553416003606) (lf 16040943791) (lf 16040943791))) (node (node (lf 95668115988614) (lf 13690830915) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 747682760227078164) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204444672243) (lf 127557308317776) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302559) (lf 136350717468792) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 14227767374) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 15838961772) (lf 8523604047) (lf 8523604047)) (lf 1139548161054703804)) (node (node (lf 128104447402149) (lf 954870336271843392) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 1144014372185554998) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7674638245168773726220) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1369129474381430828) (lf 95667980976156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644900102929465358) (lf 9298113886230101524552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 130852890460196) (lf 15638077617) (lf 15638077617))) (node (node (lf 10537312389) (lf 16912769148) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 136351119769646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956272712) (lf 882795697320525860) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9372063017957968363734)) (node (node (lf 1843393) (lf 963864884029186092) (lf 1843393) (lf 1843393)) (node (lf 8389107765) (lf 138553498501216) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095056) (lf 8559919828922833928200) (lf 123709958095056) (lf 123709958095056)) (lf 8523849793)) (node (node (lf 8560118009301034123428) (lf 918844288233209928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 1144031964371599446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843598311496) (lf 6493929531958414721038) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3211569)))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1117004870861127756) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362699776136) (lf 9298077842039919706156) (lf 114362699776136) (lf 114362699776136)) (node (lf 9224444023324234301610) (lf 82473304375316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 10469269532) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282405043) (lf 112160789856286) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 698136016963354636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 9076680886557006659632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 11812429872) (lf 1810525) (lf 1810525)) (lf 8121131113)) (node (node (lf 125906229469349) (lf 864790088998453300) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 1008898686111711262) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 129751499767816) (lf 1925283) (lf 1925283)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1144030862041055299) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59929625468997) (lf 9298023803242437673012) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906480301) (lf 90170020102166) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603750411) (lf 12080144436) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 14228455508) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513076) (lf 8560226100085774745656) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286299) (lf 1134993975838007326) (lf 1286299) (lf 1286299)) (node (lf 16711688377) (lf 117661166649416) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 16845930564) (lf 14832803997) (lf 14832803997)) (lf 136905574121656)) (node (node (lf 100616656707719) (lf 1008913531129298998) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 900815594260594734) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6789077436038792790028) (lf 16443580645) (lf 16443580645)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 1135043456478969976) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 7896161332227578953792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 6789194542823244169252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570224147) (lf 14228414548) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 136350985551916) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167561) (lf 882790749048438804) (lf 5839167561) (lf 5839167561)) (node (lf 140204444672215) (lf 129757942218856) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613777399822) (lf 138551552704636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 16912449614) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 16375832692) (lf 17114603743) (lf 17114603743)) (lf 2089087)) (node (node (lf 128105521160359) (lf 1008911880586788928) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336097181701) (lf 1135012670488936512) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463)) (lf 3326245))) (node (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (node (lf 97318524526761) (lf 109961632350236) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523156041) (lf 9372062992111659581512) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857454665904) (lf 9076590809066900946982) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14295408773) (lf 17046683715) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 16845668388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957162926262)) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 139654889193596) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 81372987424776) (lf 827427) (lf 827427)) (lf 8389599329)) (node (node (lf 8560118009301034107016) (lf 954873085252239432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 1135043456814514296) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 9002749776382260445198) (lf 15638257833) (lf 15638257833)) (lf 3391797))))) (node (node (node (node (node (lf 90119) (lf 3178809) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 1117002666804314179) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 7084360466799689891884) (lf 4899512329) (lf 4899512329)) (node (lf 15638241449) (lf 9076590795872761413646) (lf 15638241449) (lf 15638241449))) (node (node (lf 13490266249) (lf 3375485) (lf 13490266249) (lf 13490266249)) (node (lf 12953460911) (lf 123155772080156) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 698134917183275016) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 864780749122306076) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 117659824472116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 11141341222) (lf 1810587) (lf 1810587)) (lf 8121147509)) (node (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 7231916385199915925512) (lf 1892581) (lf 1892581)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 117653516173379) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 7527091332868290822190) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 101165002326036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049483) (lf 1376291) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 136350046027806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 828739305504964620) (lf 7852433429) (lf 7852433429)) (node (lf 134706483601589) (lf 9076870037741356564528) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659209) (lf 900809546275553310) (lf 10134659209) (lf 10134659209)) (node (lf 12416639145) (lf 112163071557696) (lf 12416639145) (lf 12416639145)) (node (lf 6241820749) (lf 882806692436803640) (lf 6241820749) (lf 6241820749)) (lf 991289)) (node (node (lf 8412490009117514285188) (lf 963869282075697204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 9371756724247253647390) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 5460875833932270125068) (lf 7315726437) (lf 7315726437)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 1117010368419266646) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 9150539922645040398388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 6789194535126662774806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105863866925062) (lf 12885450816) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 17047027838) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667543) (lf 16845488142) (lf 7986667543) (lf 7986667543)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 109962438402120) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 13690847308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1107993270875504708) (lf 6510338135) (lf 6510338135)) (lf 2056435)) (node (node (lf 8486322024707362447522) (lf 1144021519950659638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 1008905283852566580) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 6789140486433576091660) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 1144050657881211000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 9371954901322555981888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960177) (lf 8560118002699601379364) (lf 16040960177) (lf 16040960177))) (node (node (lf 29139004465171) (lf 15033720928) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 105564793733166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256201) (lf 1130494776001740822) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421719) (lf 134156257230956) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15100797085) (lf 878297596391964716) (lf 15100797085) (lf 15100797085)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 1130534363923857512) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1148555360443678942)) (node (node (lf 101716168319113) (lf 1135012670153392192) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 1008916278968844360) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1144024267454660680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 107761669537806) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (node (lf 12953460905) (lf 11275583518) (lf 12953460905) (lf 12953460905)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 1144003926019784732) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (lf 8121147449)) (node (node (lf 10773348927599370608674) (lf 918829992434565166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091037) (lf 7822230220953321111580) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 963886874261880899) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 7527136368864564609070) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 8560172037099036901396) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774704907278172292) (lf 11544059948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 11678318638) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 936833944040112140) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 9002893914660080746552) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220745) (lf 954852741804097566) (lf 1220745) (lf 1220745)) (node (lf 12953526453) (lf 123158187999296) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 12349038648) (lf 6241755165) (lf 6241755165)) (lf 136905775456441)) (node (node (lf 10846928735012479320070) (lf 1135006070465912884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 9298167906335885885470) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 6124985642184786214924) (lf 7852630117) (lf 7852630117)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3342681) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 1117015863829921888) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 9150548930943806783542) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 101165136543766) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86871016292486) (lf 13422362691) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145746) (lf 1130534357884059662) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975031351) (lf 134153572876356) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537312397) (lf 117660831776854) (lf 10537312397) (lf 10537312397)) (node (lf 1548443) (lf 136353133035596) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 15570526312) (lf 6376054863) (lf 6376054863)) (lf 114852565098911132447113276)) (node (node (lf 97318121824421) (lf 105558351306816) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 963870387090407478) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6789194529629104635916) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 86871887822876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407095882) (lf 918844280381472840) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 15906709713) (lf 114360215797796) (lf 15906709713) (lf 15906709713))) (node (node (lf 10182981059645083369476) (lf 16644333688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 116559910174766) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145634376) (lf 1130531059885998102) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 140204310323383)) (node (node (lf 1581213) (lf 918841537910636588) (lf 1581213) (lf 1581213)) (node (lf 8389140541) (lf 138552827412566) (lf 8389140541) (lf 8389140541)) (node (lf 794705) (lf 6493884492663606050824) (lf 794705) (lf 794705)) (lf 9408965512754617893054)) (node (node (lf 128104984289417) (lf 1144019866924638272) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 112161460961356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843598311524) (lf 135249326424076) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 954875276826345539) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 900814488709169196) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 9003056021156922195982) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 100066161770526) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 16845438984) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 8560172052492199690288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 774708756708950046) (lf 12282159239) (lf 12282159239)) (node (lf 1405189058262908980) (lf 12214452278) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056395) (lf 1130534359494672422) (lf 2056395) (lf 2056395)) (lf 8121131113)) (node (node (lf 95119098552453) (lf 1135002771931029550) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 9150539909450900865052) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 9002893888271801679880) (lf 1892515) (lf 1892515)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 1117009263874179139) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 134150351650836) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 11677491246) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 13423149128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 1062934733606715404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 130854232637496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165137297544) (lf 1008895937332641822) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711622837) (lf 112163608428616) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 1130538758749208632) (lf 16980386013) (lf 16980386013)) (lf 136905708437688)) (node (node (lf 100617059377319) (lf 900827140072210486) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325167) (lf 918828893258481708) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 8559955859918876213260) (lf 7852564517) (lf 7852564517)) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3539291) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 1135030264486920288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 9372062982216054931510) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 129752439291926) (lf 17114718439) (lf 17114718439))) (node (node (lf 783713206178758790) (lf 13691805772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254830145686) (lf 1130494775867523092) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775538391) (lf 129756331606096) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551816850382935736334) (lf 136352529449080) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 14362001486) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 16846258284) (lf 6375989279) (lf 6375989279)) (lf 1139548161054572732)) (node (node (lf 97318121824393) (lf 963875884313002048) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 900825489865244736) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 9002803818478277361676) (lf 7986864231) (lf 7986864231)) (lf 3227941))) (node (node (node (lf 1188989884648439812) (lf 3482023) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167129056133164) (lf 98966515908636) (lf 167129056133164) (lf 167129056133164)) (node (lf 12322920488879407095822) (lf 9371900862525073948744) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 130857723298000) (lf 134151425392676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12147990677) (lf 16912449603) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 138550143057966) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248956256328) (lf 11006148635) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 9372063017957968363702)) (node (node (lf 123158188507292) (lf 1008900885470511148) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094009373) (lf 139653010145376) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 9002641686692668473352) (lf 843877) (lf 843877)) (lf 8523817057)) (node (node (lf 8560081976655523119240) (lf 109956397858883) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 1117015864165466208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843598295112) (lf 82472901722126) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3244337)))) (node (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 1135019269370642508) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249731208) (lf 9298276000423524368428) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 10940022812) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 10603839518) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 114361021104176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 100615985488007) (lf 100615985488007)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321749) (lf 16845766704) (lf 6510321749) (lf 6510321749)) (lf 66528306077753)) (node (node (lf 99517413499013) (lf 900827139937992756) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 6641611579735509680158) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 130851011411976) (lf 1990851) (lf 1990851)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1144030866671910996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 7527172400960118521908) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9076536757075279380502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 12215148598) (lf 43432789794827) (lf 43432789794827)) (node (lf 93089501971846011145191444) (lf 14362673238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 747682759824424974) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618382004) (lf 9002947957855609290808) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1302683) (lf 94569275613228) (lf 1302683) (lf 1302683)) (node (lf 16711622825) (lf 123158724870216) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 936856485035114564) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 127005875314855) (lf 1116992771199623222) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362543153) (lf 1008901985317683246) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 7231799293808627335180) (lf 15638241477) (lf 15638241477)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1135043453861691459) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 9150539929242110165056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 7231916400593078714404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120885333) (lf 10403086356) (lf 8120885333) (lf 8120885333)) (node (lf 140204444672183) (lf 130857453863016) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572064459407374) (lf 139649252352126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 17046683726) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 16846323828) (lf 15101321375) (lf 15101321375)) (lf 8523800687)) (node (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926090784102505085681668) (lf 1144019869743693888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375)) (lf 3162407))) (node (node (node (lf 13490004103) (lf 3277175) (lf 13490004103) (lf 13490004103)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 9298276029010826690656) (lf 53331750412365) (lf 53331750412365)) (node (lf 129757943038128) (lf 101166210285606) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14295670933) (lf 17047249022) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 109963242962996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (lf 9372058511608756486326)) (node (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 774711505353801756) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 8559955857719852957704) (lf 876647) (lf 876647)) (lf 8389599297)) (node (node (lf 1400875) (lf 963880282359513160) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1144050656069271672) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 9002758783581515202574) (lf 136904835915977) (lf 136904835915977)) (lf 3424565))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1117002671837872200) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 101164599672846) (lf 16712016073) (lf 16712016073))) (node (node (lf 900812293645844612) (lf 3391869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 136349911810076) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206733) (lf 698139315229851656) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 900827138327379996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 16845684774) (lf 1827027) (lf 1827027)) (lf 66528440393785)) (node (node (lf 1351717) (lf 864786790463569966) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 9297933718055750565916) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 96766150443016) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 136347495546947) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 7896026214343152943150) (lf 5302231115) (lf 5302231115)) (node (lf 16980484331) (lf 7674674278363839266836) (lf 16980484331) (lf 16980484331))) (node (node (lf 112711552835723) (lf 1376419) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 107764488110136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237129) (lf 900806791725080606) (lf 1237129) (lf 1237129)) (node (lf 136901614297257) (lf 12885540928) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 1130511270958104632) (lf 8389369941) (lf 8389369941)) (lf 8121032761)) (node (node (lf 8412526037914533249156) (lf 1008905283517022260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 9371765731446508404766) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 7231763265011608305676) (lf 7852597349) (lf 7852597349)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 1135024762163740739) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 9150449851752004452406) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7231916392896497319958) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 95669054717996) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 936833944174329870) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 127556503011396) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020038606868) (lf 109964250382408) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 1130538759554515012) (lf 6510338127) (lf 6510338127)) (lf 2056427)) (node (node (lf 8486285992611741450374) (lf 900827140743299136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559217) (lf 1116991674909655092) (lf 12953559217) (lf 12953559217)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 1144052854756982908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139599) (lf 9298276011418640646208) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040927441) (lf 8707691955289546227748) (lf 16040927441) (lf 16040927441))) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 109962840309806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967253) (lf 1130500273559961622) (lf 8120967253) (lf 8120967253)) (node (lf 140204310421687) (lf 135255768875116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1581215) (lf 864785690951942188) (lf 1581215) (lf 1581215)) (node (lf 4362575925) (lf 139652204838996) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297)) (lf 1148555360443678910)) (node (node (lf 128105521160357) (lf 1135012667535679552) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 1117002670025932872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365787996326) (lf 127552744914956) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 7527091331768779194412) (lf 7047028745) (lf 7047028745)) (node (lf 9150634525732254580904) (lf 114358739402766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 864788446912544936) (lf 94568603549726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 882790748243132424) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 9002839867066505691184) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642899) (lf 1144000075715338268) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (lf 8121147497)) (node (node (lf 10773348923200854310916) (lf 918841538044854318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9298023808193998979228) (lf 7379562406379015110684) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 963886881576763476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053954476615417994) (lf 9371810776238875213870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 114359142055956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918820095354028164) (lf 11543273516) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412517) (lf 12080971828) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 1044912086343442444) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 114361557975096) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1515669) (lf 954849988058832926) (lf 1515669) (lf 1515669)) (node (lf 136902151184565) (lf 136352327729216) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369885) (lf 16845832248) (lf 8389369885) (lf 8389369885)) (lf 136905641238713)) (node (node (lf 10847144907794593103878) (lf 1144013269854871604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 810742502201393196) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1117015865977405536) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 9150593966940080570422) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182190) (lf 107762206408726) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 109962706092076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122060220809366) (lf 698140415546802196) (lf 122060220809366) (lf 122060220809366)) (node (lf 113039213253971786519593014) (lf 135253084520516) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12684861581) (lf 123156577935456) (lf 12684861581) (lf 12684861581)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 15570264168) (lf 8523604055) (lf 8523604055)) (lf 139104664527037)) (node (node (lf 101716168335525) (lf 954868685058244672) (lf 101716168335525) (lf 101716168335525)) (node (lf 680003) (lf 1008906383364194358) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 7231916387398939181068) (lf 7449944167) (lf 7449944167)) (lf 3522847))) (node (node (node (lf 145136138895364) (lf 3309933) (lf 145136138895364) (lf 145136138895364)) (node (lf 1450033) (lf 11275567132) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720623630) (lf 7822338331533634011208) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15906709681) (lf 127554355527716) (lf 15906709681) (lf 15906709681))) (node (node (lf 12147925139) (lf 16643981379) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956272724) (lf 1130538756467507222) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 140204310192311)) (node (node (lf 1843357) (lf 94568939372588) (lf 1843357) (lf 1843357)) (node (lf 4094074925) (lf 139652339056726) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 7231754255613330292744) (lf 15101321425) (lf 15101321425)) (lf 8523849849)) (node (node (lf 128105521160329) (lf 1144021520621748288) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 138549740404814) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760200) (lf 9003056020057410568204) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 963882476215304259) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 9076842997451894620174) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3178881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 105563719991326) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 8707746005082144538672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 878296495940796446) (lf 14429642887) (lf 14429642887)) (node (lf 1405189058732695606) (lf 116560447045686) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (lf 991349)) (node (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 9298113862040845713436) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 1117009268907638868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 7527091336166825705524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 9002947938064399990804) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828892453707908) (lf 13087653934) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 13691584588) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 1071941932861472780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664330421) (lf 134152767569976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 237595) (lf 1008913529518686238) (lf 237595) (lf 237595)) (node (lf 12953526441) (lf 13422411848) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 13154607172) (lf 14832804045) (lf 14832804045)) (lf 1121531563521933496)) (node (node (lf 96218610196615) (lf 963877534855512118) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325151) (lf 94569274916908) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549)) (lf 3326231))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 1144037461594194016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 7822320312737077985344) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 134150485868566) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 1335374) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 117659287601196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 792718756500865044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 130855843250256) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960965571011592206) (lf 138549740724348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 15033172046) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 15973179502) (lf 8523603999) (lf 8523603999)) (lf 1139548160517701820)) (node (node (lf 128104984289447) (lf 963875879145463872) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 1008911880922333248) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719)) (lf 3260709))) (node (node (node (lf 145140366778374) (lf 3195253) (lf 145140366778374) (lf 145140366778374)) (node (lf 167130062790702) (lf 100066027552796) (lf 167130062790702) (lf 167130062790702)) (node (lf 12322920488879339945998) (lf 9150593976835685220424) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130857723297968) (lf 135250937036836) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14295474325) (lf 16913031292) (lf 14295474325) (lf 14295474325)) (node (lf 105015642742935) (lf 139649654702126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 11007123492) (lf 1007709) (lf 1007709)) (lf 9372063017957968232630)) (node (node (lf 303139) (lf 1116987276527599660) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 138555109113976) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 78074452492296) (lf 942181) (lf 942181)) (lf 8523817025)) (node (node (lf 8560118005452542083208) (lf 954873077803057187) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 1135030262674980960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016103) (lf 8781325797102559870990) (lf 16712016103) (lf 16712016103)) (lf 3260721)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1144026463994478659) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839309448) (lf 6715425586424339398702) (lf 127556839309448) (lf 127556839309448)) (node (lf 59930162339885) (lf 91269397528596) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 42334217674757) (lf 10469531676) (lf 42334217674757) (lf 42334217674757)) (node (lf 16308936883) (lf 116558836432926) (lf 16308936883) (lf 16308936883)) (node (lf 5704933445) (lf 738675560435449868) (lf 5704933445) (lf 5704933445)) (node (lf 136905641320629) (lf 127555160834096) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 936845489918836784) (lf 6510321741) (lf 6510321741)) (lf 8121131065)) (node (node (lf 125906229502117) (lf 918833285130903604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1008923975214694486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 900818886755680308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 6494001593950499291158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 15033761888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 828740405016592398) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150688575524852891828) (lf 9003056044246666379320) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269907) (lf 107213927809068) (lf 1269907) (lf 1269907)) (node (lf 9150449853405433594024) (lf 136352864600136) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 14832738461) (lf 1044942876092203076) (lf 14832738461) (lf 14832738461)) (lf 1040507)) (node (node (lf 100617059360903) (lf 1116999922186387510) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 864790095776448564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 82472767504396) (lf 15638241445) (lf 15638241445)) (lf 3473693))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 131404458746023) (lf 1135043458626453624) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 9150548936441364922432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 96768029491236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161436819) (lf 14362001443) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508519) (lf 139649520484396) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 16845537300) (lf 6510272585) (lf 6510272585)) (node (lf 136905775440087) (lf 134155988795496) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10671546511) (lf 139649252048963) (lf 10671546511) (lf 10671546511)) (node (lf 1400987) (lf 117661971955796) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 16510050422) (lf 17114587351) (lf 17114587351)) (lf 115457101795695841518534718)) (node (node (lf 101716705222821) (lf 1116998271643877440) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 918844286421270600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 9002839847275296391180) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (node (lf 11879702701) (lf 10469621788) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 9372063005305799114848) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 107763280150566) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 112162266251316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1130500274633703462) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 1351843) (lf 1144008871808360492) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 900812294920405020) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843)) (lf 8389402689)) (node (node (lf 3154485291) (lf 963880277192015939) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1144052855092527228) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915945) (lf 6789194530728616263694) (lf 136904835915945) (lf 136904835915945)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p28512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c0004fcb879616a47e5501b805e01d2258cf05077d12b625884ac87c30f2c1f0501982f206c27f9c1790ba63fca80bc38706c5072e035818105f6072a7e9c1791fa540562e98fdea02716a42e785ee9fcb17947f246fb8df61e92808c5a50bdd1ed602f87b49efb3dec18b4707856e1c1c7be486b910621aa807c043201b07740434f7d85be3df403b47ab91021eaa805c21d0b5e10f47f850098fba09d213bc17904ed202e448880b0689401e06b9005894600e40764fdf82f23f7a801c6810de5400601580749fff017c2ec87b4897f1b8c18144bb897613fc25f44f181ae128c08584f10f6f1edc409884c9ffb1b8c26943f787a20fda7fdc50f0a1213327fccfab075e0d641314f8f807a021a13bc1af04ee1f767c787dc9fef177c0ee8ff5882a3e6a3d8c8810f613fce16e81b09fd30f440248fe880ef05e403b48239046128c441884709e93fc630886249fdf035c085415f82be03327f6c5930b2a00927f5c05900e93fa622c83f488af115c22585189fcf1b4c2d042f585ea0be41b141c983020722038c79f00e13e6e2de860e80f305e402c80778bb23e6a000c077000201e27f2c2f103913f8e3ae8bfc9fc31eec3e34fd1805e3f427efc247035d3f7612180d483af096c0eb4fdb809a04d27e3cfc70fc921a643480749f73174c16e87271f723e447eb48698f4a204c43485ee9fb3142422d4fd78b4a17c27eac5e10dfa165c32f4fd3849206ba7e8c3cb0b6612841f044d58c161082269c4d30a0e13527e7c49109a13f3634085c70b413f2e25183e090b70f4442d400380ae042c00180749f930b8c7dc4fc7902621a42f64fc590ce01d4182c8570f450c0e181835106093f0e2dd872f0c1d3e060bb8f809f7305e47dc4fc182f20b7c0d88f910be53efe3b4865e9f7b05e40d78fbb9f2a01d27dcc5d300be06c261dc6810e561be23dac17901ae0b740d8810b0fc20b5e43987b485ab0b5c1a482d48ac3044c2b084d0981b03dc29d84b8980b303461d8377180930361b6836706d230325fbcbf70efe1de45ff4bf797ee1dcc5fc4fb78a0613f41d987689f6b1b747ab46c382fe011c0d046bd8d86162435e476b869e0d1c3b547eb90ea1faa7d9c5cb035112b625685189f63023c0564faf8d021aea7d6c6810b8e1aea7d5c3af05f93ea62cf80248df7204c434418f82ee00cc10f818e8def1bdc2c886fa9f4f06040e5c5e503953da61d48f68900721fc4014fa5811e02ba7d1c141027602ba7d0c4930d1521de44188769f3f023c0664f9d8306080c0124f9b85be06c27ccc0170b413b0e38d87271d8521e63eb887310f13e5e0c085e30b413e56069879c90f721ec585868f160521ee348869316c91f4e03987d311061e7a3fac87b0fe93e4e2f781af1f23034c42f4f8f91021fc27a8c0151ea13e361008262907f21fc41f4f8b868a2054448880a87bf0f2c1ef4f898a0a145c22e4f8782ee063a7c1c7451f053e161e585a907fe0f7a7c1c6830a313e0615985ab006e06427bfc5a9080617c27bec3151ef71f7444088048d6f1adc3aa4f79884e147c22040b78ac60edc3b540b38166002c05b4f778a6e0f9422e4f758e86157c37787689ee71d9c178826a9ee304e41d080c302b53dbe30384850cf93db635986a10b411d5e3a183ad0ab61da42f083810a6a1d5c3098f629ed7156c7b34f69840209f41344f678e860eb43b547938f261f227b2c53d0ead3d8e3a087550eae1a042e085a09ec30a1433b4f5f82fe01042e482cb03ca069a3c5c04d07e51e26003878b0f113d763a186d30ed2141c3454f5b8b7a0fc27acc5ab031d3d5e1d987668c9f1d7432744af895612bc28c4f558ace05d20ebc1810bbe075c0e34f538b9e17ca7a8c01b01993d3e29b84609e9b1ac439b4e178fb6201a705cf4d1c2e1c9c7054f4d8e261c3c704476d8e861db2404c873101133361e8817f009e009222ac5c308aa0fe23d6c8830f5921c644088709997333466585189e97172c02783f49053215c4144f49908e1f6e44187d28f231e443ed40978282025a424c86510e621227a3c2b718893d161428f409e8706540124f4187520f2279fc46f1deb1e543e5483b9dea20ea79ec55f1e771d0c3b54f398e86072c2f185e50ed93cde2f281c89e6b06040e54f3386fa0a1c79640fb81e203ec0124f31840209a2797c537096d3cb619b83c89e5720943d4c87b0f511ebe43987ae90db21ec4364f298d021ae2793c53308b9226643d88989e4b14d41c388438e821d5a41bc88310451e563ca883a8fd322243f4479b8f3620dc23a47938f26210a791c28107913c8641488570fb13c7e1be8f0a9e3b208c44188469e371ff443f87bc8ecf1d0c3b34f199046220c4304f17827a05040664f1584020992789c5850de93c463cb888a9e1f178437a4f0d830606141b14f0b840208f2784c34b04c93c1e03080870016033277bc3931ded3c1640b87bb91121eea781c193070608da3fdc8890ff53c061e983d50a313bfe46788cb00493bf614d820107060d8a77dc1370a5e051a77ccb3701862a6277bc29305d1216e2e383f6903b1f44069c8810fb90346068801301a51e663cc881c8f0f1e1c42d85829deb21d444947ed90ea1fb2779c4910971221e44488869de320543e2c8910f891f3642c87cc911f22444474eef870608e23cbc7970f813bb656d80a11699) (ReplayFast.packedGroup 6 0xf7a083c1070e4a04cc7314e658e421c947324107820e37e2618c4f51e3a0f72083ce59095630c420a8e6b07f639b40938e3b026604b47318e1d05ba041a79bc3b306c530c66fc8e59026630c2739c5350ea130c673784ab024e398c739885f186139ce02e80d31fe638ea0d9c05f1fe5041e06b803909463fd41e5805d02f2211c42288370f121ec406983e1020e15d405d81b29c7b20443dc48239046204a624c531096d30c61fd8e76925700d47ac48838b660f8234cc0430beb16f41fa45ad8b5a1d2c34c44ab9bf2220c25585f5007a049c09985d91cda38ec7318e5905ba38f43348e7304a240bc6248c31075e24aa71ece631c76396416e8e5f048e2c447fc8ae69107220c03284ab0bea00f40968133010e075471e4e778e4e17ca71ece6f1c3a398c39385f310c220dc4098e6b1dfa19f2441c133095617d4093812d1cc638ec72c8e6f1c3a1c9c7dc8fcd1e6d12ae73688891bf217d477e803d024e39b444185bd07ee0fd429b844b0bb212aa495d00f04d917660ee8065010d12ae73681331cc604b42ec8e77095638f23b1c5070ae512ae44184ab205640cc734902f0ac624ac3b14e779cc638ec70e8e591cee23247ff45d99cda04cc731812d0bb238f616a84b90a0e15cc71e847f160e38747b9c2b71ce938f65aa84df16ad176671d805b1106398c255902b1c7a156c734900d0cd2396473b8e5f0bb23dca734c5dd0e52400a71ece6902a6220c71d85650ec640cc181856d1c791d8e441900d0bba215c39486810ec6186c37c900f86b20bf271ecb1b020a2da24fbcb0116b20c4459349f1854203822facdf91cda17d44448127025a38ec02d8e6d1cd6371c70e83cb006a022c21b80d709460f74410878513e227dc29b84b70a1e117212dc1d500ca096a625c4a3167123262628e768beb37e42fa85bd00860fdc1fa812d026638f40938e6d1c76398c59b902f1192396481a82dd060639dc2628c4a9193019480745f5826604b471e81271c7639bc6e38e631c3a016c045872701ae00c446688c90f0a217c2f9c5f50aea17ca817c46b1ce5409e259885a91031c444404ff58ada13d271ecdf91c7a01ec00b8043204e16f41fb83f50a6e0f44093902f0bb63fd433084610a1e18642d0869d025a12e2817ce6d025a04cc817900d0bba1ca47fa500d9c7639cc73b846b098a2d5271ec043204e403471e4e6991ae11fc4724e3d8086021c81380430b7a0fd41fb812703de04b473490351c7940de2b18160a06b14dc81984b90a1e198423050338bb61a0439486f90de619441d98857030a0bf2734ce3b0606371c70e8e591cee035c2ec8e689c7b39b471e902ea063156c2b9502f9cc60b5470e8e731cea11ac15b8b009c7b38f42ee86810e521be437983b305fa06141a4829b10ae3eb43148f649c7b38ec1818dc71c3a39cc72c808b01ae00c42eb8e3ca05b10ac04b502b99ee33ec28c502986b20c1a813c8831cd939a604580311c7b017471e90271c720b8c7344e3d80ba409c16e82df1c79409e0bc88bf20321e3c3f15015886e0f7a7f4cf191ef13f3677e8e709f83017480a4f938ba606ba7bcc5a90bdd3dce12383bd04ed3d6621b8f849e731cec34087389def170c1fa425b84b622462f181c691130ff473540078f5e001a441c4091cdd22062e98fc090ff01647de487d87663dca43ac5d31f2521ce2e985f290bb060479c445187a21142383c0590e0d215e1e88fcc90ab05dc7ac46b78e821ada3abc7571ed5214e23e8f78828f04dc0a34155827205520adc13902b51d3639e874c831b05dc0c6418b82ee062a0c8c1770321052609b8148829704dc0a54145826e05121eec3cb07b90f8e1e583e2903f0c2c77b415d827205720acc13902b1055e09c8156836705e40d941ad82f206b20d7c179035d1d7e39f875e9027100c7f447cf903e1f3a3e1c81f0f851e9640987a48f1f215c3c7484b90ae212a419c87510651ff643f87fc901f2224407478d91121e32417c889105d204644888108fff22443ff485190e621f23d3c8830f4d1e1644087848b0721742c144fb90aa13ea427c85309f5204642784fa901f214427d434590220d12406c80f06891e364068344800f1e3400347858f0a001a3c7c78f000d3ece0bf8fb29f431d147d0418f8b62063a3b5c55b0ed53d963a08f649ee315547b8478b87a21e2a22ac3d108a93d6e1e88f5a81c304fc070468b8e8a1a2a106c18304191d963a187648ed31d0c3b441c78302071a0e2c181038910be1e9842e82a304ec0a841a982fe06a20d3c17f034d068e0bf81a2834b05fc0d241c38302070a1f9c3d107e50fe61e883f88c371d1c30d47558e821d523a9c7410ea51d463a08750854b0614152449b87aa126a0d0c17f0341058609e81608eb31d043ac43f587a20fd21f8c3d107e10bee03582fa9eeb0ecc7ba40b78e8602da7a5c3d11e953cde72c8e6b0ba63cda228c45107e940961ac835305fd408e24884cca04317941204f7f83aa021a79bc4031efd090634086fc8363174c0bc8f37036108ee11d834b04813f2e2018fca9fd300e47e54efd8b863fa242cc3af1df91f063e0834510b220427f2c06503b23f923f2c8130fc9407e21584609f2705e41248f929f233e442f74f7f80723dfc78c8fca9e6f3e442f842fb83020bec79b47b78f6e042a7f2c1811fc9407643387a390ae)) (q (ReplayFast.packedGroup 6 0x32142d789971942071c2e685df21de32c2437c21d1555175e0258041028204fc66680270332326c10e886f191e300468082490bae016413a87dd035d30060a0813f199a074c69f85cf081e4074808486f843a04ec21e85af201630045c28c0910de092441483df07c603a46698c8703a6101c6704c9b8082050409f8ccd004e329c64285af132e32840e98cb10b9e43ba4cbc141027a09242eb8059035e1f8c18280d520b6326a4b8c97121e232d24b8c219043a33f24b7c96f0496091c689496f8a2e14342828513197a0924665496d828204f406a4915922a346a4b5cd01048e330248acd53069a0d7c11e90f3027e050448a821b043a327c0bf8025043a050409f821b193e3334282851708c632841af83551e2e098c64d896b048e18844c7496b99420d7c1a683550a0a098c64d82471086265a48ac34d06be08f48798d5321ea141428b84631e2e245248bc917087210d46534917995a10f469e491586be04fc1aa8141027a098c4b28917004a25bc48a90f712d5245e09e897112da245c87bc0c3198210f464d50f5869a0d7c11e813f02820f444568024a1e704fc0a08181004a354c654821d1161259609f814112ca258c01250f18436327a877c141027e333465380270082321420385ef10ce0c140a0813d20b6033464d46b78a720e1c35b50ed81420522875c1b5064a07e2319c6290c661682874c3d5099d428623e851f0142052483690a0a1cf170c2e084b4a1cb0e342a090d510861a6c870481990062062871c7470c33186428c42cd859a434a850c51f2141438631886270b411a8e35186b50b41437e2c885850d7d437631b8462a1b7143c28484d0a1af0a0c86b50d98a761aa486a50d7836a099a86ac38d0ea942a62a090a8a19b0da413890cca1a717240d450d18c121ce2867c3b504d71b6c2af876884cf09ac1a98266a19b07fc11250cb8c6e116a864c48f1021431e0da8302a18b196485e50c381ee12da860d02504c942fe2ad90bd876a3cea85dc535108542e634a82c081c3126407050b78702210a0e1c069038542d62af8f66a15f17140d247e783fe1f9a108c2110579095e8578256a16717140d150b18dba1da2857c7cd0fdd42b62e485c50eb142ae310852b0e9942a61c68842a14f0d0c10882bea14b19647da50a38c1207ea850c4270885427e3558754837f06fc7d5509d8dce1bb484dc6350c56168284cc193053a0b3a847c38b211d425e2848460a12b143c230509381fa12e2848c8030f91423e29a907ca11b171c1fa508b8bc60712844c49501c105762aa80c302b9421e11b90858b8a069a841c491099d42062138472a0ff01ec0fd507d8c72210a83dcef508e509563f68254898f030c2aa873f0c9a11cc41c883d0f2a203c3e7889302ba131c3af5079908641de30e844287af0f5c7a58441013208ea83ac3a904d141ce149880a855f0abc113507186de1494050906f81d2052a836c8330f7d41ae2e481a2a0d310bc28c5067809a3bda0d0c04b034141960da8262a0c716fc0d14d83a0c6360c02f8d7ea0c7015c02c8e40a0c316dc019505f8b7e417602081a4a0b701540375057a0ae399206ec0dd1999405e35f86b90536405a82cd01d0be508d60348234a0af1e8c3ec4883876e158c3b444a7894e220a0ebc06903ad1f9e40587e70449415602381a483170acc0c55053881a17ba81ac5cb2069403e025900ea0a3074c0d3468586c61a14152504f80d60bbc0e4504d8096172416681a6a09701241f945ab8b5600ca824c5cb009e0fe2823c219155541163b98b24a087219c2f950418fea09d2434c5ab10d140fe2cb85870d7d40f6014805500e540ee0148074a073077c16581a6a06b013c1fb4fcd9f9a0642819c43107bd057e033815ea05f16f42088450a04f013481344518092114280ac4431066213a413c1d3104d3f4e2eb8fd2a01f079c2df900d8592069a7dec5d700523ef2801c5b720293ffe07e82d29feb10a430d4fe99c2e0c527e6c46701d93ef61288fbc9ef701ac4134f2b85660b746fc8f7b062500ce01982191f0d399601c82b3032137e602f82dd203133ee2e481a699f313f42684cf587063c2a618c10f01c123262df81a49123128c1f0485985663e0470b831884ef017412385d304ed209e2ef85bf0392071c0d388590349185e2e581a68ad70d4c11e44f18086104c04344ab8b960692234c22f0349119e3d787d688cb010c20a808688bf200417442f588be1404232425d96d62dc426c8b62846b0984116c5e31e69075e1308890829f3fa449541079bf2049c099812d0956041c73281dd00ca177c0e481c7082a0fec7368e6b1c3a398c71d805b045a119c234902f03ae097472f86170e4a371c06b8cfb19f233d467b82d909e2232426182f506ca053c2b58431086a02cc11a8e708ad700e425183dd1862209c2b587af09f603ac3e181488c2f10dc79586611ce108b670e8e6b09461c947e68b5916a61ca425d4091845a185c048480d8fd620327b9c5e5038d3996099810709560fec7368ff5205e39bc20c8e650be6219440480650bc6398c0c08085025a2af409381c7039238743298e3b05b2232418a88571ee53fe61518fa09feb12ac0428ab89fe708242d046d1898a1b427e6ce3b11922d527dcc4b307f108361258aea812302441064f59919238ea795c5af011600d410e80a31e56) (ReplayFast.packedGroup 6 0x60411b86630cda09944b6896f12ca2624480898d0af602842018cb08b57170c0218413181d0f76453834d06be026c1ee8041046e16ac68d85d7007e1e9c8238c9c8f4f144c282803f096e01043d3857b0806128c0408be28f4f0d3409d835b17722df40748971175d175e01f804100da14142898c0119a212dc2518aba87bb04fc0a083dc8b5735342eb808287bb22ac01240839a92026c041818110de346c65483dd03ba07442d545b380fe00922d5cd4d0a2e143428285131a6e24ac41587910b5640aa1eec09b0106060443785b307ba0ffc69b43dd8106026c0c0886f1a6e050409f808303021e9c0128ca90a2e141404d886f08ba0f723d3cd1b0b66020c28b850501360604437845d19520d7c1a68041046e1e9c495882b0f2216ac67b47a7808204ec2bd87a7176516ce00285b30cc235322d9c67b0136020c1af8355028204f40ee85df191e071a2bdc5b3194d0fa619481190dc60c02041cf170105039e28b850d0a0a144c65482192055020e1a6835f0af608dc073809b1a360014654808312de19841f48219127e16ac3ec882912c624ac4b54963915a21ba49fccc9048e34321f4ccf1048e32ea041cd1b19520d541af8263069a15ec11b808312c6086467b408381ce0d541af82630136145c09f8505028221bc22e83e901060092437c13f02820f4402180248107145c282804308ba2ba45758aad08f6020c57347f9966a29ec0508ace8f4f020c3d1ca6f156e028455545b3843233ca2bdc0e70136145c09f8505028205fc666804108ba00941f4cca91a6e0f7621b88d481cf3c5c6848cad0136346c1af813f069a0d540a08263198e091c45b88b3004a010411b8e6d04322b1a04dcccb1a92026c0738d37086e32a2073c09b19260f7423d8d1b190a35340028517027e14342828513028233343308ca92056355c10c80e70f461fe21eecca9013610dc69b8c931a36332c6428d4d06be04fc1a68141199a08dc0a0813f199a145c28685050a2640ac10c8c13182a182c5db409b9926332c609809a81cf050409e899704ea3f74661409b9952346c01480e719a634dc665809b01ce0d341af8187046e0f7456883d1069a0d7c0c38237190a353409f814107d20094305896887d30d341af8187046e0fa456743dd827e050449e8bb5127e2ecc64d8f8881cf145c28685050a2640ac04d80291a36332c0028c851a9a145c09f85050282333422e83dd03a6341402c80730f3e1e743d380d301463f4c07343dd828204fc66683dc81cf074c330851706be14341aa85050a26050409e826510dd026e000879d01a61e7c68d82190052332c0028c851a9a338c41b8219041e145c09f813b0a0a050467b8ccd08ba34dc33083cb07be355c2bd85b31fa6356c68282cd03a633745c0809b01cd338e6658c851a9a145c09f8505028201646828cf7199a074c22e83dd88362f7a073c8370f12039c1ee4cd38802334a670c69b0d15336e3fa83bd04f133660398f951fa5334e8308f212005332e64285d71a9932f618e82d2993f00b40148c9e859b012c1664cb7880a34da642cc85081e324a65ac0a1158d32861388ace99370fa40124c858e4217cc43383050002324a638c6131f2d306e1e8841e93fb04fc0a089fd1402009260cc5c3181d305e09f81410b3a3ea2607c44f07e930263548754970b04fc0a08fec922f1d7463849158b1e19122ebc66d0009063e2ef860e800b346c0028d5280ef015c0374005922a0d341af823d0bae00140c785130a0a010c01f84b70a2e118c0208077043a245c21e8c1719ba04ec5c2834d06b603a4604897182660b3a48bc0431a6d063e0028c928147022c0514077804e145c2828c850086010401f8463194e25c464f8c9d00ee32c43338917193a329c2828513096e128c60b407790aa1f644148fca800b32a448a8005004e08746a680770f3e1fcc13a824312da416c66140778b4a145c09f850d0a0a144c0a088370fb6063c8158ccd1a6e10f420383de800b01dc2eb80051229035666180d51a0900162d880330fb20c143ea87a9043a009c60780a3000a01ba609c40b1a91303e21c86671a9101de2eb821d122a009c1a6835f047a145c09f85050a2605046508cb71936333402585bf0332079c2318c1b181e10f46928d0100b201bc3ce80d300ee35143408729096e1afa607c34d0a0a210c09d8b85181214142898c0f01d212dc60b4c0f98120d541ad8cdb19b2304c60c86bb061a1a0417f8c0e982718342028c129837141428b8463069a04ec2898759097a32d46048b851836305c34a80e919c532de10e85d7069a0d7c11e85170a0a32dc33384611cda10e45da4cb7843a175c1a6835f047a145c09f8505028233342318bb5196b199c48b4bb1877a2ec2650c21d069a0d7c11e8aab03a6328206ac26101a932862eb8c9b843a199c1a6835f047a145c28284611cda10e45684c8f819a09a2645c7db0fe53006600804f0086322a600cc8f008233ca2ebc35f06aa175c78b82688baf175c6008c878a2e143428285132055300665485d71aae18444b885b1031e1f5443687f50c4609e44b8834d06be08f428683551e761dcc56f4997849609d2437c0d51995175e1a6835f047a145c09f85050282333423185d71a8232dc21e821d15a1175e2828517028204fc6668463122a0104013834d06be08f42eb886f194e))) (q (q (ReplayFast.packedGroup 6 0xd7c1a68ac7155a07a411b4053807616dc7c340458c7602ba013cd5300de009c0298cb7008a304a029cd5300de19b468d802700de354c09e820d0466100467b802d0f22355c09f8d370a2e014c02a8f9f198504fe0c08d53027e04ec0a083d108b2009405a805300d2083c0398cc30f42092c82042339a3608340138d5300de341402c8233030e1c5401780730f3a034c2eb42339a0a016410680271aa633dc28b82331a6d083668d80051a92014c6a9806f195200a4039879d01a608340348d050baf3f4c3308d56841b0d7c1aa8cc30cc2355c2eb8269041916ce0348f9e8803074c4fd40d580323e62022c4111831009e68d8009000a011c022804900de354c1af8355004e177c3c8840101aa09a40e381db1a6e337467b85b31a55035600480d500091e4603786611aa5009e6828009000a012465b8d5300de1984013805900e61e740698fd31aad10060048005009219b469b84011a9116ce2db905680e316dc732406f80e2103c038806f1aa60fec77e84051a7d01c60388d4c8a2f16dc017813b028201cc3e9879f041e20dc81980b4846711647d140d5827a3e7a062c5d30bdd01c6037806d1aa616cc0388027005e00b406a8479018a04ec0a080b5046621a467940d596fe354a038cd530276050403880d5015e26340568517041e08cc41587911cd9145e2188baf10e9035603885170f3e01cc02980d48a2f354c28b813b0a1a14142898141106e1f6c4c48d371f0a10c405a820f046621524c4c47900da354c434c4211df901c60048049131221a42188071106e2ebc69b4989808e002428b850d0a0a144c10780710fb6215642a902a80e301c406ac141027a016402a80d490d304ec05947918f2221523d5c13b0282262405745b380de16cc0c087ab1aae173c4348b81a03a404a434cd53027e050469b83d10092009438a805310d12dfe7d1887588a6116469e47ab9aa6009c017802d0e2b145c09d850d0a0a144c0a0902b0e2a34da2d9c5b31a351c5622c8233016916ce682806f1aae01646a9813b02823f4c43a80830fc616a4107830500e6009c05a80c588b234da037c00500de01a4682800500de01a40628b810b661c540148ca88e2b001402980730f3a034c7c98d570492346a2d9c00500a634846588d0d1ac600a466c40c59aa6184c002806f00ce01a402986630b660314002806f00d2005c00c806d1aa604ec31985a10b86171431a841d170207d46548b7f176602845ef45b39aa6198c2f08d4d195234146748d491abe00a42068fbb1f9103166a98663000a01bc033806900a635346548d0519d23524014840d00e61e7418280d310ce3f242f98d5f0e2a1a046ad406f800a014c6a98b851a9a346c6618ca901162edc81e879d060a034c3d588671f8234142d980c5049601bc6ab45b39986346c6548d53176e40f43ce80d31f8234141828867000a014c00485b300df198c6a985f3176a01ba5dbc40d177235222d9cca91986354c6ab85b31a922ee47de8bb71a092ee61fd840716fa34da5dbc24b1aa6171481e87a1060a1fd443382750be6083c0d28bb5839e1c9c6954baf8b520f7a5c2c00500a6327c5c080730f3e1f6c6a68d1b01ce215467b4b81881e35325bec44f1e9527f66848247198d27ee02389fa92e3013c4b849fb8b8a08cc0d2499d8276050400289891f45263e20c8086931b114c7d149898c7602b24b8c231215d25b62da82bb1f9925ae56480a115fd25a640e8f8692cb0d7c1a6813b028202bc0598963808e08e2494c03d015d1f4e2db803b0fa63e1a483d039034e240e16484b89163155c0ad48a9914a2cb45b8877716e922964528b330f022de2452c7790eea2cba2ebccc30b6711ac6ab457b9dda2a1a1eecac515861dcc559435b954e2a5c076c7731551027609d813d02e901be0768abf0cc20014029834d02760d5409e817507760f2419d832d025e04cc5608aaf192601bc3908cb080df04ec53788a9114a00a4037879f0f421fd404e8ab70c6e03963bd8ac2813b028404e82790f12039466b40ed8a1a14142b9409b865a0f22041c24920123f4a003c00701d900fe36d84cc800b020c04d803f000a16ac04283dc807f001404d80830b560f741a6835f007e08dc0ca8b85032e05fc60b85d70c5e16840f281e903a2064c09d850d06aa0d6c289813d024e04b479787dd05fa133c4fd8907125226744da89fd01d20414667403f800a026c04185ab07ba00fc02081e90b5604fc0a087dd1dfd00fe002809b010616ac1ee8d1b027e050401f857b115a22c42d9403f995200d468d809b010600142d585d7007e321c218906104321f543d480a3120500fe09f851302823bfc567803f0af608647978c4b19a1240e04d8083000a16ac78b8cc10266049c09680050136020c2d585130bae3cbc66e84a30fba001404d80830b560f7468d835506b6077417e8ce901ce34ac68282dd1821240677c8ae68baf001404d80830b560f7403f85d68fbb34dc2018d4c8f4f163401245d7800a020c3368ca9028204fc2eb8025000a026c04185ab07ba346c3d386630fba074407388b090df0ef44e347dd86be04ec1aa826512da25bc48189650142263a3d3c0050136020c2d583dd1a360d7c1a6820f046e07446a6835f06aa198c132896d1a0a330c6ab8fc10fba265a2ebc0050136020c2d58d1b06be0d3409d835502fe) (ReplayFast.packedGroup 6 0xba6082855105d242440ac511b9e360b0288cc6ad0b414146297837920a220aa88bc23d047244560238cfaa227007400780aea2230f541e884b484470da4111422586d20892887c6ab21b944363908ddaa0ab053482a510b802600240584f2387523c8a884c01f002202b2883c557074a0562458c3a5116112f629b84630a1e12f2882c393077d440e2df85bb05a944061f28f2ea1ff276c3b98a569b9b3a3472d821f1b9916ce13485b304c943f60308f9ea1f706e413350f98d9a1d7a08ec29b0d5e1a7c663411b823a046c0124f4186f63d0263fc26904c6178c0e44c7d870e427a630cc6118f908d67868541027642a411a8613016d175e08085d698fb320463e8c6298c3318463f5055a1ee415416750b1876642c287bc2cf0b920b4a63fcc7f18c931863b98c60a1eb1f341a241a585a217140d250f3912a1d7a878c1f303f6019479a4ec39d8608920ccc1ab05fd03e607c8198a1df021430581f8a1db1b7418050dd8c0e1cea78bc6791e2e19d286ac6090cf94336761822085b71f1c3e5878d0fda0b6a828c7c320a1430e1d683c8a17b19543b34ff38ca23fca85dc1ff0f8142be27e84b6a157144428184b6837f080413d8238822b04540df42c786b20b1c11c42358e82220c05b85630bc208d2853c3a904fa0f2281bc3ad206d428631c8676827f134c032813e9df70de477d50938bee1ce2832c4970daa1a7c6a25061825a0b3a82fc55f2179416e289850d099d415e14d82fca0a322343a64045808a08da823c12703e1410635c82d0a07b126c28c4c618ede318281cc60d03ed40de14583c89ee701947b9503380ca0722175d09105d540ae1fd85f0a02307ec0f9900b80ca3e9a116c065045921e636e88828d2f21e434b40698ac60edc0345009870e3eca801c6090e753fce3148ff49fdb191c33a4fe78d6203f416a4fdf8bc21bf27eec6c50c8e1d7a63ec77718f93f5e30e87529fa30c0408881749f9b181c2104fcb8d56304a7dec63910d1066e357819b05a93c0631d823a8e2b02dc32887149c131c847044bad8c7242a23b6c163175908d67808f628333066416a406980d208d43b64fbb86a608fa7dcc03102e93ece31b8f649f57183439d4fa9822e134a7d1c4ff0a1e118a7ccc6090ced3e5613f8201076a19643d08d130bca3c527c9c4fd212d3e4631d8fa49f131d1c1028362833f0e0c0cf86af05a13c2678490d08a7f018404340ab815614fa7c2c29f059d3dfe34f82d29ef71abc300873a9e2f18241474f098c120a240c98eff20fe3e9a77fc60905123be60c981f2981b1244606424f8686093c1734eeda19a3b0e3f587be9ccb12148244d63839607da6afc7cb0f8a1f343f688150a2d175e05c85d6838f06747d2406b80d6071a6adc6b905a5355e27e815099e314dc6784d4d891e26226a4c01f01992176309823880d3072c42e80690bad08d611a885d00d605821f3c3e7083134861ac834b06be34826a2c29f0d15069616882d3009606926a0c6af0e7534fe14e802484af3dc41d082569a7b221c3a6453f8a7e054269bc6590cf533a63768ce89a4b106402184209a27099468982689a433c347f983629a3f011c4644d1b8c1619da689c06903913436303867a9a130ed47984d0587a21062680c10502a933f61b18f0d040a1682162c383058933de77883be99e701241fc4cf187ca116a162c239058a0d8a3b6c563076e1db2674c6e70b41338e1028ff499bb15440ad4cd9872e056a669c53f19a5335e1c480ab0479334e1c480ab025e0542668c65904fe19da42ac289032621541674ccf840a186a63fc77d18fd11a60238468999b0414665c55102b1332607e84ba998f16843708cc383820bfa370c6d70dc21682660c6070e7132f632986570b4126761d4899c9977174c8084cb186ea4282656c36f214d329e0e98f7a829f0ffc0a748238806208a07fc6b101fd327e2e78fd681cf169c0734c9d8922430a03bc02b00ed326e29e90dc831700dc0c5489180722242643c05d1fbd300613d8c0097730dd45dc4869870e21a2415c379105532162028fd0894f00e42534c4b86ee42aa60cc5bf20a1305e3878ec2841b171c10644ab809e12aa60ac3812175304e2a090d4982307a482f4699882a1a62607c04f1f6530061da865d03723c525dcc52d21d912c629684b121d903fe14d80ff19792ede0da8faa976b1b5c3708632970b156c1d9876896ff14cc243857293fb1ac425c40318cb202da003c08b0062001a4cec2851e120f224c6c3af20c92626213852509f525be27e8507127f1ac4849487582220ec417e48698d561d4a42ac3590692064c11c482b8a5e05223e9c6db0e691eae3218f648f430ed432c87668f3f15543b487650722191c83d815a8f3b0cf439c47918db23f9a38ac3b70ac602dc3b486551fcd175e1db90368a2f0e4c13881ff077e0d1416dc2db04a510060328f7e82af155479f8156841b01347dc413f8bca0722073c5d10e0617c2037cf91035d015638d85f0804f009c6498d53027e267403e8d1b041a00141aa806506be018413180e700aa354c49f806f00f62ad2037c7dd0b56102403740e780f62ab202ac20d000a0d54032835f00c2098c6a986611a3625bc02a81e915590156002806106aa01941af826312de039c02a4233826607ca106cd530f5604fe004803d000901be4fe8d1e80ab)) (q (ReplayFast.packedGroup 6 0x86c02183f509e20fcc2e381d90a6237ac3a8873b0e963072912c0650082074404352238cd63742910c5c72411487e41a87c31771487624380b30cce379c390840f20b1486e10d8acea4330cbc7a245f18ba617c27d7c7291f5d01be2e9806e82ab0e5c1b38293077e055440a50f38aae0e8c7b8864d0f9a43ca84fc3870a6a427a88ac2cb22292f0e15a84a51785485e11784aaa42b385c0c84f2180763c8275ece6d1d7a389e15d8e26a4273a9c2028d8ea4231564841520f8a621d8c25a520da3e63e3a790cf2107c5482e2998fd90ae5193e1c087528bab175432752098a623bca903c33b21b9481677d8fe102b1480e14d831b1ffd48063bc8a8aa3ff18dc89a51fd87023eca8f4c3b50ecd235629191e90a3a2a0446a8637226a2a1c28d90b70f0229e2316c62d1fe947ee061907aa3f30dc40a350a1851642827d5c33d1f553bfe1998efea3330e2c8cc4d01873a3402406c325101903e619880f881ff0e1407f47ef86be009c30e834d0479145e3f78516898f0e9426344b186ea12c28e3d1c70f8d3f9e37184cc98370dd40a447a798361e9c2114a2f866a3f9a14ec4df09ca28ba077c0ef053947de2e383f8a3eb15242a58aa8a39b473454851f38026002405651f180920fd2679c45919e547be105861aa3db143c28084b88037006c00680b0a3c705fc8f141c7870608e40e3823ca3d715043ac51e98a42148c54448d58a46147c53e46a5853e1a92240c8d50902233a8f3c04907ed47961b58148a3c7060c11c51e18b8a191214ec4990539477e28f851d168d477608c9056a3b73d2c1f8878b0b8e0b528ecd1b51649475e2de83f6a3ab2b7c57b827116650b1e1c182c6a3a718c431b83f8a3a305fc0c081f6a38705fc8e151cf916609c4456505d8b1a166c3224c318b8a417214ec29d186124562c28914a39b2b8c6668aee8d4b1a947d051cb86a23e828e4c00b0012032a67ec38319f92e5e29085230a3a2e5a8e3c7bb0291471631090508f4f1e9c1fc51c3830207c28e0c7bb177146fe2e183f099e7170c67951bd87661b9c8ae51bb92ca00128dcc0050a312e1e1b5836906da2e1a8dbc041010d46b6020853e9e6f1d0c14d8f36a357171c35c4c5fa35a2a5a62dd1ab18be139c62d51b595d209c456851b3999a2c3a8d4d1a9156534fe7868d3f06c53be61988ef8a363139c5af504182fe061482051af80ce018409a50418b3e163482051ad951e09c454851ab89c2136462e4d5ba1ee356a8d4caad04e22aaa37cc59d0b261be28d3d091234b3f846664155874204e40aa51198d3a44628d1c59d0b161afa89ac5392269084609b80e9042242428d0c5391eda1d523ffc0e9057a4242126c693223505563e287ff1016055412682e485db0d8c1768262a2d3172435d4c9d8a763272704c7251c1103568b480d50b41467e2e281a8978b2f3c5e2830b17ad066e199819a846b0edc09d8743071a08d240cc3931031467600580090199035606a801f0195466e1528362a33318fc8cbc6a70ea5465615a82b31c45464e19083c8a3231a1c152518f85260ba61ce82e8a24f0cf439d506f86e214a483750f98a7212d2859c5c10d812036086912685531ac47ff414b826e0aa4406814a81570e24055506b82661ce21cfc39f21f112f6346911a834341ac85986c3181e068425e518d870245361d3914ca3170a4c88d518987023022160c36705811fb615087eca30f1b14398517f8daa45fa8c2c6d5092e13328c1c68d0e61460636a86df213545fe36f8632a2fb0914172517b8f8e45e60ff836f0f19335e31d8cd6a2ef0dcc3a651758b0a17148785173825a05423f6c327176d094e2b2851883331f1c3e5878d0fda0a440cc8252a2e30c2c67b516f832e08ea40cc30b103145b60cb81f2a2d70cf430481f8a2370dc488d50178b8e405a88dd11b212145a600e80170195033e00d8015019d3f3e36d8fcea0e70e6c839516787360a4c3e05165875a450285cc37121223c6c85c51638d121264152516186760f228afc639222e1d4a8aec2a305fd0afe14982be84f709ec0da83af1e29090639c82410e75456e00d800d015d45661be8f2ca1f3153c87c51578d8a134a3d5c38b0f553c167829090832b065403f81faa2ab05fc0c081f2a2a7065c36051518dc61ce287fd0ff14a1453e0f08134a29b0c8c1e44c098a72302288dc0e92235452e0678160a21318dc3a84c9b87a20f4c8848c9aa293007400780aca27714f489d5147869616ca1a1c1f3068607e2161c1870585451634086f49e5b0ea41408f2ca287187485b514186720f2289fc28d066e430a89ec3810ea944ee31e91398d4e1d4218fc3a7063e0f2289bc6a90e7544d63548750901b0acc155880d04410aa61b782a8a2671a0486f86f4a25f0e942ab8281075206d418f912f0f9a22541e4834906960bfc7ee8264a26318340fc512f863e0a041d285571162056405c8101225344a44c6512d8c8e19da895c265064a44a61ac8bb6a24f0a845db42118f721ef440587fd04210aa63dc87bf10161fac15443438082434a154c34305520882892c239008e448e2df81a6a04b0a8c34e8fa084b3096481251218dc60464269511f8cde1ce240fd1010a1e3dda40cc819103d42e607490b8903320641df511d8d5a1cea848c3710a5203a40a34ccd873a333230bc04f0c2d0af63de87fd0579) (ReplayFast.packedGroup 6 0x6b430785db018a27ec68f822f035e40bc33c41af80ce12ca062c0010a2a140c06284ab08ba19b423141ad80ce00040d68617096506b6281851113f903161b08515069e140c31d84610ce608f2039cd51136a019e000804100ce448c30b88911aa1019e1fd80c500e6019c03ac0551e9501ce062806700e60314693835706c2018403282631a96331468380751a3a091c6a88aeb0bb611ac6ac40c586ae01cc030806300ca00643a383610e8a0d740bf8cc51a0e33ac03a8d510b7e19cc2d082631a3a177412383071ac20b8c571407580e6018c67580651a0e00041ab835d00ea0c2416e82fd156101d61fd85030a22224469790351ebe240a039c3fb000246da033cd3b07fa352a02ac0010a2a140c4b8921708c1000602a800103a606b464a840f1aa1015600081cf03a606c46978d5100ce172402a8d5c80cf019c00081d31aa207340e781b100e62e046ac40738e8e1d147cb8d1d1a5e0d3c1ab83c9077a231a033cd3b036200040e781d31a4e17946978d511ac21c4482c40558e3a4162000cd07035a000464a40038e8a1d04039400180ce034c42f87e3060a000c2e9800103be1d143a08055035e031406e405580aa0b5c119805905be01d438d8d4285bf174c2f642d78e8a1d040d7c2cb22d21bfc207887280ab1d143a08055018a0b2c8b486ff081e17ca02ac5d30e8a1d0402a82cb0e6e45a202ac5d3035e2df46ae83fb00a906be0d783fb197635520d7c5cb06c20d3c2818511206a114425c823d035d078e6ae87031ac103768298d4a80cf000c2078066818b169c6ae40678006000403381e3005e0372033c0590006019c0628867060a01d40f1c0671a75031611980c481bb16a43a28741059617243609169093a1bfc1f08f190be1019e00081df1a3a019c06e40e78bde1bec7f540dd80b23f4c6ac40678006000469385e11f821d143a08cc51ac23f246758067060a219c07385f31aba1bfc039c2cb22d1019e0338059207601cc655802b011e037466f41af8592303a001c00103ce3542000c0011aa217ec0bf85bf03c606c46978003035a1d1c3a28d270b4234ec01784b30e8a1d0c16f82d7035e347216fcd071ac201e43f183051fd50b5e37981190de906c60d68c94835f0d3c1ab860d079221ba000c1ad192a000469d81b1080e16a40178d070be2219c18281ae83631c8c6974001835a325469381ad0bd207e469787410002341c6aa80590462245433884591a9632ac206872300523f142f940019a0e00042078cba835f103c7f540018002219a001c0031a5d015e21e83de800706bc0f18d51035e000c16b87110ba206c414480570bda15dc68382df00f21f84428875d0d9d015e388885f10ca219c0698809060a01e4672805705c20c5403a82a7181e340a16bc0030ba206bc0d886c503c60d741ab82fd05120a3416b8ce51a2a015c170866b0cca342c688840d09ae16942f7873310ce0b34182900119a90b5e02c840f110106c60f181ad192e32346448fc901a6217c3f0885105be1c442e985ed0aee1b42000c305081e000203ac4072035000e0d781e306ba0d5c17e81ad136e349c2598d830e8a1d0c6758003192e323464c8c9105ba1bd42d486ff0361000e6758d0705ba000c0d98d5080071d143a187e10fc60b5c182800300ea130401786fd1a8d26de68389b70bc235824dbc1ad1b0606bc0f1835d06ae0bf42f389b705ba33aa4dbc50b0a22133c2e6901901a6217c0f187430dee1bfc0d68d511ab23d4c4dac40f192906be0d681f90bf606ba26bc7410e861c346238c530ee631520d7c17f06ba0d5c17e81ad03f216fc0d787470e8a349c2d0835d06ae0bf425989b50c1a34bc683850b0a22135c675874305ba27144db89bf0d8e35824dac50b0a22135c1ae835705fa1d0c4da8a0114221b3469a8d1705ba33ba259cd3b080a32520d7c7470e8a142c3a185dd0dfa43a42d041ad83a207840f281ad035e049c259835d06ae0bf41fd804106c21d1428587430a22133c44886fd0b960fd42f082651a5e34746838ceb1ab20b741248409184e352c24384df18511cde37f85ec8967049c0d781ad03ca07440f4850b0a22135c6d8835d06ae0bf41fd8891206a34bc6838ceb1ac21c3c16e84c50f6a313466f84b30e6d1c3e38787271a6922462018d3a835f07a46a841ad83d207440f081e5035e348c44880d31a62343c0d6812719d906b63a3874300be37e416e8fd30b9a06b460e8d64835f224406981e503c207443a3874319ce049c67f85d319d6017c6fc8fc9035e3f4c6998d35048637aa67fc1d11a0d339e67f80d31a3206cc0938ce69123217c0f281d103d222446a84e77824e0bf26f5c5e10cbd349e3a3874502fe0f442e585a0983b090c32f4891912230746d88e771ef2349a6d8c5d31a0d30763a3874502fe0f442e585a10bc239dc69a870f0be522466978d590e4e3d4a119c5a90b4e350a0ecc4870cce02cc6f3921d090e02cc6b884870166199c331866b0912076460e8de90b4a02cc6f580610466372c2e985ef10c220dc6f08891025a36c26f5c061046637aa645cc8b04e536a610d8f8684673d2c11984f0983b076424380b32446198c6d48c1d1bd137ae2018de0983b16946e585d31f82034c42f87210bd9076624484870166488c333866303b248946f4921b1b8d07669128065080637a46e38de10e42)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c35d4035892242bc841402f856600dc0c880710b623b1c2d58eda8057114c76d4029896e423425c40038b6236a2000c0291a96000400186170b9600ac165802f006a3d2c22880c500a900d6001802b005e000430b82cb08220152017c02f006a00040018617005639943a087430d622fd45fe877117f500be01a802b0002000c30b80670e821d0c81a86b1005d00d600184870069015639287211a6100d62448f4a805f31dc63d877118f100ae00080030b96140c288802b036212e4017402b800600ac017ce65206900ae00080030c2e0d3c1ae8ffe8053000c69380290bc200bc2f4805508f200046aa89710cf500a6014802b005e17a400180010c2e142c2888f4d00e61c3c2668bf0805300ac01480030b96000428185111ebe00d2039c0291ac213140938cea8057000c8248055000200ac255402f8052000c01784151aa100be02a8003000212ac7a5802b8c763552014c0550006172c00080290362325401780031a4e173403380011aaa354466f89710bb6177c0158d1d1ab204c4683402f992a000400185cb005206c430b82cb00aa11e469385cd0956083c1e880670e8e1d146aa8d5d19be25c42d3802b1a3a00bc06e8d0710c6219c7cb87f5060a356413a899700ee090c6628ceb05de070a014cc9500e6000400184ab041e349c2e583d100ce1d1c3a280290bbe3e5c2f28d511a3a34bc6ac8d610e220f847a9402980e6000400184ab041e349c0148d511a3a341c2ed805901063562014c07300aa000c69385cd00ce00046aa89fb195634746978d07005221fc02c8881049235842f08d5880e70154001800112e2355202ac61d00aa01cc001861d00aa11e469385db0cf1015603c8479000601d402a84151929015623c80030c3a349c02a85e10ce9015e26786f680ab000c23c80552092015c00092170c2e3d340518b4d087232aa051c70f035e35a203cc61d08f2000c693806d00f201d42fc842080f300040018d2700ce01cc2fc8ab480af000c2e5804f0002140c2888906806b06c425c402f8ba6039a001c03500da000c23c81ad00ce000469d802f083a015c6aa89fb195610dc5ef40579a7600bc0018479006a01b420e81ad00ce000421a8bde805f00d469d802f000611e40d6806702fe16fc0a78d550b5e10d41ef882510da015c1078ff103ae356202bcd3b0006053c6aa8435006a00bc03385af07be208406985bf079600043a3874502fe418c46480110b4217742ef81cf1ac2341c6ae8079059634ba01ac00308f206b4033874706c21d141a7817f006a16fc69d8c951822015c0a78d55047a10d40eb8d59060e117405141d78e8e1d142ed85a10e821d0c26b414f9a7616fc0018479035a019c00087470e8a1d043a1817f13f619846558d59086e135c2d085dd0bf2245c6b04057806a3254608820f1a7616fc0018479035a019c000823108d2355465585af086a015c412886d1fe219a46ac4035800611e40008c951aa2010401a8cab131e01946d8814e806b00d4020800308f206b4000822f2216263a0a7c003029e34ea051c46b198900d60018d51006a01ce23c867c806b34ec0018479035a019c00089fb0a2a32ac1078035086e24ac41288370f5221840518cc500e6075c8098d5880e736c40a74003800601cc6a841cf8b9a176c2ee85df1ab2358468386110cfe05e43c34131849221fa001cd3b0006352c11980670002140c28881311ab234bc39385f310c220dc4098cdf209a357425a84a117c60d3c1ab87410e8619ac164413183c6073c2d28067192a3574098883710c21c6c2f585d11b623f946b04233800617a46a581cf00ce01b411981e31aba140c3a08511083e12d416f42339ab201b42f4806700020d3c1ab8d2f083e19ac1198d1c8593122418a40039a9615dc00141e380021d143a082e0800716b42e781cf0b4a019c69d8d1d192a17bc164883710c232ec2f58d070dfe0b5c00181e28593019c0008057195608bc88a86c31aba0b242538cde8bdf00bc2e785a500ce00041a7835d1ef2218441b8057175e32ac218822f0166415436145ad839e169403380011a7634742f78d2f0e4e327c430883710ee015c4098cab19be08bc82686c31aba0a9c25085ac8bdf073c0338f5f0262357441b871b10c2327a2bbcd4b039e17a430e826f225904c669d80671ebe3574253813119bd073e69d8d55000219b46a886711a3a198c6ac8577192a30c410785c50082069c033834f06ae1d043a1901310c61fd44cb8cc5235a122404d81ce8aef19b46a880670aee404c3318d588aef019c80e45158e8e1d048f041af8dfe06bc38680031a61135e4f98a21143a181c3b78a1a88bb01840208fa502c63e7a183cc6d14260c1a118c7470e821714118864487c3336c431407380ce00040bf85bf00e50c561e481ce80e71d1c3a287410e8601cc30385f90b42256c4b0876f12a90c1e2fc85a085e3181c20c4057806a015a171c6071a090b862e4904d059642ac36042df89421d2c63941cf97ee073a16bc7450e86179417886f4839f073c5ee423387920ef45ea41df97d612245fc41cf97ae1dc45ed41b1809640320d7c7090e02359a039cbeb128e2fa42d0876f0bee2f9a033c3fb00ce01cc7a584b280e7019c1fd8073206a12ca0d6c0010a2a140c22e89fb08b501ce0d680730002012c07e9122835b01cc2df83fb0002) (ReplayFast.packedGroup 6 0x3a9c3928055005608bc1e88ea7004619cc748803507f6006400880870bb207a4735802d1c9e049471582b30632201c3ed818b043619b4764402d87a239fc16e805f062e20140698fd30cce3b2a015c03500460fec00c801107a200ac7638087005a07ac0f081d5046639ac73f872710b238ac0928e4f03660b747be402d806a01541e887dd005634ec0168077006a00b426f84e509d627644e9805913c500b601583d1005a39ac00883fb0032008c01a80871d8e0cdc119872710b20a7203bc1ad13b90166051808313de00ce3b889e8805b0f440158ec7002200641fd8023006a01543ee808703a239fc2e981e5046634ec01681ad024e04b44ee8e4f1c56137c3da402d87a200ac1fd80351d8e008c0088019010e3a440e88e7f04ee38340b380768057100c0158e6f00b2100c01a802307f6162c00c8011010e48940f0802d0352231c74f8e831d62059c01983a9024e394c82b82dd118100ce00c801f0196384412388b6805b100c74f8e83005a059c03b8e11048e22dc017c3a91f1900b620180591d6235441e887dd00aa00d401181ad024e04b44ee8e5309be13ac16e89d9050e44844d9402b8806008c1fd80591d6200bc741801100aa100474f85b7003e00b4019820f043600ac058403388063ac402987d70f5e049c0968e531c620acc803402d80460fec00884011d3e00d46f38219005a00ca02cc133004500be0d5803b0b6e061c01a802307f600640088309005e1f5c3ec8809105201641f181e703e6021a0f3c4310806008c1fd80190022007c04381e71db610f46f382890161079e338805480b3100c27484a3062e38c416e81251ca500be2018055004600bc0968e3080ab01540f3840307fa3b4a02ac03500460b241fe805903d207740f780551d023abc1fe8127025a1c947288e2f05ba01c470b8316859301641e88035004607a40ee81ef00aa39fc75382c907a2049c0968e4f1e5638aa164c3d1004607bc0ee8e7f03d2015401a83d10aea3a9c093812d1c9e38ac16e803705664854189429d825a38aa117c02303de016201ac02307f600640088087004604cc01a41e387a20f54624403583c6008c1e8822f04663a9c6958d2f024e06b40968e25094600d427184df0c12293a01ac03509d61824143403587a228cc01a8a40850f0f445278a4509ca00d451b423387a23ac42018ea6845f0f4439283bd045e08cc13cce9f08063a42119c3fb002207842008233080639bc7418127025a394c71882dd005e0acc7f4423387a239ac7638e7f024e04b472780751c5508be33981e907a23a4472f81271c9204b471080d700e20acc233900483c7008c0f1840307fa3b4c02c81ed03de3a741de8eae83c7008c1fd80190022021c0f383d103da07bc0f183bd1d21079e1e88ec708123b120f1c3d11d4d076e29a81cf8ab215ca0d7c21b00a501de00c8d4880eb06cc40e8f8080b3008c1fd80190022021a02ac3d1111239b2016c7d50fea09e2011c023080a0f44073807707f6164c2c5866d0ce6199c7648e911d960154909802d035e183a016c3d103b6079c73f8e6b00b200b42d8821b12d23f4a02ac05500ee073c1fd8725035e293c03a848a835f01541e8802301ce073c304895b0466254202ac3d1004601dc073866d039e12cc02a92130e4a078c0418609129213944a84055804610141e8807701ce199c76586731d2219b40e784b307aa0154041872d0e5e08bc26684fd0ea101561e884051d9218441fd85930b16167430781e303b6079c38b8e7f1cd63b3402c821b00aa1f7c7e940e7881e1014763402380ee073c1e884b307f6164c2c583d307aa008c07381af0cda183c0f184eb09c613a43928a411466363c19b853913ba210c3bb834d14b208c62af851883c70f4c1ea8a4f09be13945228a370a72210c85b834d13c614643bc855f14c9039e011808300ee073c2c5801107aa08bc0d7866d0ce618240738869034e1cbc3948d811b1e133427e8843216e0e2c6cd8d8704362ec20d7c3d103c5039e0e78023010608bc03b83d50cda182443487510c9e13f426681af0e5a363c5e284e51291020e3548230804701dc0e7808301ce293c1438a5901460f44011866703c5008e5208023003202dc7da8937137604840828d7e850f073c04180e7149e295403b83d11b26100c6cc866d0cce366c6ce874b0eba367c3948da081cf073c0418a550efa27740e787251b1e0cdc4a840838106039c275895481cf020c073823384661dc44b042338146137c4a640e792b6020e03b81cf07f6122c07380758b1616741e883d509ca13ac51b80750105039e30484df067a139439c873b11ee18242c9858b003200443bf877104660a340fd81f901ce292c51e91510d623cd48ac81a881cf162c00880e722ca0dec0d4423393de1b6c4ec423187a20f5487c422f853a290426d8a328147157c05141e39b26075e2018d98839f01dc1e884b3039e324c0d641cf80ee0f442598cb7035b0f4c1ea81ac83870a348a041b1850619da0d7c3d51fcd06b62b8856f0a3101de03b83d1029d06362038d96829f364c1fe8d9680ef101403b413186364772073c37d050e459206ec27f19e903161bd921881470f5401f40838a6e444203cc3d10c1a021420f407787a2102c76240758d7603f479740738ab62dfa033cc870afa189202ac5b110d61f6c311818d0e92)) (q (ReplayFast.packedGroup 6 0x424439f848f1c7911261a38c090b3e0084402849b0a6a210c1aa87410b3600742b78519089210ba402c181061212fc0b988bd0616230a25fc119097d1fd621390148fc71aa477947e18abe3f3a3efc13b0e820e3478647dd85663fa47c047d78ab643123eac7af13ca1dec4ef47af8efe1e0452d47a98db21b4c25391348f230c2c8c747878c4e1e1c79d84fd0a12210c1a5861a8f0f0d1c1a988430eb3140430d47578b163d5a39bc6eb0dc11c8e185918a8e3b2dc45ba86c916351c6e134856304c5053e073814e8e2b101c2ed8418815f07cc49e401380260024057471183a23d2c517470f8e7a149c407470d8d9e1ee2316c2090c591c267b8827119ed197636c865d23d11c0e2dd8f288e0318943b446fb8dd61b9420346f987b210fa370c55f0ec91b461c387548d9f1f147b846c38ab614d43b486251e751a8e8fd8f7081031774343840680fb020403e80248c8b1d5427e85050ed23c342bb46338b1e0c7414d85910b0a142a312c5e11086184c20e46238dba2e12308cf83095e1b022f8c6070e6117be604913506920d1c7ae87670caa129a003cefb000e20aa2f4c559204517460248cf307f2171c3ac45cd8c2a024c2174011802233f22dbc0111a7d16b600891a08b4f004488c411b8022046a2d0c01122fd16760089180823b004408e4599802234822c9c0110e29162e0088ce88afb004484e457780221e422bac0111769158e0088c708a2b004484d450b8022331a281c0111979135e00886e081f7004407d44b380224392253c01121c11206008863288d30044351446780223e7222ec0111ed9114e0088756883b00447b1440780221682012c01100490f562af86db0ec9069e02081a687a3010c1f9431f8ba61ed202bc50b0e86144402b43138e8a140c3a085110d761af42e384b685e314fc08342e398162e340508c4280df177c0ee903280bb094402e806e850345e440b426184c2197a0f2c5dd0de5023e2c286f280ef004411e8239011e3d0a02ac35906960b3a008c05511d201dc02a88e9080e004414089ef00ee0792140c0110eb6015422e88e8845f156c3b2412b87663cea03cc3ad045d00ce7028e7b04a23a9200fc28d063d0066146833921450046455816d051a05cc09583ad0022006403c846911d100660b9803311d1004600c8593003e04ac1d38f3502e60cdc008831321de122a095c12b05020e048a04281825601e41e8412b866e05cc47483c9070200ce03b8452803f0cdc1d482810066006400f8f230696059c6474113875a1d9a011c12b09a50046171802302e623a403b801123fa119a008c17311d20b8c240801105c605cc474802300ee28443ba8a070c12251a008c2e300320044178828d010e044c4a343d182e623a403b846885c7006400883d105c61074178828d131d0b8e0b982e311d201dc30584d712c10bc6019867a835b0d841ea403383ca12cc0d6803300ee1de417884a6896706b4259877111ed12ce25981ad07023d1419d833709af1dd44aa41ad80ee23f2019c03300ee06b42538567091601e44a1877912c112ce03b85990b26197a253c4a713de1dd44f144a78ef21e04532445d918e101e3bc88fc835b01dc2cc85930cbe06b433190b70a720e043278f4506760cb48d141ad80ee101c22e81ac886f0cec7a244078066159c24541ad92c21dc44ad403380ee06b42428663086e101c0194437a1520c4a203c07723fa11a20d6c077035a10dc20382e300ee06b4234c02308cf282c3b88a1088bb10dc03c8406806700cc535877f13dd00ce3bc803288a7101c21bc7750ef629aa203ca650ee2297a1efcc3b0ed10f56000823884ef0dd410e8148845f0e041e4402f84fa00ba0c6c37b07a9062e194827682270f44762818d1da501de03b8113031642a431c838d1f661504008801f0162054407a822e8317062c1ef42d7876a0b5a089c3df0776159c0ba8883080e044c08886f8886b0edc13542f187a2008c17889c688230d2c86144078032007c2b183b70062452a1f0d04705f90f7e46383df11ee0e0489f88aa87bf01dc3bd88f087ab0cbc1e443d39ee2109c061847d20f50d5e31b90a886330e2c31c8752862b0e2c83e422f9826468c07b822e86271eac64d41ad8a7a06b2183c0b122e50c1613882ef83fe095e061825685c314e416fc639216d0b5e32c826885970eb413542c9871a054214ec53d18f90a1e1c382d284ef0a6c1d990ec84670a4c18686cb05d108be1e883d50a7212da0f3c13321b9079602a88e880ef01dc03c88aa83c7188465841d18d6233220c5c7810efe297a02ac16f00aa05cc463405580ee0154305860712aa01dc244818b00b20154305877d12b5062e03b848900aa182c30381d10a6a423c0d6818b0ae6150c2ac81e312221ddc48541e3826e258439f8777145229144bd8a1b146e123c5dc87c3131107460e88a650efa29aa0e8c7730eee297a0c5c07707a212240c5841a835b0f4c1e890ca834f07a40d3418b825a078a051c27d1e3d015602a80768107156426640778046233a02cc535206101561e88489083100b6360873a8057156426740238056008c01683fb00320044043860911e100d67508e5f043e3742016c02d00aa00ac117858b0046164c339803507f61bfc307866d0cce07a40ee87251cc639f47458eb31d6a086c0d78249191500b6015822f07a2) (ReplayFast.packedGroup 6 0x93a154c3350551247619491508b330d842cc49178abe1bec3b447018abe0e041d68700922b0a8c34547018e023d9a489c20119ad21461c588509223060c0c28743075a0d8a486c3b506c523fe1b4836b11fd24261cb91711999241e362879092071a3439148c986160a4c16048518c72478a3d3c18103062322321c30b09610eae007801d015a444c1448642847f0e2c0c1817f0c7208fc8548850804314d442186710cde3ecc474800f002e008400e86b723a6240c09980590f4e053c1d58a029207003c00b8021030a05fc00e82cf025a1e9c8e8814f128923de331867104cd23a684f815491c30dac29681469197106c528488191022662464c3b5120d22ae0c2817f07060b3a440c41b11d2269a20dc8ab0836055419a817f030a220436d826b068e0b3c09184d2916f08fc33882368837106c455c8f30efa23b220dc88100e622dc1aa83470ab605543a1859b0b1a003c0c2817f003a10bc4648335145e0b3c1fc812d083622aa464c1550042167c0bf8571145e40f245bc8810fae008400b855b077605543a1859b0b3e05fc00e8f3b00e6444c2178a2f093622dc46485710cd646e2464c58d02aa16542cf81850ae61414008905d051e19f430388aa916f22042ad8f3b02aa1634007807302fe28bc1fc81811dfe0014304866b083222ae47088db09b6232a440c8f30ee623e210ac137102a205c40587bb042a306a412c82514ce1df453048258eee1dcc52d4821867a20821bfc0fd208102c613883be813704f4464400581360cc4412837f013602c400248738ef223e21f0c3b3118102c645c858d001e167c00e8325067a04a40978163117a1aec35f88ed062622841c685410466054447083e10161001645c800511860dfc04d83090b1a003c2cf801d015a2274192833d117a1aec47688b7072621cc119880711c223442ac88aa86ff0dfc440816911c9220647b8781110123de47b88ec86ff220447b809b06120c94198812f06fe23b247ec53d22110dfe481890d18260dfc3c089a686ff0dfc47e8781126923f6149823311fa1e0448448fd849a23f429c84b909221e0451f490d82de22e445e88a1113a0a4c119824d11c2482446d490b84e212c2483c65904c9240e3be88f291fb1e0451848f7867a026a478c77113c923a63bf89aa919f1dfc3bc8a6691931d0c1db8f0c918f26c44cc89df02d22484119921113a91ebe3d78a4d0efa29421f0c5950b3e3274248845709a6157c37a409b830206140bf91c31042220404d83e1076623b4460c77711f1026e476809b116f1e04472409b91da22f41878393115a049c0bf816f10e6452444e809b020a23842ac88ab11122342455c8ad09621ddc8e790c511f122262ac8b7e9103001446143ab8eee2832164c54105910dfe3c089b88137391471c82191b75001604d832d000a229a057ca5b016a2932002d1c3013605fc0028347030a418204dc3ab000a0eb44ae809b06fe0eac057437f875600141d6895d02aa0eac1bf809a8757220404d83ab0ede23b2440c005075a23e21d5c3391041026e00283ab114200141d688f9013605cc476877511c9026e4408005074e05b445c88bd000a0e4447988ad2312026c46d4881800a0ea445947198f8241c204dc29302720dbc39f81ff10161ee4848889c800b05cc04d80050e861c6405a8a4d10ef1dbc52b4719800a026c0b987410e860f165338a5b0eea294205ac77b0ee2298204dc005016a0ce404d81550e821d0c4ab895d06ff1dc44a740b5800a0d3c1e4409b800a0d3c04d40af8ede254a002c00f0306005c0c2801d015e0e043ef8363004e001430e8f65016902be0578183002e06141e28718815f22241bf80af12fa21dc440897690ef182443b40af830205fc05748818ef605cc4ba437f86fe220243bc607001e005c043471986c604ec8a4800486ff0dfc1bd887722921c6441088a68e3316342cf817f0d76224445588b704361c646e248b78c3a05fc38c8dcc915705fc10f821d1cb61c663a5871914b52246448821f043a3982448cdc904363752444c881078a470c453488183060614412836290ef009c43b8f0c90ff399c74682191bb921de45383c5104223cc0b988e50ef623b2412c00f002e007409d80ad0009190e321838b23c520761fa84b688930df4007818302fe00741458045808a478a0aac81d02e61124479882502a921ce0b488a082ab0554461486f8d9a0ba20aac73d117205bc0b4889d11421dcc47c855b0c46431445e88b305260c2c0aa90b90202041446d87e111c121b60b7890c90cb1224686486184a22b1a42fd101029a3dda42cc293217120a62988572889305bc22447f5827215543fa44bf891215ca227d1350d52113c25d444982d222844288169089212fc40e882911392146007801d015a1eac88948299052423c4564829872e201c46884b1104b229c13788218c12455240ec33d114d201e29a8b7f090e18dc84b44bf82e6230a224c309117206040bf8449100e0d1c604892d02e62484185891d122612fc49884db124a021481c480782e60c24490830b123a244c0c2818105fa049c4034805a26a19b489b4449889222e40b98309030206140bf88c3061622f445382fd024e2012403c18102fe201630481f6889322e44028535089215cc02c8543068e302445c8fb311ae227446881390a5a109c46d88f911c2))) (q (q (ReplayFast.packedGroup 6 0x216a22dc8ef090616dc299848700e62dfc28486330c6e47fc89d845b100d16de2db88d288b7479c22d45b782d216dc2ad90c50906233431288a311b222d423d85a68bdf17bc49346978a6215cc28386a9226a483c83384b88c6718cc47d45b782d223ec45181390aae1cfc2db86338ee623d2312c395072e24622f7c98b13ea169e061862486ab0d541a6845c8907120c0b488a28a3720cc22244838a360f342f7805908f2120c46988d90aaa169c45a83b5217e1174323838d071611b444f88af238220e2312c3cd0aaa3cfc0ad45ef91f617bc312848311a5189628d85350ae614242f785570e7e04e41e783cd11a63ecc31b838d070e33c444f88bb11ba42442948e3c8bdf146c2ab873f027216de1e783cd0bde14b440887b9211e2ee445745ad82720f3c1e684fb0f9e056228dc8f50b5a236428d87d7116916b647a85b70b5917be0b7889e8b6f1dcc47d45ad82e623122cfc3b308b9146e24483cd0272167c2aa83cf0e7a203c295852f0a361c3c06185730a0e14242ad8f710f961e5423b864d143e243c42f8a3a8b4f155406183cd08f21686237883d0f9e3dc22cfc7c71ee1166e630859b0efe1e043bc8c828b3731842cd8c670eea31aa2cecb4f08fa2d6a2cdc7710ef631a22cacb2f0ef62cc22c9cb2d16e616363be8b70850f0a6c143458b840209fc11f8f99222d15f61e683cf101d15de3038485084515d631c86788a2b131472640c785761a5c0c84005800a031a286c005128d142e00285ee8a07001438044d7800a245a25fc0050f5112ce002875680fb001403e44a7800a1bea240c0050e2911a6002862488bb00143614453800a18ca03bc00500ed112600285ac883b00142d3411b800a046a20dc0050b41101e002859c823b001408e43e1800a164a1e3c0050b150f16002857c875700142bb437f800a15d2183c0050a290916002850a847f001428141bf800a135a07dc00501f5061600284b2830700142534181800a12020bfc00508d103560028856816b001422e40af800a114a04ec005083901160028406804b0014012401d86921d3c34540178c9a0bba007c4a5006e2532002c017114e001442888a7037e007400787ae803b005c453800502da1122007c017114e00144288017114e00140df800f066222ac1c1837e801f05cc0b7841b13ca227445381bf001e005c2c681810b3e05fc35d8881030a398400e81f11d1e04b48ca401d82e6003c4538017025204bc19288c71c4603a44e7400f801e06fc453400f801e05cc00b88a7000a0df48f1861d004e244411f80af0789003e00b88a7000a214400b88a7000a166c2ca858d0302167c0bf87af016a1e9c04e89e5130a1cf40b78905026e0de4007838311021aec0c289cb02d20354490830707423dc46fe8dfb0f8e09143dd878d055a3bea007c017114e0014007818302fe0074022430791ae228406188b2837f005c410418593be1a444cc4155870e1afa05ac155104a279204dc367121100860508eed1771005e0df8017030a026c1428021016a1dcc20d814310d906fe04d82851185005e00b809a830b026c0c280178306060432c83b504da005c00e80310199061604d8021050a27940df81850169026e04d828900420c1c4ab877f013a253a183c09b05120a2c4a0418582de232a05ac1bf21fd02be05780b510ed055641289df0ede27aa09ec531097d02760b7841a8137008447988ad11661cf41bb809b11861dfc3be877311ca23b447c813d0c46228446b88bd0272030c6af8f70813722cc45681ff004223cc13783c3078e027447c8911013614344508f3b0c8e095c46b409d8ee2027209ec1650835008601083c3027a05541db81691151055609e88ed00420f0c461815507c222f20aac0210786230c09e88ed118200841e1813d119e22841c888c302de22741b5826f11da0c3c1df88150f8a0ed44598f7111ad04f64538021078604f42a083470302003c0bf801d067a210c33786390c6e0c1c0fb413d91d223944618175076e21ca04ec17311c900863ef88a704de0a0c14682890756230c45688ff027a0c2413788a705060a343ef83ab051222b446188ff027a1d040078183002e00740aa83870b6e008404e4155918606040c288b906160c4445e88ed10ea05540ba413d918622cc1ca87df113a1d0425883bf11a2205440b86370f8a1eec46b8f71114204f478683871172201c84888e511b644d43ea48cf918623943eac78111d91ebe3ea87af13b506fe46788f113d5065e0cb81be92ab1de45bd47ed8e7219a43b240c98cf6184c33e40c78192031c012811b0fd9254e304828312a307e402081f285e70bdc1798362929b035c4b6446580c207b423249498dae0a8c18049478a721aa489a86310c4e1d5439883490bee3e8420349458c0244724a1c52b084e13ea22bc13b0abe124422b8c9c927b09fc7854937871a47aa49ac5bb0b721d42498c6b121ba1c423d4cfb506521b7432886550b4e1cd22f7c7a90d5217ba08ec31d023924b60008ca6904f000441341cf8a62073a040c18501011f8e29c87e292570df485345cd8b763eba2ccc3530b31113622685cc834f16fc0d341ad869e06b240dc62f19c508461ba821082970dd40a542db87360b6a28bc81b0a2d0bb61d782ec8a170ebc285411d875e0472263c139098d20661b38818924b16e48ba424f8736) (ReplayFast.packedGroup 6 0x19442548539016a111418a88fd0c3a259c65889c889530d04380843f1049111629c80b50ea110fe38083410f0223ba1dbc3410e020d1c46287810efe1de452e8a631f660edc1da8a191272264c21f847d144d10fe1a087010f021b0c5134341887e1c041a08714887f11148c48341087e1f0c26487bd107e1bbc2548793135d12a651d83eb0e02148c25484e50d1a481c50744c987d61c042918137079e0f3439f854909f510fe222918911ba0d041f59091087e26bc4348c7d0a7a287c5dc863912fd10fe1f587010a460f341e78549026e1cfc408882d212211148c483cb23fa15b43d484c9087e187443488ba89931e4c4cf4445868211141f587010a4604dc1e783cd13da1cfc2a487711022279c3dc84c910da0fac29c91ff062a27245dc896689930fac3808523079a0f3c09b88110f7213241f587010a461adc3f1899b01c647e2264c9d121221e4c4cd4481a43e10fa1a0c4450e020d042a2854b0a8e22ac49182cb12650d0631284450af215fc24083410e7a111426082cb1042142c2d389d089031bfc222875b0c4a15e42bf873d0f06225c43887010902238c26489231276462443944c98e02160466684c90ada1f2c36187950baa1f52240c701139a28ac8c484808aff0fac3808523026e0f3c1e684fb0f9e15fc165826b124627341da88a68aff0fac09b87010a460f341e784fb0f9e238c66688a28af31d6c37f83e10c0215e42bec3eb026e1c04291857d107202dc323856d0faa059c4e645798afe15e439e87831132218c2f68d4e89931c042a283cf0991189645f861386521b747da83b30f42195432886250c260112312c6010e71184e4a4915d21a201aa2f7c41d0e66180481280448b971b74858850705463edc7da86550ca2060c89c804485470a8c67044458e021dfc3bc85cb072e0e4c2228757127621e44e0444587260d042228393072a0e5c2f7891f0062260a2f7c8790dba1e84312444587d61c04291813707960f3c1e689c32242292437785450a7244d48ff8811062a187450f882d088a25fa2e5c7010ef20fac3bf85230b96184c34585ef0f2626bc84884e50f7a283c41f84a90d1a3eac4af4793a0ca21a4355833503061b7c39a45ef8b961a2c380877f0ef2184c2d3c26b076a0d1c21a86db07d61c0429186451f66169c848856d09ca1ef42f7883f0c0e460c25445a78e02268448d8981133e11f42d3468b8e021dfc3ef87568b971c043bf85cb0d1628e426c8a468d17172c3c987a88c8b1d0463e8869070e1aac27f84fd0c62189c32283ab06a21a2c3b2865503051ea638087a9145a268c26f83350d5643744fc47a98e02136427289a513fe0cd4887479387d61c042918793145a42443de84e5107e27fc254868d1f56252a3c9c8770e011bbe3808a3b09b229222e5c7010ef21dfc1f5852307960f342e58a690a7244d48ff83150c3a287c28dc97f0142146c5dc45cb8a161c043bf8a47097e27040e889ad0dde172c19e89588ddf1c0444187a112762654515856d0d85172e36289450f220f8449d41d1866a074451786b10b961cd486e873b07561c443048651103612aa28dc51b0f7d184e380861304d610d41a383b50fbe302449789911f66288c3d48a148c2728ec53491350a1a18c431385d18dbe1b54022411b840e046a222c0a1088916de1f58137079e0f342db45ad84e2190a2bbc4a910821f0c848424d85260c34126453b8ca21e1a254c3eb07960f3c07484a88a3b01fc406807b00490fae1f587008a07131476744eb840a080c83443eb87d6227a264c105199a1e4c264445b87ca15da1f5c85f0ef223ec2e883eb08b613aa240ca2509b2288a22dc881071a3ecc240820d08b60f2c245856d1d8912062af8357041a140c8c28c1321520f5435386130cc61202281c3cb06ae083469c851d0a82140c260857f104a058c450854b072e16b408084d30dde1bac29d8085206604cc0968e7f1d4e1ed4715453b8a820e34234841f0a761e1c25348a1914224ba412c9e109ce274229dc5bb0b7224da275ca691472139c26c84eb14b90fae2e883eb21b223d2275ca470fbe20821f5c5d107d613ac2e8877507d513ae0b6877913c10fae1f588ef02da13844124457948e138452e43eb88ae32741f5816d115a045c087802509d6298c3c089ec89d7124407b816d0a7604ec3a1855f0a32024c1648a5d0f02279a22bcc9d181a171c07b88af09d6297422b8a62915f327460685c701ee282450784578592115c8f848ad91f6157c84148ab876e09ac51248a79ee2261a450c4e71271227644e8a4309ce28b244ec4e109b228d2440c8e310ef136446e487392661364497486d93ae13644e8485f82da231242bc1850dbe424a428d0a91826189c05a883d8caa1cda22bc74108ae03dc16448258f02275a410ca470596279a3efc6db0abe116c52983cd218a0f544418a2b132a1894323893b0a8e030c23b8ef502b51f561e6854708d91ebe32a83d48f5311f436147a78676330228ec51d0a3e28522e8c16d0ba11d5e3bf877914d11c5647a877111f517463bf88c4841b0e342a085d10592013410683f90b8624da143c31d050d1c06473845b82e6116c46246fb9dea11b2361c3a10b4d10a621480448b6f3bec2978e3c88b716dc22d80730eee23ea07dc0fb004a0fbc25b46bb8c6e44ec73986790c671a6c11f44838092)) (q (ReplayFast.packedGroup 6 0x2c14348816b0a5e07fc7b882570f8e1eec443827722ed113e0b283ad06f60f241958abc87d71b6411742d18f8e1f243c6880322f9093e127816f01b1093e1f58aef049e0b4458243eb81b21f5c0b242c389920efa127c16501b2061c59581691542188c58c830b05260b0c541836b026e0e4c2ad908f00e62db45a4873d21722d7c298903116aa11e47b880c30aaa109c3e387cb0f921e7c3c6879510061b14127847285a30b0c06c81650c46156c86283351e122af2161cad7150603640b282c3160a0b443eb8aee85a3061c59580d902ca188c58c830b05260dac09b839304e207fc25883bf1692205440b880b0f761cf427b909123f22db45af80e3089e0162161ca83030e2cac06c81650ab6427c5b690c515de01cc5a481c18c4200820b2cb6f05862db406c908f16de0b0c5b6873f01b22b5c0c38b2b0eee0e645b5909f160a059454181c115de12dc1f582d116922c6418582930962084455e8b5f0c121aa489342d181b20b4455e43eb890e1aea168c609213e06d419381f30686254c739863103510706595827103820b4455041c182d203620b2cb6f05862db406c8ad7030e2cac3bb8b6b213e2c141cc873f02ca304c85490d9030a0d5c550868d0b8218743138b5f0bee2d2409c83eb15de195c0e08b1906160a4c28d84b70a42109c5aa45218a4a036433d886508f21be459d451b86d220b4418883510161ff43cc8cad077d070632b877716d617dc0df81c10bcd12de1418abc87d709c4168c01716a905ae0b58aa085871dcc110cb2b030f05cc06ccb6907d62db406c8b6f030e2a0c11082c316561e045b5850b0c8a172c18c8b5f160a240c58c42c387d62db411080d916de0eb416f828b063213f403c87691e7617841908c3a844f0a2c8b04221830e2a0c06c8b6f07d62db45b48ad706ea0884595878116d6142c32285cb16be2c1458c909107260c2c3dd8817077e09c47dc8aee84432da40c38a8307d62db41108b6b23fa2d245aa8cb10c3a42dc29c91b084430fac5b6838101b22dbc1d681c31579061e1f58b6d030e2eb456b418787d62db48548c130b8203645b7823515422da40b68b2b072e1e041b48b6b1f96172c3138b0516320eac18587a116aa1c2457740d996d21de459581670a362a0c1f58b6d16d21de4595877516d646245af838101b22b5c7de828b0c720c64582918d22c21a341b884b701d22c641a987bd052608e43fe82c281b32a841d2851b150604dc5b4877916560fac5b691fd16920e043ba8b6b0e7e0dd40508bb90f721efc3e287eb220e22c419d80d91e8a2bba06cc3410676016c46f81ff0176202c14880d9030e2c141498b19021646343d9826f0f1206241104187870221a4355861d05a2061c113451b96d21de40b68b2a89f7152423e8449884e3dc4061864d20f50fae5b487710efe1dec5b78b2b16d60fac2248ad687d72da43bf8b2b02ce2da43b88b6f0efe2cac3bd8b6b02da2a0c1f58b490a422a8428d8aef074213ea28dc3ad0cb20a143d08fb522c21b64369834b0302344c3048f6089f72a841bc813716aa0eb439e82431ee2030c0ff80d10f8e1e3455e87bb110e0a340e183391df60dec58282b185560ac46ff82770e99132640a87c51ee22d5225bc63905be42a429c8a83095342445af44818702458222bc28b22991126145837d087f0cec86143eb8c4232c45aa43cf8abe0d1c1a68f3b21c6135a1e6c55f092214e43a0875110861acc1a3834d09ae186479d43cb8b8e0fc21dbc7350e7219e434d85f703050d061f5834107960f3453184c90f860edc1e791fd14322ee44bc82df0a7210fa1e5c7010eea0f3c1db83cd23fa0f2a1e6c3b7075a0f3424084490ca2135a224c701079a0f3c1db83410caa1944224889c879b0f3c1db83410e020fac8fe83cd1ece13f416f90b70c3a115c50c8a27196225e222bc3b7079a12a41e78f6709fa42dc30e82df09020eb426b91fd0e02138438083eb12e6285c6588a24879b0edc1e791fd0e020f343ba83cb943e0f2c85b853908ad0f361a08a6309921f0c1db83cf23fa0d0450c84a907d61c045dc897905be0c648508539146a12dc27285f914090f2e1f587010a460f2c1e6861d0c72146a254c58f0b2e0f3c1db8183216e14e41a0843e88af1c043ba84e7147510fe38088dd09ce23ba1e7c70106820f3c3bd88ee879f10fc1db83cf0ca23d9c2af834108ae1c021e7c7010ada0f3c21fc3410e0210fc52e877514d110fe1a087010ef61dc453143cf8e0210fc2a38481076e0eec1a083eb0a4604dc1e783cd075a135c22b873d0ef6213c27d8a430f2a1f3c2be846d1272191c66684b3137912061db83410e0216142c3856d09021dd43bd84a9089229a422b843f0abe059c862893b0d862652224c381089112a6380848109ce1dd42b683b70682227451d81670abe43144508a230d862642240c7010ada161c2c283b706820fac29183cb079a12a41c08449146a12dc327861d0c7e18f44bc8481143112de1f587010a461a340bf8577135112a6380856d0ad2161c2c283b706820fac2918137079e0f3452e843f0e7a1dc42db884f14c6038c3ca846d0c8e3d9c089850709fa157c44e84b701aa12e221fca2b06821c043bd8a26876f0d0438083b7087e27843ba89ed09523cec2af84e113ad12a621f83410e0227843ba89ed139a1dec4f383eb0caa) (ReplayFast.packedGroup 6 0x21da317c62f15ed22ae08f828b06fa0b2c8618f75066e05b419688aa915b2bcc0618b5891572aec5588ac114de093455740e581ca2b0242ecaf31ee22d6241acaa50ef62a9a31fcb5916a62c5453f824d160118be5ae8f711551178e16288aa8af32a4c8488a6c805f24ac094837d04fa17b425483a90402134c02b8f510af1005649583a904fa08041be8f69005e178c827862f095217b463f84d3002a15e68c8905b06c5146e8ce851b095221c20e2c1c52116177c33b40e1824e04b403d80e10c7d158e45684d28a8f151c84042c58bc6158c41a8f34835b06b41be82c507910816102885c80a3048c09380510af122ee42187530a72437a45cc2b51c4d07e619b81f8814709f4100837d014522d630e896484631d0c11848b389fa3f62457c5891e2522b624b86f48407064c02a8f02812f080c04b47d5892e1ba448a407788ce01da051c0a30faa08e2455c0852261229e0738d769147449411e48a1913e1cea317c7450c5e06b244fc419112e108244ec5d1083a1cd23f6c7390fda1cea44bc04323ed21c613e820106fa421c051481d8d5a207242fcfa709a5008e39c8023083d2086396867c805b3ce401647ed8b9217423cfc5d10e71171611e85c5046d160601280a5012d047e2b3811f11523dd42b0863906322eb41e6868d10be16045978a79161e2ca41268afa8b031e045b18b1d150e1c8c58445618b2a071e3c0877f16ed047e08f90651f7a18942c086db0f3e071a08fc11f0f5618942af90c5086a1b6c135835310421fb43ef877f15f62b945938a971652158453c47df96162bd45ad8b65154e2a242b0c70d2121047e2c08bad0b4e466418c858b0d3621c408f8561164a2b945938a9709f62cca2b0c77915ee2d9c5ae8aa90e1a1f7a08fc58123320c6434d8871062a13fc5d6858b0b4e047c57d8ae5164e2ca453c8b330746151c32690910f72223c3af86c50ac1047e2c0919906321a6c438868d0b4e2eb43bc8b0d15162d9c391811f16411606312855f218a10d436d88970efe2c945728b27152e11f42c04897969e167457a8b5b0b022a9a239c60508e5220629d84a7008a1954370487b86e60dc45c848778512346a439c609067a19dc20387388e03182419e8472832f18d42c385850512065c38048718f5e14ec022484186663c223f6c0ab19ae04bc3f6479f8c021abc3984581884e030c3cf41c78f5e2104022419d8abe431206ec27f04020e0c06e8239038e19dc009819d0b01206e31d881b0cee17dc022486d8cf619e42fb830690bf0c6429d883d02fd216614490d490ab0e4c1ca8ae2909f13ec5ac4841840a3fca41fc38310a920e65a8847d16b920d6009823c9063129c370482d87320e4c5d348278a8e109c23e846e904b157c858411f823e3ff2410c4910abe00fa406d03504751ff662b8b8f212230e23efcb5115162c3407488e08fab011c7d2471590f61c545b147d18d0613323dec30b10b11ed66208b9301d231d231fc63f014e00923d4c54b0a8e2a723c7cae51ee22c9a3c4c20504791e1e3a18201121903ce1c48025014a03cc0a846198c322aba361c7870d863efa3c3c5910b2e3efa3c2c1f72092107a3b4c19305123bba3b3c54716b91d5e5bc84e716cd1cce27f8cf88e2b2ddc34a8b088e13186c0224641953e139c552462f8c8218bc022463f8c7e00920c3c18701a11c0632f86768df3448c30b841e8ddf025c86d842d0ba11b2624b84d08d870a947c4463f88ce40b22bcc1170c7d029605285788d7718e449e46b3885e165c2c786f48d23080413f82368d17124429b893e8d0b1a543478ba28c7f043c012463d8c7a2de43bd8b7a8c7b1dc43ba8b768c4b18943bf89548c4b2ccc3b88b308c330c2c55845ed874e464a129c44d04a5179e36287a087830f0419586848bab0f1c3d041138756195408945b7836a0c948ae45a7871630222c5c38b0c720c648cc869b0b15167e14181b9067a07ca2c1c6590f0e431427e87a10db21b4c2be81832271160641382668aff46641d5457d875647a22bcc0a9004915de6008659076a182466887670da60c1a2b6c5e50df906de0db807b22d50656304833d032915a619e86090e723c2439d8f3922a64042293cbcd17e21b245f9452386e20522290c3e10a3b180419a8d408a37004c7cf44f7890e3e4a264c3d9088112de30282830a3a43aa254c27d065a3d0216dc2c305b511ce144916c88af1824399444f850619f21a0c44f0fa1001e1a08006889f0d043c242db8682160a161c3410f1d095e1a0878882e30a2c0b8424f86fa115a110c5270d2a45da0c3c27f122505ae1bb816a82e318ec7b7416b83fe0b6a0b2c54105bd036606c8165049e2dac3eb8aef02d609bc0c38b2b0efa0e540b88b6d15ae0da411082c3150508860c38b2b02e22b5c1b4824f16d61df45b6816501b21f5c577839502d609bc12b83870ed62c1433286550ca20c4422283bf1e0a2d7a0b5c16b15ae08840b8c24f16d603643be908f16d905ae1278b6b02ca03640b58a8302e22cac3be839506d209c45b682c3846a0e34550859f16320c3c161416b849e2dac0b280d906ea05ac595877d072a09c45b68257070e1dac58286550ca20c4425883bf1692205c31b87bb088a12a212bc0d9049e2dac3be8b6d0a6a3ecc4218b490c3a00820b5c24f16d603640b28f6b015e191c5b68b55089e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f42cc826481f714dc07d44298c3a3e4a17ac2f51e9e0fb421444c9801a00240904363871e0d8a1bbc665016d0b6e02683f4854317840224189899241b448f40f18a7a18dc3a8869b1f660d1c89d853b075642f402240bf854203c484440bb83fe0dbc1bb82811162187c0c480bf01760b6a437c1ff06ea0dda41ec53b110602dc2f084449077189c31881830ba223a20bec53b122a05f2236c3a50f8a223c45891070172040486b8fdd08d911262ab844885d704141758ccc84ab095444943ef85ea11841f7842b004911b61d788cc808f0e342a090ad008d0e7e1cf883b08d91c6e1a88359053e1c6a3f4c53b0f42431427e809c8ddb14ec35d888109ae129c35091ca82fb14ec22280b50c6205f40c1456992263dc2254c83d0ad10f2629d84a91f6e1bb41e447d98132247a15fc30b057d1b6636c8f1b20dd1b66074869311911aee24888f4878f46945dc417d878e3fe20bdc17b02fa202a2a6c54d21911326292842708f6132222ec38708b916d632c87a10db2344a236c54d084e11ec23645058a6212e21f5c90f19990f0630086350cf90bb63e788388587155423d86a2853318ac2534225852621ba111c1831085064632a83ea813f1cf409c80b10c4209c40ff836d072a1f1c3e687e9110e1e3428b82250446312c14c80bf0176027c2da82c30fb206420d6c6cd0f21028e10083a905160df43a0816505be18e435d83191e8a141405181ad22b6445c17683c092431f1c3e587bb110e1e542919177087211ba140c0a1219a2ee2058c39506160a4c14080b0829714b4050814b09611c363868bb8923f14b48f242c7858e445a48dce210946391c2628e9a9233039c6c9422b84560152003c0d7000d1e1e09d83890f0d245e36d822e818f16d406344a98a7612a448ac58512290f2637383c703060f2248ac655096510461428659082124367de81a48aff14ec18a8319233215fc27e890c92273bc4058c369072a02c2488c64707a521f6585877b16111b0e1be90368aeb2d641198b1488af0e0486284fd0ba9104616b887d082106961c386ab10d20c7414d86310c4e06940df8456840b093c14583190d36162c7de83150a0a13f41c586390e8215d442c867d1fbe457c10285db06a60034361490f8f9a22541cf45d58a7617543188842921b1a6c3b28655008915de32c85771f6a3e52484ca8117722b52482d0a90a8244f42e081130309240e18c853b110602dc2f0817e91ff0c6416f853b02fe13f432a8f6682372bd47e58af2800b0c9c14181b512a600144c6811b225123ee5668bb914f10a1e355828691f3448c11d450da26a14343188627037d146e39c830105fe18242fb806a823f146c08f48f58a72439c1e648f3a28632c2478c2831f3123be32386530ebe10748c348eda2ae1d7a474c49719c1239e5548779152d23965548771154d238e55488df8eea2a9246ec2830cae43ea46dc77914f12366566877915bd235e58687711615234e5908771163d23460da81f6919f29b40508a8e8bf3195c2fc48cd836a40a44c648cb9516231e3b88a8891872d1c1268a7c916b2a243bd8a86914f2b6c3bd8adc8fd71f1431743779772028476142af86ee188439e8bb901421ee43df905110161fac15743d38a960f4a43dc6c519810cbe1c086ab10d23ef40c6832f06a206922fcc5f90cf521ce65a8a7290e32a2c0508ade8b03119c2c048398e7a250a0b8c28d02e1151e23e85468227163c08945b7875e16da416c383213106de14181b6832b0a240ca47dd8e4e1f72206c40d20b11fbe1cb882c8d770e2c35d458b9f7a162a38cc01501b10a8e36b82a28e071ca43814453875e114a10ac375042918462e386108a2f0da428b4399872a0e6457b46b5802a2b422b4c53b070e12a40bf84ff0ea618c40c184a71a89146e3bc883889530e1c0bf8754885b0a4c85d43c9870e1ad43a942c586ea04dc149871884fb09c457a411f964a11f459340e1a0ca1abc022404b885a47ba023c1a90096011c164402f970e21ec6024015823e0df4070827d07520f240b384a91e5a05b42f6833b058a00bc00a42c5875209f4100851b18fe00240098870804f009c45a87ee81c3047c070856905c218f41d681f99e6603920cbc8ad01861dec5ad4171810a182c0fc40e1823e15a417082cb0fbe047c1be816d051645841a9824f06760b2c3048873032e3ce4070808502e20b1489840e1823e15a4170816705960df42b3828b22c20cec3048739080e2164461819706a608f40ca80d106a2122c22880e1114e23165a187711681230e45e877111832bd455388bf81862d6a45ecaf71552030c5ae47df8fbe2b12102c67d0cf217dc89182050cbd22ae58e877b163d21de579877b15e9178e556864d157115a608f828b06fa22ac0b38569065a0f241a985e30f5618e47de8769158a1dd4427caf3154a213c5a645e3915618f408f8569065a0df414585ed1e12178c3efc7711585178e08f8569065a0df414585ed1e1222ac56245699156047c1be828b0bda159c2b4816505be18e418c85e3117640fc89987df117a0d4c8af88770eea2d8c2728b3e917b0f2409487328fbf2de45b38b0d1516093459045e3863218e43d5816506fa0a2c2f6833b2332458434d835322be216443985e3091515a6455863d023e0df414585ed02ce22ac0b68569158a1dc43ef48778cbe) (ReplayFast.packedGroup 6 0x23a413243c58cb21e841da827f040234241e284730b66467433b8c19047511ce13f8f1484cb06d419282650a7a081c25b4367854e159c3b3836708b70cf43048577076a1e8432c865d11e20a0c36981810cb6122c042841f181e18321b3c767067a18243d780d908b621e4034878506ce250432543678efe2bd41b3877f0ece0cf430487af08b621e403483e108e60e5428f8add05260c2c13881ff077e34b46948f8a8f0b0f84304833d010a0f9c4a087848f5f1b6c39c445b8f86036426f8b230f862b943b380850f86036426c8a97164e2ca43d7845b16491f0e30980d90ece0cf4304877f0e721b1428f8791154d0f9e24283e685df2b941778a968ecf1d9c55947af9ee21f2c3ca87e08ecf1dfc561457d86ce441228fcb1f0efe2c3a1bac65d125e15f21a8c3750a3e02840a487bf10661f0c09b8350893f1b6c2694351893e262215ec2bd23f109ae3d7826b06a20d1c3b3883b232e220240ec29303fe1f04848401d8a0e00723f0c0c3104d196e8528d371232082430485b4835343c429089250352002479a45fd866a24c2168cccd020a04e41b3809b06160a4c16843df8696344a16fc3ad07020b7c31c831909fa22ec1ef44d78a1e140440e91ec893f127c429442ba0be196c26b40fb8e86157c24887e1021e045c21580fa804717f401149138c02244a1f7c53707dd1ffe1b887fe92b70ebc86042c786b20b1a140c37505011a8e2aa86a28d2f47fc34b42bf86ce0afa086c397021924561c08f448d17130434548e98b1e2452051d1fd01451d9e36a88e88227161408942a5854e1d9a06fc0df05490b461cd82d092b30e2c8af40c7806e031a4abcb5119622d724aaccb116b111b6141846c92a731741ec8c5880471b7c0114951825e0b22468c73f16650d0607b87e280e30c944684039807205dc1a08070929f0d1c8a3410d874a0e8461740bf821a02fa4a6c0c315c9252e14990f5199910ae0a0842a9233196469b89190b7215f24a3c33b1281250e7d18f2e928325141f0493b8c6e20f2215c5370a3210ac07d493990e22d4249bc325218d24ce26e8b78925f166430d492780923e4a197c8690d561cec304866f065d001e442888b0f8a1e5c0ac87c50e7a04e40ad817b000d0b5e19a80f5036e0a0c1c282d7218a3e7c6ab48fb870e23ea466cad5119a2b3426c82cb01b1246632c867885af0b5c3d083590696082487b83aa92130dec47dc32d1e891d4e2b380d904bb138412e46af8f8a441a0e4c1c904cd1a7e4848b4688a723ec592431d8ce21d4a122c23f05360c742298245030216647fa41d78d8e2f4a08ec4530d5e1a7c08e8599030208fc7fa40e79232039c0eb48df89fe425243dc56d0e711fae4158c1b15b9158e2b184ce85db0bb40ae46fd8b12161437e460d8c1a07ea3b3c0d90d171d9c345817f023600543f588df02da21ec56e877115bd21ee43d87eb11be0e842a588cb17721ee43e28f7102b62d743b888be920713945a148c78f722ee446348df8596248a3f5c87b02da12a43f584fb0eea1e4c5ac47eb802a2a2c56f8bb90fd61ee243dc87b11ca1e4c46f8aa910f70b2c25488348d17240c3b3811b02fe249c345887b16a21dc45a7487b8f262d443ba8b4c8d170cb48fe863d0d1624bc3b88b6516b61394879887b168124be0b6801523fa18f4345892f172e0e842a588bd02b61f1c3dd888716f60de477d8adf16ce2d7427284a516861d3430384850c3a3fb40a3492fa3fa232a493c2cb0952248e0d280e492071d9c0bf8902922717dc334866f121f3fd4022490392062a6c165829d11c9240e54d91fd106906961bd81a48ecf036448183d50ecd240e45284a90ac1233656a84e715b50bbe0618b2684ef180439841479ee21f1c3dd827705dd046e570814702362334481877115ed240e57a86ab240e1a242728ae6919b046c0a382cb03a22bb43e9c4d901b11a2657a918915d9046e08d877f15c90f5619a87af0fa60f5432880e0823705fc2b3811b02e916564668ae48237051c37f811a828f2bcc3bd8594800f016c00381468b2b2bd42ca860395e61dd457b45958d6e12a457980d90657137457641a586560a34861417f834a05fc0b38ae4834b06940bf816715f50a9634482a48a4307cc4a8919e834b059c0bf81a50b2a148462d86b7034a14842b04595886a059c254859487cf180c1f341a5834a059c452439f8d962c820d2c16702fe2ccc0bf81a51f7a18920d2c76701b20cd459386250c9a402435581a5164a4374587839f16451d9e3c986248cab13642708b948c97136426f8c5688bf1b1c3668b1c82ff117c0bf81c78f022c220bfc45f0776159c0e3838711521e047d980b7046a2a1c5a689030a76195456d8b5902fe3f5c65845498a921d9a0e3c1c708bf117c3258fbd0afe23d63bc8b0c8c97117c3258ae10c8a23363bc8af68c97117c3258779161a10d428588c981b21ac626c8b028c97058c32586452401192e1dd8645053a21a430e877911b200845a846498dae4092154c3350d620aa490187350e760a7c2fb86fc88bf117c3bf8b0a88bf0cd41dd86251ef60f8214bc0e301550a5632c899c85230a4c1cd917908bd02ee2ab873f074207fc1b78bb90f721f14447880b220e22c41488297052a040418086c50ebe192c324824b0175224e018859a8c3f060417a415d8742057229ec3af0cb2)) (q (ReplayFast.packedGroup 6 0x1b143af864d153902ee17282df016e47d4089874901762bdc5748a730d121cfc26c8719158e0d4457540bb85be0b94089918907761d241d080bb01b21c648908281058a29f427d8a7e858b1cfc1d0813906e20b1427d834521221ee458a907303fe2b4a1a2cb1715aa10b434f42c586e21ad4589881d168d0a0605986ff016e2d445458b670f062b7c49c8b2109ca22640ff8b4310c60b1430385f3196502ee08982e5231202dc1a280bb0502136454042818e7e46241b884d9162e2aec14083eb0c12191c850428187422b5458b81ff01c902ee05b82df05ca044c8c483450702463400f826f156e29bc12783a70676175c09c81ff017605dc140434589b22d9a172c16d05be02dc17287570eea0d12172c8d502260b7c05b860311c60b9438c8139070214e485b861d06e60cac39f8775150e2c742bd8adb06e2148c0ff916685cb05b41c080b707360b941bf8775150e2d8c8d38b1c85cb02dc1d383210bda0a2c172893316cd0e6e1c082e10a72450c05b83a106e60dfc39f877515b62c740ff836f01c90dfe5bc823316410dce05b83a7064217b4172826f16a22a2c4378ade86cf13841a2c84f16f10cae56f895715150b9609c8775169a23ac54380bb15b50b7e05b81130ace0d5c8fe86371152239c89a82af056242443dc87c50c5e1de43c742b191b62a2a157cb290ef22d9a14acb210ef22c3a0f1c8d5016e232c3dc81e30a45065e314837f212617ba089c197022508d630383e50831065e05b81670c49044e08980b702da1892089c0b702261f1c3dd87c50c7a18942b388cb11aa148c19d819703c60054145824f0fbe182439c8f391faa15b433d81710915078e49c8771169e231c56e4197816e044c3e387bb11962354291809923f2038c0f181970e3107e65b2877116cd078e05b81130f8e1eec46588d50a4602648fc80e3016e18f4312833b032e036489081e30e7218243ef41e3816e18f431282a708361b543ef828d0c12404439d8c0f0b92250c3604197816e189431e833b054e137c4628607240e12141f38f39103e1b02089c8e50c5e1dc445888bf15e9039609c894a816f03940b380b681cb02dc1d680e50702044c0cb82cb231224140e18a8d01b229bc2d991a71575065e05b811301ca47f40b68197153a2a545528a9b14da093454f82e10a7223cc5474197816e05b40cb823501b2078c05181f8846b06743768ae315e629cc1268aec83f302dc8fe8381054e15d40f187a1122a1fa436283091176463c30e8b13159632c453b41e395c608cc5794197816e47f415381e301b2065c16f86c283c702dc8fe82a7216a1bb4323863f07a62c4c4618b4c832f15d40cb84e1150d065e46a8f710f8e1eec29184e10af5044e05b8f7501b203941c0801f08ae05f42e591fd064205b43618197022619020cbc32b15e5044e32a8113032e2b6c0d4c4dd15a9065e5dc87b90f8a3dc455c4113969a13745a340e5816e0a9c08981a901ca10441e2919d114e10441428f7501b205b42f688b51f620d2c1b381f90ef62d640f18b4c81cb06a441a813902261ea443b80d1032e0e840ad87c7110e1eec05b8f7501b20c840b686c3116a2354453837123f2039414681f90e7a0ac48bc41f989c22dda0d4c613022702dc08988ab106a06a43d0819d0d8a03648c782eb061206ac14a41a9822620d409c88ab052602dc3d483ad10ee03441cd819702b61f1c0fc88a722f2039439e833716ee0c3465f4197832e21da089c0b7075a0a9c2b38113050a10fc1a5845b0b69044e05b83ad046a089c46a8113054e0cec0d482e515722ab409c83a11ee21f345378aab15622b0c1b8834483530cec1538aa7152a2a445478a6d0e7a0dcc1cd81ff026e41cc15787b915362a343f5909123f20a343048099153e038c87881a9181e250a113c37d044d0d160ff82930e7a0d121b3d0c50a1213f43d086e70cb223a40c08ff31ec2118c2de84b285d70a4c1ce82ea85cb0a3430481a921e219dc32887390e7617241d5423582da02de1b3847d046a02dc1728b2f164e29e423f8b290a7224ec41e8315164a18746588acc88ff137412680d91eea2c3a23ec47f1eea11f405b836702fa316a23fc0b7152e2c3c23e8b2f06ce08cc06c856702ea21442738b2888fb02dc1b382e584d6142c06c84d9165102de1b3878105ca00c444180b7046a178423e8af3150e151c29d8293061611fc34680b522362d8a23fc39511fa0c645a6890b15b511f617280b70c8e220c36283670062159c135857f0b9603c41f080d900d21804353863108fe2bac571847d0a3e12da23fc56705ca0d9c135857f01e200c42e5806907c218c423f80d90d4e180442a850b016e191c44186c5046a151423e84b70b6511fe018851e88fb11e423f847d0cfa2cd47d5828e8a8b2c5453f8ad30b5a2d12172c78106ce15141728547963a3dd40be875285cb0c2c3c08545154a2d6417280d90e32067456d856915e50b962a2878116b20c2c1498aa5072e159c666809b0f2204143e587c90d8a1e5440187a105ca034457988ad04920b442b48547197e2b6c5a68cd302e915161b3826b0b0615fc28585cb01b2151426c8aec8a8b16cc2a282710baf136456a45b389b22c5a2a2c09b09b22a7a29ec5e70f21147e1f0860104de46a433e8785091512de40c85d70a8a0c2c2be879b10290d9e1b3856084cb) (ReplayFast.packedGroup 6 0x5bc00a8af102da058c00a801b042e02ac10280ff15462c6c07a8ad9002a04e4596873d199a1f34062851681eb005419a80f5070a2afc0c9882d0512182402a823720fe029207fcfcb04a502ae0b68163042e006c10280f5050e094c05580b7802a078c59640ab870a03d419480ff02760ecc79b86dd031607f408080150e7a2a8c5968b6116ae04e42a883a106da123c061815d016e06645a5827101562b62129c01516e5085e00d81f902da005410b8015040a2dcc113c6b716c1085e2c6817e840b005458341f9802a13745b8401b82c6006a0e8cf830305006e0b7801500362a8a062c0c316ad006e0b7801503a2031400d81e38ee62dd20e8c0c503a2006c0b7801515e21cf41688613163507460b780150036163406241c788be0a020e1cb2309b62ca20ddc07b037645aa0bfc0151659046e00a816d1659006e00a801b02de2bc200dc16f002a2dcc00a80c5154604e408d8b750e7e1ddc5b88c13215206145d686a70c4e2b6400d8b1b020a1b3418582908037005400d8abe823700545d68ad904e205fc2e5811a82ff005456c8b71062200542b48b56823f14943fa411b81362c6a079cf7116ad03160b6801502de2cb205dc0f300161602048d1b3152d00661c480a51e15005604880150ace189445480190d6e0abc3c987d28033005400c88f515f502de09c82ec8123024405b864503a20f5406c84d9002a2d943bf8b28816f024400a801915f61dfc585850b04d62322048c091016e12a435b8752816f005400c81c715f502462b08015816e02ec196832f002a02ec00c890902fe024447140bb802a00640b38a92802b02dc00a832d065e005448480b7054a054c8fe809106cd005605b91fd012200642b38b0d0eea2c240628015017503160b68019016e0244586877516122b248c48b030e7e47f457f854b14ea0d4458040b7816e024431e80c5054a0dec00c868b055213640fc40b78122006446b409182da024408d80d907020eb405b850b0386047a05bc091023602dc06c411ba3fa078c00c84a9033a42d45808a9315fe244408d40b7812202dc260856704b902de00c86b70dda2c2427080d8812302441d682270776006405b8ac903a223320f1c019006205fa05bc0910596036405b8019023e0694358411f89b22aea05bc019097e07444a38af914ea2a4c66687c70f762ee457f820509be2bf2048c923003221f200dc5ff05c900660488019054e162c05b81e311b202dc048801903c60a9c14a81630b164364157835723be42a4609869b041a06142a0813b0e82159c158801b023e1de44818023042d047e04c811f11ce18742b38b33164e2c9439f87f509ca1234591802304a50ac64a888570fa50a5605b81e305620dcc15790910f76205c074834501220064153858b0a920b7c30384d901b2247414a82bd0e7e1de4593835116490af614988d506de2ccc19581710616086c15e4373816e078c158834501220064153858b226a18741958779164e32c459243458122006415381e30c6e23f48ff913b0d3608fc31680450bee19d424282de86730ca40df8cc285bf02dc15784e516461de45a142a783c602dc45242178936094a0f1c0910032028c8fe816d070224540948321086e085c24e80b7054e078c30e90b70c9e13fc27e913309a21f4a10bc019012205b41c08437014647f405b81e30c3a42dc29c87570eea2d8a0f1c32b0eea2d34543895515b5006616f821706fe182419c81e3016e0a9c0fc802d0e76172400c808509ca231210bc0b70fbd078e05b862502da078c10b82df816e189210bc09106fa02dc21b863c83c702dc31282df03c5084e19c86090689078e05b88cb016e024406c837302ce0a141d4837f086e0cec1a4834b07d20e643b8859d0e7e0dc409b80b3012202dc0f18b4f15ba23945ad88d30f8a02841d28cb1052622c440580b90426085c1348dd31b86194c33387ec873302dc5a88b7b15be1884195437f816e18f21b9c63d050a0ea421b833b069644841a286010c1217dc44e86531a250d1639d87391e721ab420d823f1ec10b7e16f834501220a141d480b70c7a078c21b833b0f8a0d2c0b388e51162441c66680b90202234c1348949128a08fa16fc0b7068a2a2c05b863d16a22dec49c8adf0c424144346920705bd0d1605b863d040a0b7e26f88c4840b121411a4171861615f205dc24f040a0a2c113835301762562089c73b0e720d0c808900b03960b3409a40bb89161e9c903902102e102460488163016e02ec089809102ce16542b388a9056204dc1b882df055e42443dc83450e7e136406c87192242236414a81ff20e50d1605b8113012202ec0b382b10b2a159c4548b5116660e641a280d90e32448446c91d50c860a521a2c0b705be136415742df816e0ac41b881370ace22a42d391350a1a236430e829503fe0b7c39f877920e61ee422942df96a200845994281873e2de205dc113016e159c1ab91fd1f6618dc47e87ab056222a42ca8365226a1a3446c82af09b207fc06c80bb22420a5205dd0910f7204dc39188d120e502460898741016e0a9c2b382df017622a4140813b030a43641c690a9175a16442c2858f0bee0abc17283b909b2036442b8951003602448cd42e586520b160df873885033d5405dc16d02260b948c480b723ea0a9c05d8aa915222a7c1d1857909ca1ee454c888f0f4e))) (q (q (ReplayFast.packedGroup 6 0xf3430e8377194603ca108c28702fe0b24108868d115207e639181f90409084614a817f050e09ac16488fd01660f3436c8205017609ac05283310e2e377a067c17f05920ffc14382110612033c7de86ab0d6e0a7443480bb052a437415291db057a02cc1e6861d04620f641de8dcf00420a0c160421182fe0ffc108828687ff3f2c00c421182860ffc10282110632169c346872305490846149840704220cf405d4407a3fe23f425e82a484230a540a1839301660f3465280bb0422182489b82a487ff3ef414a86ab0d6e0a7419a90dd054a0af405983cd23b608c41ec8dd687cf154c1404015802a09720fcc6b709520a940fc80d887cb09fc79843d39ca60ffc727408f8b12023a0a6c14d1b990f3615e80a1050d0f1630384890bc2227c2f843b990e630ca1d3ce2b080638c21cfc5f70c02061a1cdc52918dd0ac625182b08733010c7ed438d8f160fcc021813487130e2475484091d550e2620183fd1d750e16284857286ff0dfc20584091b310dfe6cb840f1da50dee28a8eb886e70d1c7dd41d78d96075a1afc35f09d5085690881230fc5084618582930ffe14a4108821502e10d9e29a86d086670ccc39c435d809217d21abcd87080a3a421aacd87081e3a7a1a8c4cb0d6614621a2d1bf10190d060b48a8e85230a14148432f8d1a34f2148c28d052100061ae8001059d0cb600b828083770a240dd432b8bee180431581bf0bdd031606286d70b6d029619588a9014a0f2410b432b82fe09ac18782c885db101c3648306853f0a7c19a8f7e85d7105402183f68563100c4098f1d05610b7e24885350e8215641aa83cd0d76146430a84a72045005600a871c83bf00540ef42d7802a208a164c01516350b0600a8af0857b00545a542b1802a13b2157c01509dd0aa600a84f2854f005427a42a5802a2d8214bc01515450a5600a8ad8852300545de4287802a2a12140c01516ad09ae00a8b70846f00545ba4231802a2cf2106ca890efa2a1a0fec63522dd078e0098f8e836f08fc2cc8268830f1d143a38044819f00545968b1b06162c1a03bc2890716162c067807682c70d1c2b5415185121da47c88f02829b09bc43f821b043a371207bc4270186154429789211ee103ce13887e680c318dc47e88b309063e4a00cc01501ee006402380d902de058c0798b07165a2b645518b730272078c00a873d219e2094030413b802a1dcc5b9411f82661cea079c357004700540b1816f01ee006402380d9004630341a0868d16ae2b645518b731696312c08f88850d9e2bc2011c01502c605bc00c8023160e2b645518b7316c22d2c34a8c4b110a1f1408f80f315e1047e07b804701b2433c11b4023802a0834011816f008e036407b8c1310ae1cbc19e81330916053c5f24023808e036407b80230309043e087811e81ef05bc07b411f982e3afc3898eea821f1a343828c170e3e3b0207fc73f023d03de10b80f7008e036409d854112a242a40878491089a03fa087c5411826437c1c6903f013a011c06c80f7025242a42e086bf092e04ec86d80ff846222a207bc217008e036407b812d01fd03de02380d9021e42a43138c13071a150402380d9026a03dc86f809d09a5043e09180ff859222a42af885101fd02ee00a8abe815300545968ad904e22bc2052c015160e2cb41888b7080c32bc40588b1a803305b402380d903fa0e240b7816301760a041008019080e061c13f893d047202a40a68f9f00c246bc0db86f904d5006614082010176058c02380d903fa0e247d4827f02a204a408780a500321a442e2862b233a0a1c842415184fe058c02380d91f5208041c48733233a3d447cf80190d2217140a8862b210a04bc143c6090f3d0a0605d816301a109ae245882081772eb411b804701b207f41c4855f0db609ac05d8123021e02940a8827b89fe1332135c04701b207f489086db0abe2eb40b1816f022e408c268848d22c61e1c00a8b0715e22cb45b98aa316362d845ab873d02720c2c14986950aaa3dc43e387cf0ff626241608297169508de00a816f046d0996362825d802a2bc45ba8aa321e62d5a11bcb2d03c7078c5b940bb89a2436c39984990175089e667804483fb05bc0fe4217802a164a0fec015165a2dc45d6877d16e5011e0b6801b82c6005410b816f165a078c00a804702de006c0fe82d7157d085e10b816f04a5085e0238fcb03fb00540fe816f0b2507f600a804702de07e411341d185060cf4304818b06863ce443d404782de011a0dac1b50ede1ddc5ed41b597fe1df45ee41998d0e195c3794047802a2c1c0b6801502fe011c3b9819900362dd422d8abe833305fc023801b033200543a4859b0efa224c3d08c4f120e2eaa0ccc01502fe011c3a4801b0b361df40558bf483170cf4801415d8c0e0f9c01640c584f606d4380823e815719641da828304c9011e00a8b73002a0314055801b02ba062c0b18047030a17dc0e88b9b002a06645e741d18bee167a0ccc0150d9a08941758309178a06ac14181f2831702ac2c5801a82bb02ac60990a9030a1a9c31385f705c9031600a80ab003603140ae8c810eda0054852853d18a1057600a801b0b062dd2062c01518c6160c63240ab815603140bf40ff8a8204ec60990a921be11340e840f5836a44aa062c0150eee2dc2055c163002a2a8c5b98b7116ea02ac1198b1a81570e342a085d50037) (ReplayFast.packedGroup 6 0x19f489a85730aba150c02c81db211e427c030864701b20a3c19e87390d8a3f7c0b28101024e0dfc53d87f91532043466581610f9a1ee444a81450ebe1ed20b2c64705fa096c1bf813514f61fe407181450f722a640b0c88f0f8a043466e875f1179052e07a85350ae6076c84786070c12198433486971ce6305403080fb0e523d6c06c91a9029a04b4093814a829b0d5c55a414ba352246c55d414787a6394209dcc1f1716300c61b8021186903d633190a90e9204ec03c8487211e12240ec87f9226a03d435383f1182a03ec43486670cd6039c13c822d23520cf41a1413b81ea1a9c07d8663215244d4333866b231a172c09d8487211e12240ec83f10ff209e48d483270e721b1437180d902d2317c8ec91d5038621cc13890f315a504ee33190a9000903d633187491ce601e419490dd01e903ee353863281eb23f4739848a81e709fc244860710ca17e41e0867d11de1064692863b07f103c60b78a7a807f29ec0578b41153214bc39e8623162201cc2ad8137166a2cdc57384271ee2155438687c7159e203c2468ab510822bf4168803f01b1037e06f8362815f29ec05787d715cd02be0578b2301e2423c0b4909f01ea328407940f59742301c61f870d187903ce0b4862316220c2c2be88170f76424454c8b390136085406c40e5884e1a8a05fc6a71ce502ee1fa922107e502de7e381b281530ebc07a40778e7a05aa00fc09902c5006e0b68005800a09ac00f801b0ede08da00dc0b70035007e00f80788037007c03c8287000a006c03b8069003e09ac054876f046e0eb479980ba81530a5413582c9040a0a4c14b839d026e0054129873d0ede08dc0ce8281058245ec7b8401f80d23dd411b8077000a007c135406980ee00141358069046e02a400fc76f04a60e0400f80ba81531dbc03c406980ee0eb400d8297000a09ac14380a9016e081418682c901763ccc14a80bf00d2094a05fc0bb061a0b241b881370e7a02ac14082c11ee20e840ff87c70f1a1eec1558efa815302a410280b7828e01da054c0770036001414b80d904d608cc164832101520b0405580ba81530a0414b824301860344703407782ea006e002816700ee006c10b4077800a09ac0548f7501b201dc26e817d054902a60b38005115101de0b3817f000a09ac3be825280d305f47ba82a50063137406c4005817e059c05f8005006201a405b823680d315dc1f080690e0202ea018c0bf022200c4002838b076218e442184fd02c202ec0ca81bb00ed00c6018817f04a6059443c80be8063059c05f4005850e0a5405f8137000a00c41f0887905820b2403c873d02ce05fc058851d0409001605f80a901ca001405d40e5846e02fc0b380b781e605fa054c0bf016e0af40b3823705820a540bf80a901ca03ce3b9807881cb08dc07283491f6604ea072c32902220ec40ff823707ce21d418081ab0d8a0394326828081cb0e8c12a875e816f02fc1438431046e0b041d18167016d02fe05f82bd01ca05d40798297046e090c13287a704620a04213864d058503ce0ba833b017e0af414382c105220ea4240825312560a54050862120a21a340c580ba816f090c0bf82370e7e0af414a80a9004207fc05b861d0296094c434820481cb02fc15e8297050e03940ba833b01e61b0c14a40e5817e0af414b82870582433c2bb90a501b20a541e382c8817f02fc07282c1218a19643d0865d0a121b4c0c083750c023d840ba40e5850e02fc078825306f21cf414b814d040a03940bf82811ee21f1c3dd9091054a03ec25f80d905a20b22072c3a106760b2c36180d905020a547b881ff0f8e03943dd82c9212212fc152414d817e05d40a3c1a5017504568488f11044102fe08a8205017e0b040ba833b046e0a5c14391fd04a614bc140825d1ee2193436287c70f76221c415909101320a9439a87390d1a1a7435685f722ee06040a382f5052a19cc333881a822b05d414b80bf058208dc08a826f05160cb414a411582ea0a1c14b80bf05820a7412983790a5e063408a82950c760a040b18f710132471a08ac175050e0a5c05f82c1046e0a7412983790a5e0cec140825d1ee2193436287c7028e0cbc39a40bf82ea090c1d48291031a05d414381f904860a448c682530a5e08dc14b912f040a0ea419d8437049e0d241a6834f052a0fa408a82110f72221477d882b2122038c04c82a50a6e02fc0d08197029a250c1f782b70aca111c8bb8611112108461a583490752155c1d287c5111e0564458810101720c047ee907483f305d41218291052e08dc2ab83a5050e0b2421b834b03f21f1444781591162333408080b901b241d432388ec83f310dc1be82050f72424415281f903a202ea0fcc213017505963b98236819f05b400c40a582c6098a051c3c1047e21b203cc253002b029403c816702ca0b840518297050e0a941608015040a033c84840158146059c7de88ff002901e614a807911f605b41438167052e0b048fe82bd01e72ee4067c7b90f8a3dc41404079852a0b24102816d050e02ec09b836f23fa0af41c083371e5a0a34160807903fe08dc5dc873f22cd0296067801b814a006400d80d9095222a2052c0a511520c5429c82a506321a34143817f03f20b22052c26b014a0b2410882a50d6e081414988a9052a05fc143836b026e0e4c37680d90d960ba414b8031127620f416080a90166)) (q (ReplayFast.packedGroup 6 0x2e6204dc1831ce50176154884b10ce01746d78db91b6a16a42e785ea80bb0aa442687a500ba040c04d90011ae5026e154884b208501766e082b11b790146011874900f2427c00b833b01b205a40ad816f00a202bc19e80fa80a31d240118079002e0cec19e8061211e04bc099815b02d2014434b86a9181244d425d8347069619c477b83550012467463f91a880a3039c019c3f1237e02fa00bc06102b61d2401180790a6a05a4847909f01ea05cc0b780510c0217dc30490630166005c0898479100a19b4339814b07e239cc42181c501361a34394876b084a01748d480d1027600cc74b8e991cf23974700821f10c100ce8d48033087a21cc1ec8b530186380a019d1a917da045c01981110d45045e1dc8c25185a308c3918b888227018400b8749004601e40b7908f0166014430485f70c0205cc0ad853502d2427c07a81db0ae61a5c06c850907e2026c0c1866f0d360edc3aa86c5068e0d2c68991a9022604ec26d81888227374c1fe8dce813714d404d406182b61d24011807923fe121c0308b7e802f01442fb86010e92008c03c816f02e6056c847853501ea02cc3fc805d0ae6142400b866f013739cc421869b06961c2200bc749004601e40ad817300a2005c0b7908f01661fe402e869701b202bc588853502d2427c07a83b71cd21d541b2817e80bb1d2401180790c12423c339814b2352374200bc749004601e40ad816f015e0144304908f02e605a40ed814b2352005a028c749004601e40b7817302b614d40b4908f213e03d489b8f390e761ce4353809b090e02cc1f8814702260404091812701ce1fe40a280d90ba2045c313804b108619dc066805106ca068c0e6816700ba1ee454c86af0f690516260856d0992434c0b041138e92008c03c87390e761a9c0a3815b226e026c24383f10ade05bc8478f3902e605a484f80f50dfe057c06c856d02d604d40a286710a4203ec0898f0704cd05163a480790a6a423c421836503020e9c0a2818483130b8c58b87911651051626d8145020a2c5a0c2c13b15362a745368a9703122a7a0c0cb110ff205fe0b387b90f8a333454c416b825a0b34073816082bf1d2401180790a6a03d42e8862710860d2c30d850f099d051e29d83aa828b394c16b8e4e8277233c54d4113822646a413c409b8e92008c03c873b0d4e1ce479c913702de05cc0ad8169211e427c07a81db028a19ec33a805901b215b41f8861d02be026c12180d1051e05fc0a3813b03c2039a09dc38901b205ac0968107074e0acc09d8105152505fe121810c82bf132409390d302d5026e07a867b0e92008c03c873b0d4e423c84f809b03460b348a7409b81ea19d430e867b04de056c3a4802300f21cec3539137028a0fc439c81db1e7201642b6817301b205bc0b4908f213e05ac096815f03a20344083817f16222e7c615809b184105fe1d38389028e0acc09d81051739057e0af80fa82d70dfc0b0c1f701f5056e3a4802300f21224303814502b644dc450415b8266108202ec0b30ff236bc6dc8db51b5a369402e8db6829b053420784051c5905366be84031af1052e3a4802300f214d407a866d0bee18243398843068e0f7a02ec5af00b9051607a8637028a19d207dcb1117aa2fac5e081ad1731005e0ef8a9917c22ecc00b8bba804703ec313863105ca008c29a80fb0cda17dc0c18763054504463ae8938821b29ec5918acf166a0084573402380460c8c07d86310c4e06fc88f918c8047001407d8637121a008a07dc32901ea03ec8cc814d062a140466780450bee0b1207dc14d01f603d408691fd22763ecc1a4834706963fd40ad8044821b043408886a702960b920adc1bf06520ce417f81bd051d044607a814b0cea39cc19490dd0915043607a814b0cea03ec086831d0ea20d2c3ac410d821a42a429a8004821b03d4025814b0cea42a489a8843216e0d2c30d850f021a122c0ad8175025a04444f8807c82b7122c20f91f702ea0ca40888398821b03d44218365068e0d2485b8587029619d407d90a9226a24342e5848907e2058414183270a361b8c06c816902ca039c3fc8a99021a15440b387b90f8a24040ad416794f61ff40a4891f073505961a3834903aa39da0b0c58707e20ca439c86e301b202cc0b08de71bc2100c55a41618ff2057e26d8aba8297053407d90a901ea180433985f70c1201140af828f0296166429a83850c35057e30085f7029a011407d80f5216e193c14283c306461404394851b06b2186a0a6c69b054613fc3a8414b851e0ebc104861b0a021d44421872f0e520d247e840fba15203ec00241458bee180407a88fd1f661a6c1a5890e81f703d433b85f70c0214d473988430d361cbc3948349068e0d2c02283010a3609a4025815e81eb03d407d85f7030a001207dc74901ea01e407d86310c4e0b9207dd0a9000a03d60a286650c4e18dc318814b01ea14d4847864702c21a5c1f8816502ce03ec3a7846902e61e748d4814c82cf0dfc29a85730aba01640ed909f0dfe304c398873b01661fe406c81bf067a04bc58881670f6a0fac5cc41679b6a35ac2068db282cb05140a581650e9e047a0b2c14b0a6a11a48354161828a18dc0b081e70d521a6c1e2818282c3052c07a8420828b052c07a908f0cfa39cc60a80fb028a0a3c0428fcc828b14d44218365068e0d2473980fb0d363054854814b01ea) (ReplayFast.packedGroup 6 0x4260e28de081570ebc66e8ccb01720404034408d81560232075c3831f0902a6103820101590236054893703322eda045c1d717a21b345fe405b962e2d9c1128b028077128c01d85b102ee016c06b82af108e211441b87ad04ae1ec41f1900701d6022c0468fef021210ec15682b90a460e743e0421b8fca213210bc217036a056c6c242179b1200fc74942159d3a06d46c342138f6e0742108c01d005507362508c851e3a0732102cad1000a423c0ffc77d169d07f60fe81ff0496091c72141ff9be209246fb41fd9c7e392c1288df281e705cc0024079969a2b6c3108b76808f1cec39c81fd0cf500c6002855901b201e4002855b01ea00c459480050ab203640238487165e142431b8cf1035900c659780050ab200c2023c0050ab20364102804701e507e605086210885059e13f816307c903ce59280f314f214b4002855901b2156c5998b27084e157454b873f0272059c594854d0f7203d4847845282cf00142ad80f5000a03cc53c852d165e1adc8478acd0142001457d855901b2156c59986c70aba2a5c593852321e608cc3dc8ae5161e059c55940f3800a15640674079840a011e002855d152e156406c8047165201e40828b0f0c920ca40798487032e482c27b81f90cea0fb433c85f7122608a42cc8f1681e700145938b25084e01e400b8b310a5e157454b855b16661cfc09c855901b2150c079882b0f72130c40840f3964a005c598852f000a157454b855901b201e40828b0f0652011c59484fd0a0e028456680f321ce0cac08ec62b05c903ce0028b27008e2ca4324855b1666157454b811d01e6090c32680c301a238642b781f881e72b340798004823b2b340028b27164a109c0238b290c92156406c855b1666157454b8439098e03ce572856f014501e600b8b3100f22bec1bc852f028600140238b290aba2a5c2ad8b33074a156406c8b270a86141c88392050f8e1f3407187bb105e221c44a8c490a0a20ac34680990e9a187427b8b2508a6109c07b843915ca09fc07983d680f3011c4b78b28808f00142ac80d9093a011c53c801716620de42b78529091e157454b855b16660e9439f8139164e150c0d2811d220e48143e387cf094a1eec443898910561d3403c8b24823b181c00b80050ade156406c8b270ab62ccc2ae8a97020a131458790f306522b9486e889f023a05720fcc0050ab20364323855b1666157454b83eb161e2c9c28382110c9207fc36290f315ca194c11f81f9025e2512108c0050aba2a5c2ad8b330ab203645938b2f0d8e43cc57286530cae111407a41ff800a156406c86470ab62ccc2ae8a9707d62c3c00b8649166207fc104c6530cae08fc20e827683ff00142ae8a970ab2036459385430a1214c43238ae50f1e030c3e387cb0f761e540ff8b2508c202644158205808e29e20ffc42708ed07e662481f90a0907f634082a083f3178406a41758d1a1a4c3478afb02ea2cc20f5c4ff0055079e6f684c51b7d078613391a883bf010c1f980298a6200a20e8c3fb055107361fd82a6807f101401f41c5880600fa0e1c47b007d06f6274803e83770f6c01f41b5881600fa0d6c4e3007d069626d803e8347103c01f41a1881200fa0b2c1eb02c902de2e980b6814709fc051419586c20d7a0c6c397240906268258344830b0d241634181851207f2000c34f000105fe2de82ea82eb0d9c002416d88ba00120b5d09f0009001e297800682cf155c2364011830e00420b0c5bd05b5057e01f83571eb60d5200cc019122e157c0af85730cce1b6c39c8129093d057e2af86db04f5056e1fe803e803310d400c415588ea13e42384019859605d41ea82cb0031053e42181550ea1053636a86c881a73ba472b84d3098a0362033c21b0b62091c13a87f30fe221ac0698066829739242628ea2828f394c2628ee0828b25ac53a411b89223fec28c4117915a2a92089c14f084600fa086c5350009040e0e380d8806b00d40818dc7043637a2081c219043a39c207dcd81043235c207ac0f516f62ddc3bb8b3081eb03d45bc8773165d03d63b7877d166503c60da8bfd17b21dcc5fd40e795662b043bb8ac4818f10841bf803e80d325240db40518cfe031a00dc0e7007d00561ec803e800b005400d88a9000a01441e4801b042e0056002912100d100160788051000a0f540344005802a00140b6821681e308dc002801504a61dcc08d406980d2033e02380d880a3033c002403f807e014459140e98f8e1eec443882b0e9a01e604c842880bb18ec243920a80a305cc118403f80a208c4039823101e200fc59f805d0efa2d0202ec07915ce0e541188b35028600fc59f83bb0a6a423c567810d04e212c430e831110860e1c57e403f80a20174118807902d200fa05fc609066502be31586510cf101460288b4280f301445a187d7046101463b9805116810186243863b10b101760b7823080a3005c3bb8b3e80671c5c390870b1dd5008e1f883f7124e2dfa00ec4ff0ec5005e3a4802300f214d40ad8017067a00cc2fb872d1f8639cc3aa866d030600742b94033802e0cf4030815b0e92008c03c908f213e05bc099812f016601442608215006601740a680af157629bc074896a815f02bc6f184051ae502be158840f1add01763a4802300f2056c0308051042a00cc07a84c1211e05bc0598017025204bc099833d02d21bfc58887f900ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2d141828f7115a21f1c55b87bb10561df404c8b4d03020eaa0cec1a5035a2d8a0acc23b037503263048283090e011e06480468203237c01540b183760014058830f072615643be8b7f02022dec5a787d704fa12c2080c0050ab22dfc0dd83bb02de02c4187839302d2067449c8b5115522d7448f84b10aaa1ee456291d50f8a056466c8101017223742b1419d800a076c16f84a902a62a7c1268a9281630014590877d163e06740ed80b102d22a520ddc0f3159a2b6c0dd80f3031e036456d80050a6a2b342ac81690ae62a3c3bb815315bd063e0c780f31599063e56d818f03771df456e41a982d200120c7c18f15922b6c35b81a8831f2b6c0028311031e2b2c365829305d20d020c7cadb0efa1ddc26e8add15be05f456a40c1800a03040bdc15302d204ea085c43101b700143eb80c1927203cc0558acc813b027400240ab8156001205ec0bd00c602841248153127203cc0558a78817b09240318153127203cc59280ab8eee02760c6806f8ee6055a031c0b30492076403780630ce6099c0ee8ab680c7091c03186770b5605da031c24700c501be12481d9016603cc0a9824708f20814213806f15162ccc56f852d123e07e43df8b7b106614d4221861d10860d1c1a5826904da19cc04e406f82a603cc10280bd018202cc123806f1ba219cc031c283013a04cc0bb804309e20fd403185a31b7e37646f38dcb0e4a02da04ec401008605da037c15301e609240ec8205084e091c23c826f04ce01bc53c8acd08a614b40fc87bf166220cc83b818e80df09240ec826f04ce054c0798205084e155412a806f0ee61ddc04e406f874a1cfc12480f302a604e412384790a5a247c3dc87bf0f8a20440bd8833220e036c22084430376187412b87b3031e03d433b81330c0201bc2ef82d90156042a0c7c0171ce619dc2dd81dd031d08165ae819f964e1dcc3bb8b5b002e2d620c6d08f002e15ea061cb1501862b8a072cab715722b1455685e301c905c6579844916b1055e5a78a8901422b720a9c0b102571f5c00240b1800a05bc00f40218a6a088a00fc0f3000a156c2438139048e11e405886471e761d94095834706a60e4403b8021211e054c00f878f164e29e459887c70f961f3c2aa852d06f21eec3ca883902920554246809901b222dc39b86e51e96133c183812702c619cc00d401f82a600142ad80b10c8e1d940958f3b068e121c0798353072201dc010908f08f2007c5ad8a891ee21f1c3e58ac30f761e54144891f02aa026406c81810532058a00fc153000a156c05886470eca04ac79d8347090e03cc1a9839100ee11e400f8b151ee21f2c3ca815501b200643be8b1c803f00142ad876502563cec1a3848701e60d4c1c88077004211e40ab817101b21cdc3728307053a3dc43e387bb0efa2a1c560891f0512007a0b8cccd0f961e540aa829682af1b1400284790322006436980d9060e33343c887cb0f2a05545808769157105562a880c3084e11ba0a9c0050ab602c4323876502563cec1a3848701e60d4c1c880770042423c09c8153048e29cc5728aeb15ea14b42aa84270e7a055c470891f01c6026445b8f4b02aa1f1c407848d0efa2bcc00c8c4901b2123c576415582a605520abc7b90f8a055615191cc804303cc002848708f2027c0108a7315d621cc563852d084e47940fc87bf15ea20cc29a9078813f1e3c7f084528043008444d8a7f14e229dc7b88569013e0c3c04eca89002e2a1a010c4790042027456981c116b502762aa80c3084e1682010c00508f214d429d8843013a1874375802101b22b4c56581050186055a03bc139168a2c945748a7d033e2c4c7b8836b0f8e1f1455b87bb102a05548da8ad102e20efc57f8077061e05ae5a7816b16990556592908f05122d3c39e882b0132060411e8f030c562bfc25382d101b102c607980050ab6121c0588623025605545a28b2515d22d34182820482ab11e40aa908f031a03945728af30efa2bd20c6cb2716b21df45ad415588f2121c148829503b102c623c8005090e0a44079813902aa0634059829503b232e42b882a101ca2c9c58a8ad3038202c40108b5b04ca2c02150c0050ab63cec1a3876508f2121c0aa815315d62b1c2aa842703f20a8457a87370a7602720c6c479000a121c0aa8153211e06345728aeb15ea155421382a1054700643be8af285431bec8e6418d800a423c23c848702aa03945ad8b27162a1cf414e80d90aa20b440828ccd16022ae40c687c705120cc407187bb0fb2080a14ec019052f1df45ac4155968a2ba40cf8f710f961e540aa429590e602840728ad2852329f453980e514fd067e5a280c315d10476336811c82af109c0ab4011833e0042146c84920550a2e223804d095a475a143c533203d0a160b7800484a7094c7644281a32a397a13dcea9007e3642135c26b1da106be79081ae84f31d2c59842779b3e00fc76642759d8a00fc6cb426b807e368a132c61d1e49098e76d81a31b3509766cd825b807e3b22045c08b0a4d09561b5836914e1094e0e28eda83f314b45dc906d03f1093e74f81c51d210926123848a844f0c1c11342478912001211bc4af235508ce76c84c51ca108c670984c51be908b61598e36814b23dc10080a484531cac19f42219c220684707421f9c1a071470841d783ae00fc70641d7a05e068c70841999b4e07146d541779bce) (ReplayFast.packedGroup 6 0x1bfc089802d2166168c2c385c904a600e40d581d510be093c33b8243040e097c13080df012e083c04c80530006044413940038fe61f6c7358003006e38aa029c19302a209cc3f987db00a607147374151831a1fbc0a8418d831a2c0a0c9c077002a2a020a8c151031b005403b4151962e0a4c18582e710021eec3fd891f035e0afa088c3bd1d4d03060938004807303040e28eb11ca638c47418e6f01ae017c01c40c19d8e02de2d28ea71c9e02dc73f40ab8c1202560578085004201ec03f8127040a025430285fb0cda199c0028563004a012c4184095812a02bc0d2812d010a01fc05d81130042049c0998285035202ac10880b3018206f40bd8211040a134c2b191330bca1d443388520818308440598205031a076406080ff0506431429081b90ac502ae04a80af025a021403f80bb022604cc07984c10d7a05440558715022219c41278175877a2cba0a8c12d010a01fc05d8113012a1af40578021024e04cc14281a901e6130405584d30056125c07f87150cd63c3c088824f02a60ef45d440ff8cee0a2414180b30af60302055c12d010a01fc05d80950266044c35e87250e2e3ada04ac0af025a021403f812702660a140d480f3012a02ac14d80bb0226064c077c15301e902ae05d8113053605d441f80b30af607640d880c0812b01dc03d807f01de0094099812d000202bc0d280850176044c0108127050a06a4102861d015619b43388151016615ec0608aa50af602cc23c8153012a018c0cc40958282025428c848d16c62d6407f8b788183034408b8198815701dc057812d010a01fc05d8113004201ec0938133050a06a4079866d0ce20544059819302a606f449c80c1014302840558a78837b1c948864193837a2a7a0a8c6350456064c1c181511df20b3c38d885e82eb07a416a870309a5055e0e28ec482871dcc49c411597922f2c3b98bbe8227124414c403b807602be0938108807700ec057816d054902be057803b0b86076c0e6861d050a081406382370c1605b40e7801d099a0a848248f2905aa29bc5618aaf022a2aea058cac315821df455940af80760734102823702da46fc30388a08077073407981130cde00ec3038609042e02bc1de8ab2815f09ec0ad81b51b1900ee089816d0cc219bc2dc81db01e60a140ab860b0042085c07a822f106202bc0a18f29007602c45978175165102c60dd80f301ea1d6c106827101622bca0abc205022608dc0b686610cde16e40ed81a901e60a1407a822f106202bc0a187371e5246a40ab860e839b04a408441578166055c0e68dd482af15ec0ab813b0efa027a0e6cdcf1ada1c5c0e642a9813e2a5a153c77315890a961028237237d0a8e38b87211c290a86026845482e705cc757429d9d3a056c74841199dba068476b400582320012064c0c900090406080800482f705ec002418d831a0012143c28700090a6e792800480bb0174002402b80560012014c0290009077e0ef8004853331240024297a422001214ac88900090a46793800484fb1414002406180c2001200ec01d0009008e0118004817702ec002426b905200120edc1db000906460c88004845f08bc0024265a062001212ace73000904f609e800480e701cc002424d8bd20012124c8070009016602c800483b30764002423da416001211bcb7f0009088e5c280048423423c00242058ab200120ffc531000907e62ad800483d7157400241dd890e00120e7c573000906962b88004830715bc002417d8a6600120b9c15b1d4d05be0d181c51b0905b60e780048107020c002416b85ba2ac20b4c0a114f105963a0874301e9006e20f801a826304c47484143876a10aa098c03f1b0d046624c802a82233ab475f82b11c51026e74d8dcf02223a6201dc03b04d50086002817302323dd401087d52242134c378809b01e90426108800481ab06d40ad8d92817f12947a3403b836a056c6ca4021800a04642ac90830042448408c803b06360c9481f90df1f86134c06a801a807700848908119026a409c00d803b0cda084201dc5590b76134c26786e90e0613fc0a740218ab2448408c81eb0ae6134c90886e90262008449a866d029d00862ac8b7f0262046409984d30de21ba4908816f0ab207ac2b9812d02d23dd489084c1071a02fc0c18021211e1afc81f825306920d1c05985c905fa050c5db8f070076063409d8e09017a06ea01dc199021239bc6ed8cb31b6a378c6578dc10e4a00ea098c1190ab204cc26785130a22143c26986f10dd248440b781eb0ae604b40b48f7522423ca438182370d7a161c2e0829b1ab6094c2438347070604c40a18bb71e0e01dc0dd80790c423824553815700c5050e32f8f7302ca19da05fc387004101de03b80f3164901de03b8aff017e1dcc3bb816a817f01dc57f800516a202fc31183b3169a05b40ff40bf96a20a1405f407780ee0a1453e407781e62c940a18077168e1ddc26e824d16a203647ba8b1280ef050c0798b250efa2d3c3bb8b5100ee05f45894143969a050c00b8b4e82872d340a18b5101e641120a1c0050c4605bc05fcb1314fa01de0d48a9b02a6001403b8059169d01de0798b25035200143eb8ae915361cf43be8b4d003203641688aff00ee02fc55b407783522a6c00287d715d20e84079814305b206941a3835300ed06960798b2503522a6c00287d715d2156c79d86470ca2)) (q (ReplayFast.packedGroup 6 0x8410283130226048e8118119a04e00a400591450b1e10bc65484ae8227000c00a86ed1f5a1b82072c491040a02c613e8123099d02ae6ba81a31bdd026e8df904b1e9606241b980199e7a19ac06040038136000c055866d0032005410281a5016224d43a8814f0d061a0426640b18032005410280b10b761c0c3e886b88163011c00a80ab0cda013c13b874b0e2e2dda00cc11301fa07fc24884b5002a011c01082050032408c2e686810bba1bb437a401982260a5c092801a802b005400180f3002e0a5400c8047052e04a403283dc802b005c14a8019008e00541e5818b01e60f7200ac0150137000c00d403b966218845664015800600ec39680ab0cda011c33980f30cce18042fb8609052a01dc1028285002e00640948015029a436c0158227016646a404d403b808e03cc14a8077002e006401d8ea7002b00545948b650ee62d9a01dc047004202ac079860900ea41940d486670cda18042fb8285052a02c401d8ffb077a00ac11382a881631ca405840c981ca2a32058c0ab0cda011c02780f3002e00ec13b83bd04f102ae0238003010501d630c8ab2807708148c28601052a011c01d803f02bd0196304873900363d2c0fb81fb0506072a01fc5f70ce602ac084403b808e00ec8df866d0ce200fa023c0f3008e182c303824703b602c2023c003048e031a017c13f017e03cc0cf400781e6010c099800702fe216c39d40078266047c14a80d9046e010c09383ed12de032429f80870c2e0bc4032800706f60c0c30c8030800f04cc064812d003a09f434e868d046e25bc24e828503d6150c00b817d04ca1ca4023822104de00c403a88bd014608fc0178b830cea18740cb87ef16f614bc3a6888b111a1e5c3cc8efb077e0acc0038ba480eb005c3b988c1047e04645f7846b1ca23b4c7578e8100ea38ba064c23703d6005c0be82650c1203240688221118222f43b980308283124c340827c823f010c1e885f507ea1ab408f40ed81da2a9a09fc0bf16b9003e0078ebc822b096413f826d071e0bca086c2d305aa0e0c6084051821a24d2027cd9b009e06d476a404f84c60974027902f03ba3d2c3398035806a0562027d02f1bd2354c2de804f0bba061c0c181150e521cb437f8e331d663b9415b8285205e07743398f4b1eb608ec0a0404f80a2013c813900f0e69013e6cd8051009e3b9c0a2824d01b2131472a8d53125a3a147a58447025238cc6aa8d531d661c1c0a88ee480a33b9c0a281ff1ce218243338ee3045e04fc71980510a1e47b44fe872f1d660acc3ae8bca827f35546a9813e80a3127437f8e3302ae014477241579aaa354c0a8c183095d05162de81dd07e105062bd8711028904fe0c1811585160582084c6690c1200ac113828e820336840d18ee081c33e4c11b40df875608ba06bc5551e7e340201fc16f1d2a00fc6c540d58a06393a060cf5b07a2031a05fc1c300ed02ee0d490fc811705f40e782050106022c02ec2370c1201742848291015f0a14906408b8116020c053c01d025a0a62045c19d01b1020e06a827480fb3b2c01f8d9c8073177433980391db200e42ee8673003a020c06c85fb0bee19bc0d6815b036a3b3c6d0869908ca049c11b8f9304620a140d4920d00bf09fc08b40398bba19cc00e80830bb608bc2fd85f70bbe00e409981270606022a01cc5dd0ce6007404180d90bb608bc2fd85f7035a00e46ce875d16f100e60da8fe31dad00160028eb0806f3a0c1288edc8057011411f892e801f22e41164005838a3a9a001c0030072049c14b800f0826001403e803b014e02bc01b802b092e144c288817f09a604cc09684c1017604fc7b982f905b24484103901705aa017c7378e1d1cea1c9c05f405f818238c476f82b300bd030639387dd1c6a0ad45e340bb9d06387c72c87271f023d240e840a7895641240538286801f00dc01c812700060a5c021812d004240d442d813f1cb23a1c720800f1c3d022615a8b0880bf1c7c2528c44806f00e40938003052e010c099812d015e00dc010903510b60b540b58e1b1c762f0c72b4037815e00e40938003052e05fc002812d0982104c03e803b006e394c72a87270ba6169414681d0806f02242098179052e05fc260805f05ba02ec71880d71fde084c3d9871f04ae3b7c01b8897020239bc05384aa81771c9c0d9821b03a102be0938039052e010c099812d1c4a39340578413021102be81a885b1cc6003c75b40ab8a02073a02ac2a7158500e601c8055048e106202ac127007200ac27f8205082e073a01cc1270056125c28784ff09a604b40018133035203cc1028021027e00e42ee81cf0cda19cc3338f0704ce02ac00c80170c021ca42e882270c3630448d480551d160a0408a40ab805613fc10284d3039e17742b1809582a62a32029c0530342055a029ced302b63b1a01cc12d0072049c0018021027e044c09984c100a6128c0e28e531d623a0c16e8b1680a73b1c7538e4f063e39fa01cce2b038a38c2001c295010a008403d807f024e04cc0968285035203cc05d80af012a02ac39d87390dbe0304012800301c200e412786710cd6012a01cc73b0e721b7c070820b002e0814029803905da02cc0bb405384de066c00c809904061bbc09d8939017222c43e387bb00de114a01cc04b107e0762001c7390056144428780170282022436f86c50e761a34102814d0032) (ReplayFast.packedGroup 6 0x1400b80d9019e07740c180f3035204b4003807f00f6003c008824f004605dc05980bb043e0bbc00090c5018a23741204023802e1bfc0ee8479013200541078181040600b414c849509ae009404b80b901a2090c13987f710120c5c03b8a97164e109c06b401580ee05a4566401185120a0c0598177013e04ea007c0030002033c0ee83bd049e0a2414180b301a205dc10f817b02862302003c00300021bfc09381a901e6060c39c80cf03ba078c783821f000e003c338825302ee00440b38f73002a087c03b8a91087a02dc01b4015802e23040a988bd0ee625345934011802e0a3c86281dd00ee00ec0768063017a042a007c0030002033c07981a9000e3c1c10f81dd03c61bfc09381831e721cec39c824f0cee170400791a9151a431405e8acd00c6027449c400f8002005c06c8307023a06442f280a5151a230445e80c30ee604140fe8ae4800f3c1c10f81dd03c63ce439d87390cc619ac2f0824f000e061411d8163004e01040088cfa800f07748d48a8d03b202f406d4003801e000c0038053001e000c00380150002011c099817300ba18042fb8609025a049c0d480f301b2033c3d1802b004618247838601034e2abc083823b056619843158e2f01be00ba015c6090c0219a4015859701be00bc1198729037e02040868074805719bc30085f70212142401f402387060a7c02283070f11000e007801701e6031c304802300e6000c11b40298ee62b72011c00f018e03cc0418609002e03040ff826b04ca000a00cc6010bee18241cf801700d60bdc1048599022a09a2007c00f0266020c063801903f201cc0e781ff1eb500660078133018e020c00080d900323d6c017802a803303cc00a8018801f03cc00a8039001d006612480f4801f00f400c80c70086012c007800101b2033c00a83f5030206b42bd4019807a003c00080d9002a16f4014866f0506008c0d481ff01a2073c0fc8f93005e0062014c00f0bf600f400a800100aa40d47a580730c3e015c1078c0f01fa00a43524057802a00f402a8f4b01c218ec0dd4055802a00d400a803d0096003c2fd805500c239b410a821900ae06ea030c215006a015c0dd81b501f5015e33082110c76062418380f502c205041174055809600f4007800101b200540f681e90d3205fc0398127025a00a40a58f5904323c040dd404b807a003c00a805500ae07a47fb81ed0095015e6f281a11bcd01566f281b51ae1012e01e800f0002036400a81f103e61a640bf8073024e04b401481e6807b003c029808302e607b401e40479bca056c6f0403d853a000406c81ad02e9003e007803d017e2ae201ec0150073092403980f4801f005400080d9001e00e4124807301e100e60d48039018e04b401e4039800217d47cd800b00120e642ee85df0bb600e4264895b019600660198e0e801f000406c80530106049c09682330bba183c2df85bb220639b40078aae802b00640238053025a005401ec01d03bd00560238001019e006402981a921fa088401e8efd002a01548f9804b00ae045a025c019002a00f402380531dfa000406781a921fa01548f9804b00af09fc33e404b8032011c00080531dfa033c00a803d035243f402a91f3042201cc025822080ab021c110800101b206a40d6844f022d012e45e876f11810126093812d0266034c7ac82d5021e02241bd4047803200f402391d70116006401e804723ae00040678013010e07b414e81ef02e603cc05980d91252024c8ad8467002a04b402480bf00ee3b141de81ad12a5012601e91d703de05cc30285fb03d20124330876913ed012601e91d702e6089c07589f6808f00640238699014d011e00c8015000201cc0248047025a00a2024c4590115011e00c8127002a006402480f300020364023814a809307b401c8f9b0479011e0008019035243f40398431007a176400a81330606036411881c71dce039c0f4810700ce3a22019c1ad022d00ae0978129046600a60a081e48043099c4a780a90bbe08e40e9860e803f177c2fd81e0803300040418efd01b2007c0398049018e475c2258015019e08dc07980f5042223f405680190bb600e433c401981ea1a841088083018e16f405a802b009619a410a91d50062063c3bb827115e5005600080cf005200640108237018e182400a4021815e001c01040298026007c08f803d010e00863048052803f020c1ae80c68033018411b801580e6005c079800380aa00c2000c205046e0a140018047003e00a4095809b000203cc02b40018006011c00f83cb00023d6c01483d103520fcc09591c90546002401080331f4e46fc12a809b20963d2c00a81f501f200643b086751182054c54f813b0d0a02aa02bc3d123520a3c0af40298006011c00f83cb1eb6000401083f1002a22bc019401f81e600a40b681a9002a01dc0dd805702561bb400f8a91154e2a5c0e08a6c80af03cc00a8165005206ec03b8057014221c202bc047005202cc2488003002a0084102812301c9000602380150006015c0d4816d00522a94059857b03b2054c07280010225015e1e883cb20960fc48df804f04aa01e40c08ac0805312440018047002a008410280b1040a12440ff819502da3d2c81385c70052114400588b7069a0d3c1e7811b06a20a5a000c003008e409c248801500420814126811900ae04a400041138006011c8138491002a))) (q (q (ReplayFast.packedGroup 5 0x4c304801501a2006c0f1807d026235dc1258024803706a4001800f0026005400286090306000433986670cda033c0ee84790036058c79d80c8803703cc8d487a31ba1005600286010bee182400b81a901e6000c0c180010ce6199c33680cf03ba431400d802104ce059c00a8127026640cc1d78068802b35c449c806f00290086783919d009e04c46b8821d004224e40148014804308ec67a9122802706a400780010006001433986670cda033c0ee84790042004c00d80271e0e46746b88c930f46037447c40278006077400080cf000a19b4333867308f2003c0d480210026006c095826702ce177c2bd860f1ae216fc2dd8051011e049c096813301a612ec16a871480432bcc03b8b59154a217477a81548027001430281a9000619cc333866d0002033c0ee8013004215ec11d816303a611ca010c00303ba000406780050cda199c339800f03521814009812b1ae207bc093808d0dee071c6f640138166004c7cf80210402253c4b1400f8002000c00286730cce033c0ee806d00fa04c400780b30026084407981a91f3e075c12580250c1203bc552402583ba19cc333866d155a006e4b280b3040203744a788a2801f000c002867300da04c4333866d030603cc0d4800f0256054c79d816318bd003e079806d00060014000866d04b6003c734827704aa1d2c07a86091585003e079800303ba01b40028673026201dc333807d0cda096c007843d01aa04a400d875d1d9d006e0888b32801f003c00b8ded0eba2ccc5bd83bd0e9637643978276801f2de43ae8dec800f000406c40058002036400780070002000c06781dd0352006c0798133000a06b459783bd049e19c433580ff03c63c1c0bb821f00be15ea00dc01b001e001c000800303ba010c7a583f50b8e023c024401b8352003c00380030256054c068813300663824552400f8352000c0ee801b1e96001c0128101001e000406c80270d8e1b2c01581c702a62a52015c071064a034470582231179009e0ee8077000211e4552815302062de40388170804b003c000800301b2006c00381dd004a054c0d68aa4804b3d2c04786f705b601c41928d630269003e0018007151a03cc0a980e6800f000400181dd002e001c007873b0036409c2e3813507ea06a407980650992184c1ee400f800e003c00d4023802204141ad4011961e2c7c3b98b20801f0ca419e83350676001c000800301b20774007873100220fd437e81a9012900467a5833d066a013401181a31b0235ec0088d9e804738c47378edf00230aec557400f8452171c1fa81a90992051c08081a3098a35fa003c1330006077439d800700864232003c0030002) (ReplayFast.packedGroup 4 0x1eec3e78003091e1df48488839001a2d6458083350d1a4372007c00b00ee0004067800301e629e40188137001e2ccc0d4813d152e2ca42a8848f00221f3c41c8b2680232a5c095878e801f000c07980310002033c53c80770012091c0078607035204f4594801106522282006c379026e14ac0064011891e2a5c1d2854f0eb60de409b852b0046024490287c7094a00363dd88870e1e0524219874c801703cc00680110016000c0d4807300120004067824701e60db40098a8b155214bc1cb80f50c0e08dc19a8f7b21ba3ce434680e91552332c31782450045004e3b9801180122b0a005c0091586002c0018073048e0044009877d046a2de2009c773002303cc006400f8ede2cba005c0f30016003601882368017000c0d480730012000406780f301ea0574184832901da004402d800b15162dec3de8b0c80171dcc1128b0a8013000c12380f3002e016407380058006091c04284d48007000406c8003000a077400785f500163d6c0d48009019a19cc33691bb1e9640bc11d800d0d3205842de80010cce033c23c80350c1217f400980f3002a048425f86490652006c17d80188037099c0644015826a1cb40a540138c1219cc33380f3003e004c0e491a88027182432491a9075e06da007c1ad001e000400180050ce6199c06781dd0352)) (q (ReplayFast.packedGroup 2 0x184c061401183522a32006c1a9151a154409c87cf0e7a002c03b8001019e000c0068a8b14fe3534009400d8006091c00e800f0f8e1eec0058077001203cc5dc88e101c60034008801316ce2b7c0ff84b901ea1a3434e893f01462c3407b8af6802707e409e8aba80232d745a981f9027900362a881390f8e) (q (ReplayFast.packedGroup 1 0x2400080cf0006091c0798011199a004c5458b210c5e03d4303832921ba3ce434680a315be24e48e240138aa23364666801302561df442e40138256) (ReplayFast.packedGroup 0 0x3800500122b0c0078773001a06a4007800b00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28512 : (runProg 6 (evenMask 217) (s28512,get4 s28512 0) p28512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h35 h44 h64 h72 h76 h80 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5422,Z1831,Z1831⟩,⟨(R u120 Z2665 120),Z7108,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1232,(R (R Z4761 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2041,Z5868,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R (R Z7597 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1409,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4371,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R Z5079 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2500 49),(R (R Z6797 u35 35) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,Z4620,Z1116,Z1116⟩,⟨(R (R Z1869 u99 99) u108 108),Z5511,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2754,(R (R Z7229 u35 35) u99 99),Z2754,Z2754⟩⟩,⟨⟨Z267,(R (R Z3982 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1292 93),(R (R Z4778 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),Z6050,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,(R (R Z7655 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨(R u76 Z1445 76),(R (R Z4848 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2332 45),Z6470,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨Z930,(R Z4439 u103 103),Z930,Z930⟩,⟨(R u29 Z1567 29),Z5237,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z6854 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,Z4676,Z1147,Z1147⟩,⟨Z1946,Z5616,Z1946,Z1946⟩,⟨Z2779,(R (R Z7323 u35 35) u99 99),Z2779,Z2779⟩⟩,⟨⟨Z318,(R (R Z4004 u8 8) u72 72),Z318,Z318⟩,⟨Z1330,(R (R (R Z4796 u8 8) u20 20) u72 72),Z1330,Z1330⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z2997,Z7721,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4270 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),Z6554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z980,Z4507,Z980,Z980⟩,⟨(R u80 Z1638 80),(R Z5342 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2553 113),Z6926,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z4726,Z1193,Z1193⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨(R u120 Z2867 120),Z7509,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R (R Z4026 u8 8) u72 72),Z455,Z455⟩,⟨Z1370,(R (R Z4813 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u44 Z2248 44),Z6210,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3034,(R (R Z7785 u35 35) u99 99),Z3034,Z3034⟩⟩,⟨⟨Z776,(R Z4312 u20 20),Z776,Z776⟩,⟨(R u93 Z1497 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R (R Z6596 u35 35) u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3255⟩,⟨⟨Z1027,Z4543,Z1027,Z1027⟩,⟨Z1736,(R (R Z5374 u20 20) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R Z6992 u35 35) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z5434,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2672 120),Z7122,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u120 Z1240 120),(R (R Z4766 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2073 120),Z5968,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2939 113),(R (R Z7603 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4170,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1413,(R (R Z4835 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3057 64)⟩,⟨⟨Z900,Z4382,Z900,Z900⟩,⟨(R u93 Z1534 93),Z5106,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6821,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R Z4640 u103 103),Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),Z7245,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z290,(R (R (R Z3987 u8 8) u20 20) u72 72),Z290,Z290⟩,⟨Z1309,(R (R Z4783 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2161,(R (R Z6066 u35 35) u99 99),Z2161,Z2161⟩,⟨Z2984,Z7689,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4216,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1449 76),(R (R Z4852 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2336 45),(R (R Z6497 u35 35) u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3080⟩,⟨⟨Z934,Z4459,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5265,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z6892 u35 35) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,Z4691,Z1155,Z1155⟩,⟨Z1953,(R Z5664 u103 103),Z1953,Z1953⟩,⟨Z2802,(R (R Z7334 u35 35) u99 99),Z2802,Z2802⟩⟩,⟨⟨Z343,(R (R Z4009 u8 8) u72 72),Z343,Z343⟩,⟨Z1347,(R (R Z4800 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2215 u35 35),Z6146,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3006,(R (R Z7736 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z695 u16 16),(R Z4288 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R (R Z6570 u35 35) u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3158⟩,⟨⟨Z986,Z4519,Z986,Z986⟩,⟨(R Z1654 u128 128),(R Z5350 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z6956,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1198,Z4731,Z1198,Z1198⟩,⟨Z1986,Z5751,Z1986,Z1986⟩,⟨(R u120 Z2873 120),Z7520,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z478,(R (R Z4032 u8 8) u72 72),Z478,Z478⟩,⟨Z1383,(R (R Z4817 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u44 Z2256 44),(R (R Z6258 u35 35) u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3041,(R (R Z7794 u35 35) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4330,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6668,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1031,Z4548,Z1031,Z1031⟩,⟨Z1751,(R Z5380 u20 20),Z1751,Z1751⟩,⟨Z2628,(R (R Z7004 u35 35) u99 99),Z2628,Z2628⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨Z1856,Z5447,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z7139 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R Z4770 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5992,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,(R (R Z7643 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z544 76),Z4188,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1426,(R (R Z4839 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3061⟩,⟨⟨(R Z907 u20 20),Z4395,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6831,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,Z4654,Z1134,Z1134⟩,⟨Z1924,(R Z5543 u103 103),Z1924,Z1924⟩,⟨(R u120 Z2771 120),(R (R Z7259 u35 35) u99 99),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3992 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1317,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1317,Z1317⟩,⟨Z2180,Z6078,Z2180,Z2180⟩,⟨Z2988,(R (R Z7699 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z605 76),Z4230,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1453 76),(R (R Z4857 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5316 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R Z6908 u35 35) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3422⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u120 Z2815 120),(R (R Z7362 u35 35) u99 99),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4014 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1355,(R (R Z4804 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6178,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3023,Z7745,Z3023,Z3023⟩⟩,⟨⟨Z722,(R Z4296 u20 20),Z722,Z722⟩,⟨(R u93 Z1489 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z6580 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z1018,Z4527,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5360 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6973 u35 35) u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3818,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1203,(R (R Z4753 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2000 u35 35),Z5760,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u120 Z2882 120),(R (R Z7534 u35 35) u99 99),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4040 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1395,(R (R Z4821 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6350,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3045⟩,⟨⟨(R u80 Z819 80),(R Z4340 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1506 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),(R (R Z6722 u35 35) u99 99),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 Z3267 64)⟩,⟨⟨Z1036,Z4553,Z1036,Z1036⟩,⟨Z1759,(R Z5405 u20 20),Z1759,Z1759⟩,⟨(R Z2652 u20 20),Z7055,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z4611,Z1107,Z1107⟩,⟨(R (R Z1865 u99 99) u108 108),Z5478,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2719 113),Z7163,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3889,Z247,Z247⟩,⟨(R u29 Z1266 29),(R (R Z4774 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2972,Z7648,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z548 76),Z4199,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4843 u8 8) u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3065 64)⟩,⟨⟨Z923,Z4426,Z923,Z923⟩,⟨(R u29 Z1557 29),(R Z5198 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R (R Z6850 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z4667,Z1143,Z1143⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z7309,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,(R (R Z3998 u8 8) u72 72),Z300,Z300⟩,⟨Z1324,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1324,Z1324⟩,⟨(R Z2185 u108 108),Z6087,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2993,(R (R Z7703 u35 35) u99 99),Z2993,Z2993⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4243,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1457,(R (R Z4861 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u109 Z2361 109),(R (R Z6535 u35 35) u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z969,Z4494,Z969,Z969⟩,⟨Z1604,(R Z5320 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2549 113),Z6913,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z4708,Z1175,Z1175⟩,⟨Z1969,Z5714,Z1969,Z1969⟩,⟨(R u120 Z2822 120),(R (R Z7492 u35 35) u99 99),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R (R Z4808 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z6190,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3030,(R (R Z7774 u35 35) u99 99),Z3030,Z3030⟩⟩,⟨⟨(R Z747 u16 16),(R Z4307 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z6588 u35 35) u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3209⟩,⟨⟨Z1023,Z4532,Z1023,Z1023⟩,⟨Z1723,(R Z5370 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R (R Z6983 u35 35) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3847,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4757 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2030,Z5786,Z2030,Z2030⟩,⟨(R (R u120 Z2890 120) u128 128),Z7568,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4046 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1404,(R (R Z4826 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2303 45),(R (R Z6367 u35 35) u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3049⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4359,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z4902 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z6754,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 Z3274 64)⟩,⟨⟨Z1040,Z4563,Z1040,Z1040⟩,⟨Z1763,(R Z5411 u20 20),Z1763,Z1763⟩,⟨(R u120 Z2660 120),(R (R Z7086 u35 35) u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z4578,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5431,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2666 120),Z7113,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨(R u120 Z1234 120),(R (R Z4762 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2067,Z5872,Z2067,Z2067⟩,⟨(R u113 Z2927 113),(R (R Z7599 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,⟨Z1410,(R (R Z4831 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3054⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4375,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5087 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R Z6809 u35 35) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1117,(R Z4623 u103 103),Z1117,Z1117⟩,⟨(R Z1870 u108 108),Z5512,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2756 u56 56),Z7235,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3983 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),Z6055,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,(R (R Z7658 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4211,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1446,(R (R Z4849 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u45 Z2333 45),Z6472,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3070 64)⟩,⟨⟨Z931,Z4443,Z931,Z931⟩,⟨(R u29 Z1568 29),Z5244,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6860,Z2522,Z2522⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z4683,Z1148,Z1148⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨Z2780,Z7328,Z2780,Z2780⟩⟩,⟨⟨Z320,(R (R Z4006 u8 8) u72 72),Z320,Z320⟩,⟨Z1332,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1332,Z1332⟩,⟨(R u44 Z2193 44),(R (R Z6134 u35 35) u99 99),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2998,Z7730,Z2998,Z2998⟩⟩,⟨⟨Z671,(R Z4272 u20 20),Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6560,Z2382,Z2382⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z983,Z4511,Z983,Z983⟩,⟨(R u80 Z1640 80),(R Z5345 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2554 113),Z6947,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,Z4727,Z1195,Z1195⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u120 Z2869 120),(R (R Z7513 u35 35) u99 99),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z459,(R (R Z4027 u8 8) u72 72),Z459,Z459⟩,⟨Z1380,(R (R Z4814 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2250 44),Z6222,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3035,(R (R Z7787 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4314,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6658,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3256⟩,⟨⟨Z1028,Z4544,Z1028,Z1028⟩,⟨Z1737,(R Z5375 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6995,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),Z4584,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1836 44),Z5436,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2673 120),Z7126,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1242 120),(R (R Z4767 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5974,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2942,(R (R Z7634 u35 35) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z536 u12 12),Z4180,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1414,(R (R Z4836 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6420,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R Z904 u20 20),Z4383,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1535 93),Z5115,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z6823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z4643 u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5532,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),(R (R Z7248 u35 35) u99 99),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z293,(R (R (R Z3988 u8 8) u20 20) u72 72),Z293,Z293⟩,⟨Z1310,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1310,Z1310⟩,⟨Z2170,(R (R Z6068 u35 35) u99 99),Z2170,Z2170⟩,⟨Z2985,Z7691,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z599 76),(R Z4222 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1450,(R (R Z4853 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u45 Z2337 45),(R (R Z6498 u35 35) u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3082⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5304,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6895,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,Z4692,Z1158,Z1158⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2805,Z7339,Z2805,Z2805⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4010 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,(R (R Z4801 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2231,Z6154,Z2231,Z2231⟩,⟨Z3009,(R (R Z7737 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z696,(R Z4291 u20 20),Z696,Z696⟩,⟨(R u93 Z1486 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z6572 u35 35) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3169 64)⟩,⟨⟨Z988,(R Z4522 u103 103),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5351 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6962 u35 35) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1199,Z4732,Z1199,Z1199⟩,⟨Z1987,Z5752,Z1987,Z1987⟩,⟨(R u120 Z2876 120),(R (R Z7522 u35 35) u99 99),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4037 u8 8) u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1386,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨(R u44 Z2259 44),(R (R Z6260 u35 35) u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3042,Z7840,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z813 80),Z4334,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1503 29),(R (R Z4891 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2446 44),Z6714,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1032,Z4550,Z1032,Z1032⟩,⟨Z1753,(R Z5381 u20 20),Z1753,Z1753⟩,⟨(R Z2649 u56 56),(R (R Z7006 u35 35) u99 99),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,(R Z4592 u103 103),Z1099,Z1099⟩,⟨Z1857,Z5464,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R Z7143 u35 35) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z4771 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5994 u35 35) u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z7644,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z545 76),(R Z4190 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4840 u8 8) u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u44 Z3062 44)⟩,⟨⟨Z920,Z4411,Z920,Z920⟩,⟨(R u29 Z1554 29),Z5156,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R Z6839 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z4656,Z1140,Z1140⟩,⟨Z1934,Z5552,Z1934,Z1934⟩,⟨(R u120 Z2772 120),(R (R Z7260 u35 35) u99 99),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3994 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1321,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1321,Z1321⟩,⟨Z2182,Z6079,Z2182,Z2182⟩,⟨Z2989,(R (R Z7700 u35 35) u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4231,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1454,(R (R Z4858 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u109 Z2357 109),Z6520,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z962,Z4472,Z962,Z962⟩,⟨(R u93 Z1592 93),(R Z5317 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6909,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨Z1169,Z4703,Z1169,Z1169⟩,⟨Z1966,Z5705,Z1966,Z1966⟩,⟨(R u120 Z2817 120),(R (R Z7364 u35 35) u99 99),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4015 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1356,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨(R (R Z2239 u99 99) u108 108),Z6182,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3026,(R (R Z7770 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨Z724,(R Z4302 u20 20),Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),(R (R Z6582 u35 35) u99 99),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1019,Z4528,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5362 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6974,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3823,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4754 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2001,Z5772,Z2001,Z2001⟩,⟨(R u120 Z2885 120),(R (R Z7535 u35 35) u99 99),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4042 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1400,(R (R Z4823 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6362,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3046⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4347,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6725,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 Z3268 64)⟩,⟨⟨Z1037,Z4556,Z1037,Z1037⟩,⟨Z1760,(R Z5407 u20 20),Z1760,Z1760⟩,⟨(R (R Z2653 u20 20) u56 56),Z7056,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R (R Z1866 u99 99) u108 108),Z5479,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2731,(R (R Z7179 u35 35) u99 99),Z2731,Z2731⟩⟩,⟨⟨Z255,(R (R Z3977 u8 8) u72 72),Z255,Z255⟩,⟨(R u93 Z1281 93),(R (R Z4775 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6030,Z2133,Z2133⟩,⟨Z2973,Z7650,Z2973,Z2973⟩⟩,⟨⟨Z550,Z4203,Z550,Z550⟩,⟨(R u76 Z1442 76),(R (R Z4844 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2329,(R (R Z6458 u35 35) u99 99),Z2329,Z2329⟩,(R u44 Z3066 44)⟩,⟨⟨Z924,Z4427,Z924,Z924⟩,⟨(R u29 Z1564 29),(R Z5203 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z6851 u35 35) u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,Z4671,Z1144,Z1144⟩,⟨Z1941,Z5606,Z1941,Z1941⟩,⟨(R u120 Z2776 120),(R (R Z7311 u35 35) u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z314,(R (R Z3999 u8 8) u72 72),Z314,Z314⟩,⟨Z1327,(R (R (R Z4792 u8 8) u20 20) u72 72),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2994,Z7706,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4247,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1458 76),(R (R Z4862 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2362 109),(R (R Z6536 u35 35) u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z970,Z4496,Z970,Z970⟩,⟨Z1606,(R Z5330 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6921,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨Z1971,Z5732,Z1971,Z1971⟩,⟨Z2828,Z7501,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4022 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1362,(R (R Z4810 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u44 Z2244 44),Z6194,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3031,(R (R Z7782 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R Z748 u16 16),(R Z4308 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R (R Z6590 u35 35) u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3211⟩,⟨⟨Z1024,Z4534,Z1024,Z1024⟩,⟨Z1725,(R Z5371 u20 20),Z1725,Z1725⟩,⟨(R u113 Z2602 113),Z6986,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3854,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1228,(R (R Z4758 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2031,Z5787,Z2031,Z2031⟩,⟨(R (R u120 Z2891 120) u128 128),Z7576,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4047 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1406,(R (R Z4827 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R (R Z6368 u35 35) u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3050⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4360,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R (R Z6755 u35 35) u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 Z3276 64)⟩,⟨⟨Z1041,Z4564,Z1041,Z1041⟩,⟨Z1818,(R Z5415 u20 20),Z1818,Z1818⟩,⟨(R u120 Z2661 120),Z7092,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3581,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z4579,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),Z5432,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2667 120),Z7116,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3873,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u120 Z1236 120),(R (R Z4763 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2068 120),Z5954,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),(R (R Z7600 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,⟨Z1411,(R (R Z4832 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z6414 u35 35) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6819,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z4627 u103 103),Z1119,Z1119⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨(R Z2757 u56 56),(R (R Z7239 u35 35) u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z281,(R (R (R Z3985 u8 8) u20 20) u72 72),Z281,Z281⟩,⟨Z1304,(R (R Z4781 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6059,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2982,Z7683,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z593 76),Z4214,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1447 76),(R (R Z4850 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2334 45),Z6494,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨Z932,Z4447,Z932,Z932⟩,⟨(R u29 Z1569 29),Z5246,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z6884,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,Z4684,Z1149,Z1149⟩,⟨Z1949,Z5635,Z1949,Z1949⟩,⟨Z2785,Z7332,Z2785,Z2785⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4007 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1335,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1335,Z1335⟩,⟨(R u44 Z2199 44),(R (R Z6136 u35 35) u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2999,(R (R Z7733 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z692 u16 16),(R Z4274 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6562,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z984,Z4512,Z984,Z984⟩,⟨(R u80 Z1644 80),(R Z5347 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),Z6948,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,Z4728,Z1196,Z1196⟩,⟨Z1976,Z5746,Z1976,Z1976⟩,⟨(R u120 Z2870 120),Z7516,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z465,(R (R Z4030 u8 8) u72 72),Z465,Z465⟩,⟨Z1381,(R (R Z4815 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u44 Z2253 44),Z6244,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3037,(R (R Z7788 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z807 80),Z4316,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1500,(R (R Z4887 u8 8) u72 72),Z1500,Z1500⟩,⟨(R Z2433 u103 103),Z6660,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1029,Z4546,Z1029,Z1029⟩,⟨Z1749,(R Z5377 u20 20),Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R (R Z7001 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,Z4586,Z1091,Z1091⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨Z2674,(R (R Z7128 u35 35) u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 Z1245 120),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z541 76),Z4186,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1417,(R (R Z4837 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 Z3059 64)⟩,⟨⟨(R Z905 u20 20),Z4386,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1536 93),Z5120,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z6829,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z4651,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5533,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z7251,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3990 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1315,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1315,Z1315⟩,⟨Z2171,Z6070,Z2171,Z2171⟩,⟨Z2986,Z7694,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4226,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1451 76),(R (R Z4854 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2338 45),(R (R Z6499 u35 35) u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3087⟩,⟨⟨(R Z957 u20 20),Z4463,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5305,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6904,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,Z4698,Z1160,Z1160⟩,⟨Z1960,Z5695,Z1960,Z1960⟩,⟨Z2807,(R (R Z7344 u35 35) u99 99),Z2807,Z2807⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4011 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,(R (R Z4802 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R Z2236 u99 99) u108 108),Z6156,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3018,(R (R Z7738 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z708 80),(R Z4292 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1487 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),(R (R Z6578 u35 35) u99 99),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3183⟩,⟨⟨Z1016,(R Z4523 u103 103),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5357 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6971,Z2575,Z2575⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1200,(R (R Z4751 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1998 u35 35),(R Z5753 u103 103),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u120 Z2878 120),(R (R Z7531 u35 35) u99 99),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4038 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1388,(R (R Z4819 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6272,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3043⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4336,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6719,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3263⟩,⟨⟨Z1034,Z4551,Z1034,Z1034⟩,⟨Z1755,(R (R Z5382 u20 20) u103 103),Z1755,Z1755⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z7007 u35 35) u99 99),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z4595,Z1101,Z1101⟩,⟨Z1860,(R Z5465 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2713 113),Z7160,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1260 29),(R (R Z4772 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R (R Z5996 u35 35) u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7646,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z546 76),Z4194,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4841 u8 8) u72 72) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2325 109),Z6436,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z921,Z4415,Z921,Z921⟩,⟨(R u29 Z1555 29),Z5175,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6845,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z4663,Z1141,Z1141⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨(R u120 Z2773 120),(R (R Z7262 u35 35) u99 99),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z298,(R (R Z3995 u8 8) u72 72),Z298,Z298⟩,⟨Z1322,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z6082,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,(R (R Z7701 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4234,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1455 76),(R (R Z4859 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2358 109),Z6528,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z967,Z4476,Z967,Z967⟩,⟨(R u93 Z1594 93),(R Z5318 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6911,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1170,Z4704,Z1170,Z1170⟩,⟨Z1967,Z5706,Z1967,Z1967⟩,⟨(R u120 Z2818 120),(R (R Z7365 u35 35) u99 99),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4016 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,(R (R Z4806 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R Z2240 u99 99) u108 108),Z6184,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3028,(R (R Z7771 u35 35) u99 99),Z3028,Z3028⟩⟩,⟨⟨(R Z745 u16 16),(R Z4304 u20 20),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),(R (R Z6584 u35 35) u99 99),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1021,Z4530,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5363 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6979,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3830,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4755 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z2002 u35 35),Z5773,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7536 u35 35) u99 99),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4043 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1401,(R (R Z4824 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6365 u35 35) u99 99),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3047⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4350,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1508 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6728,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3270 64)⟩,⟨⟨Z1038,(R Z4559 u103 103),Z1038,Z1038⟩,⟨Z1761,(R Z5409 u20 20),Z1761,Z1761⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R Z7059 u35 35) u99 99),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,Z4616,Z1111,Z1111⟩,⟨(R Z1867 u99 99),Z5506,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2734,(R (R Z7206 u35 35) u99 99),Z2734,Z2734⟩⟩,⟨⟨Z256,(R (R Z3978 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1286 93),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z2975,(R (R Z7652 u35 35) u99 99),Z2975,Z2975⟩⟩,⟨⟨Z555,Z4206,Z555,Z555⟩,⟨Z1443,(R (R Z4846 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u45 Z2330 45),(R (R Z6460 u35 35) u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3067⟩,⟨⟨Z926,Z4432,Z926,Z926⟩,⟨(R u29 Z1565 29),Z5222,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z6852 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,Z4672,Z1145,Z1145⟩,⟨Z1943,Z5608,Z1943,Z1943⟩,⟨Z2777,Z7318,Z2777,Z2777⟩⟩,⟨⟨Z315,(R (R Z4002 u8 8) u72 72),Z315,Z315⟩,⟨Z1328,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1328,Z1328⟩,⟨Z2187,Z6118,Z2187,Z2187⟩,⟨Z2995,Z7709,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4254 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1459 76),(R (R Z4863 u8 8) u72 72),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2363 109),Z6538,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z971,Z4503,Z971,Z971⟩,⟨(R u64 Z1624 64),(R Z5335 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2551 113),Z6922,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z4723,Z1187,Z1187⟩,⟨Z1972,Z5735,Z1972,Z1972⟩,⟨Z2831,Z7502,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4023 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z4811 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u44 Z2245 44),(R (R Z6198 u35 35) u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3032,(R (R Z7783 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨Z750,(R Z4310 u20 20),Z750,Z750⟩,⟨(R u93 Z1495 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R (R Z6592 u35 35) u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3216 64)⟩,⟨⟨Z1025,Z4536,Z1025,Z1025⟩,⟨Z1734,(R Z5372 u20 20),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6987,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3855,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1229,(R (R Z4759 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2032,Z5866,Z2032,Z2032⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7579 u35 35) u99 99),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4048 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1407,(R (R Z4828 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3051⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5073 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z6758,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u64 Z3277 64)⟩,⟨⟨Z1042,Z4566,Z1042,Z1042⟩,⟨(R u44 Z1829 44),(R Z5416 u20 20),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2662,Z7104,Z2662,Z2662⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4580,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u120 Z2671 120),(R (R Z7119 u35 35) u99 99),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3874,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,(R (R Z4765 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u120 Z2070 120),Z5962,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2934 113),(R (R Z7602 u35 35) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4152,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1412,(R (R Z4833 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z6416 u35 35) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3056⟩,⟨⟨Z883,Z4379,Z883,Z883⟩,⟨(R u93 Z1533 93),Z5100,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R (R Z6820 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z1120,(R Z4639 u103 103),Z1120,Z1120⟩,⟨(R u45 Z1873 45),Z5526,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2762 120),Z7240,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z283,(R (R (R Z3986 u8 8) u20 20) u72 72),Z283,Z283⟩,⟨Z1307,(R (R Z4782 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z2983,(R (R Z7688 u35 35) u99 99),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4215,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1448,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1448,Z1448⟩,⟨(R u45 Z2335 45),Z6496,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u44 Z3072 44)⟩,⟨⟨Z933,Z4450,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5257,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6891,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z4687,Z1154,Z1154⟩,⟨Z1951,Z5660,Z1951,Z1951⟩,⟨Z2787,Z7333,Z2787,Z2787⟩⟩,⟨⟨Z340,(R (R Z4008 u8 8) u72 72),Z340,Z340⟩,⟨Z1342,(R (R Z4799 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,⟨Z3005,(R (R Z7735 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R Z694 u16 16),(R Z4276 u20 20),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z6564,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z985,Z4516,Z985,Z985⟩,⟨(R u80 Z1646 80),(R Z5349 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2556 113),(R (R Z6950 u35 35) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1197,Z4730,Z1197,Z1197⟩,⟨Z1981,Z5750,Z1981,Z1981⟩,⟨(R u120 Z2872 120),Z7517,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z466,(R (R Z4031 u8 8) u72 72),Z466,Z466⟩,⟨Z1382,(R (R Z4816 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u44 Z2254 44),Z6248,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3038,(R (R Z7789 u35 35) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4327,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,(R Z3259 u128 128)⟩,⟨⟨Z1030,Z4547,Z1030,Z1030⟩,⟨Z1750,(R Z5379 u20 20),Z1750,Z1750⟩,⟨(R Z2626 u99 99),(R (R Z7003 u35 35) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R u44 Z1838 44),Z5445,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2678,(R (R Z7137 u35 35) u99 99),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1248 u72 72),(R (R Z4769 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 Z2084 45),Z5990,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z7640,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z542 76),Z4187,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1420,(R (R Z4838 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u44 Z3060 44)⟩,⟨⟨(R Z906 u20 20),Z4388,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1552,Z5138,Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R (R Z6830 u35 35) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z4652,Z1133,Z1133⟩,⟨(R Z1920 u103 103),Z5541,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R Z7257 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3991 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1316,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1316,Z1316⟩,⟨Z2179,Z6077,Z2179,Z2179⟩,⟨Z2987,(R (R Z7697 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4227,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1452,(R (R Z4856 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2339 45),(R (R Z6500 u35 35) u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3093⟩,⟨⟨(R Z959 u20 20),Z4467,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5314 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6907,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,Z4700,Z1161,Z1161⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,⟨(R Z2809 u56 56),(R (R Z7353 u35 35) u99 99),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,(R (R Z4803 u8 8) u72 72),Z1354,Z1354⟩,⟨(R (R Z2237 u99 99) u108 108),Z6170,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3021,(R (R Z7739 u35 35) u99 99),Z3021,Z3021⟩⟩,⟨⟨(R u80 Z711 80),(R Z4294 u20 20),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1488 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z6579 u35 35) u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3202⟩,⟨⟨Z1017,Z4526,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5358 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6972,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3816,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1201,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1201,Z1201⟩,⟨(R Z1999 u35 35),Z5754,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u120 Z2879 120),(R (R Z7533 u35 35) u99 99),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4039 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1394,(R (R Z4820 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6288,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3044⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4338 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2470 80),Z6721,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3265 64)⟩,⟨⟨Z1035,Z4552,Z1035,Z1035⟩,⟨Z1756,(R (R Z5395 u20 20) u103 103),Z1756,Z1756⟩,⟨(R (R Z2651 u20 20) u56 56),Z7024,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z4599,Z1102,Z1102⟩,⟨Z1863,Z5474,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z7161,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3887,Z244,Z244⟩,⟨(R u29 Z1261 29),(R (R Z4773 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z7647,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z547 76),Z4196,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4842 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨Z922,Z4416,Z922,Z922⟩,⟨(R u29 Z1556 29),Z5176,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z6848 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,Z4664,Z1142,Z1142⟩,⟨Z1937,Z5589,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z7269,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3996 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z6086,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,(R (R Z7702 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4236,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1456 76),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2360 109),(R (R Z6534 u35 35) u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z968,Z4492,Z968,Z968⟩,⟨(R u93 Z1595 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z6912,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,Z4706,Z1172,Z1172⟩,⟨Z1968,Z5710,Z1968,Z1968⟩,⟨(R u120 Z2820 120),(R (R Z7367 u35 35) u99 99),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z4807 u8 8) u72 72),Z1359,Z1359⟩,⟨(R Z2241 u99 99),Z6186,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3029,(R (R Z7772 u35 35) u99 99),Z3029,Z3029⟩⟩,⟨⟨(R Z746 u16 16),(R Z4306 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R (R Z6586 u35 35) u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1022,Z4531,Z1022,Z1022⟩,⟨Z1712,(R Z5368 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3843,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4756 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R Z2003 u35 35),Z5780,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7537 u35 35) u99 99),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4044 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1403,(R (R Z4825 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R (R Z6366 u35 35) u99 99),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3048⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4358,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R (R Z6739 u35 35) u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3271 64)⟩,⟨⟨Z1039,Z4561,Z1039,Z1039⟩,⟨Z1762,(R Z5410 u20 20),Z1762,Z1762⟩,⟨(R u120 Z2659 120),Z7064,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z4619,Z1114,Z1114⟩,⟨(R (R Z1868 u99 99) u108 108),Z5509,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2753,(R (R Z7218 u35 35) u99 99),Z2753,Z2753⟩⟩,⟨⟨Z266,(R (R Z3979 u8 8) u72 72),Z266,Z266⟩,⟨(R u93 Z1287 93),(R (R Z4777 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2138 44),Z6046,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2976,(R (R Z7654 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨Z1444,(R (R Z4847 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z6462,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u44 Z3068 44)⟩,⟨⟨Z927,Z4435,Z927,Z927⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R Z6853 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z4674,Z1146,Z1146⟩,⟨Z1945,(R Z5609 u103 103),Z1945,Z1945⟩,⟨Z2778,Z7320,Z2778,Z2778⟩⟩,⟨⟨Z317,(R (R Z4003 u8 8) u72 72),Z317,Z317⟩,⟨Z1329,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z6127,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2996,Z7720,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4256 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1461,(R (R Z4865 u8 8) u72 72),Z1461,Z1461⟩,⟨(R u109 Z2364 109),Z6546,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z979,Z4504,Z979,Z979⟩,⟨(R Z1627 u16 16),(R Z5341 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),(R (R Z6923 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1192,Z4724,Z1192,Z1192⟩,⟨Z1973,Z5740,Z1973,Z1973⟩,⟨(R Z2839 u103 103),(R (R Z7503 u35 35) u99 99),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4025 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z4812 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u44 Z2247 44),(R (R Z6200 u35 35) u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3033,(R (R Z7784 u35 35) u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z755 80),(R Z4311 u20 20),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1496 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R (R Z6594 u35 35) u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3237⟩,⟨⟨Z1026,Z4542,Z1026,Z1026⟩,⟨Z1735,(R Z5373 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6989,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3861,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 Z1231 120),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2035,Z5867,Z2035,Z2035⟩,⟨(R u49 Z2895 49),(R (R Z7588 u35 35) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,⟨Z1408,(R (R Z4829 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6404,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4367,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5078 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),(R (R Z6770 u35 35) u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u29 Z1044 29),Z4567,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R Z5417 u20 20),Z1830,Z1830⟩,⟨Z2663,Z7107,Z2663,Z2663⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28512 ok28512)
